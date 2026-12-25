-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Attic
public import OAI.NumberTheory.EllipticRank.Geo.Loop
public import OAI.NumberTheory.EllipticRank.Geo.Cross
public import OAI.NumberTheory.EllipticRank.Geo.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

/-- Internal recipes. -/
abbrev Stories (p : (fixed Stage)) : Type := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

/-- Recipe step operator in HX. -/
def run (r : Stories p) (f : Steps p) := a.play (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) (fun ρ => Stock.Table (Stage.stock (delta% (delta% (delta% ρ.1).1).2))) (fun ρ =>
  Recipe.table (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) (fun ρ => Step (delta% (delta% ρ.1).2)) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe
  (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) r) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe
                                                       (q2 (q4.run i))) (q6 : Rep q4.stage r q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Step (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage f q8) =>
                                                       have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                       (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) _ r _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ r q5 q6 q7) :);
                                                       have q12 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q10 :);
                                                       have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2)
                                                       (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2)
                                                       (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) r) f) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :);
                                                       (Transfer.doneBase q7.stage _ q14 :) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                                       (Rep.reidx q3 q4) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q16 :); (Transfer.discharge _ _ _ _ _ q17 q15 :) :); have q19 := (Transfer.Prog.models_push _
                                                       (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q19 :);
                                                       (Transfer.discharge _ _ _ _ _ q20 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q21 :)
                                                     exact Transfer.doneClose _ _ q23)))

theorem legal_run : Legal a.run := by unfold run; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (legal_play a J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
  (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  Recipe ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›))

variable (r : Stories p) (f : Steps p)

theorem run_congr {r t : Stories p} (h : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Recipe (delta% (delta% ρ.1).2)) (fun ρ => (delta% (delta% ρ.1).2) = (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) (fun ρ => Recipe (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) r) t))) : a.run r f = a.run t f := by
  congr 1; (suffices q0 : ∀ {p : Stage} {r t : Recipe p}, r = t → r = t from (by
               set_option backward.isDefEq.respectTransparency false in
               let q7 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)
               have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q23 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i)))
                 (q6 : Rep q4.stage r q5) => have q20 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run (q8.run i)))) (q10 : Rep q8.stage t q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Stage)
                 (fixed Stage) _ p _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q7 _ r _ (fun i => q5
                 (q8.run i)) q11 (Rep.reidx q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.1.2) q7 _ t _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 = ρ.2) _ _ q13 :); have q19 := (fun
                 (q15 : Reidx q8.stage) (q16 : ∀ (i : ShelfModel.Sample), q5 (q8.run (q15.run i)) = q9 (q15.run i)) => have q18 := (Transfer.finish _ _ (@Transfer.tr_eq _ q7 _ r t _ _ (@Rep.reidx _ q7 _ r _ (Rep.reidx q6 q8) q15)
                 (@Rep.reidx _ q7 _ t q9 q10 q15)) (fun (q17 : ShelfModel.Sample) => q0 (q16 q17)) :); (Transfer.doneBase q15.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ h _ q14 q19 :) :); have q21 := (Transfer.Prog.models_push _
                 (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q21 :);
                 (Transfer.discharge _ _ _ _ _ q22 q20 :) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 Recipe ρ.2) _ _ q24 :); (Transfer.discharge _ _ _ _ _ q25 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q26 :)
               exact Transfer.doneClose _ _ q28); clear p a f run_congr r t h; intro p r t h); exact h

theorem run_add {r t v : Stories p} (h : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) × Recipe (delta% (delta% (delta% ρ.1).1).2)) × Recipe
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Recipe.table (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) = Recipe.table (delta% (delta% ρ.1).2)
  (delta% (delta% (delta% ρ.1).1).2) + Recipe.table (delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) × Recipe
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Recipe (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) (fun ρ => Recipe (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readType
  ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) (fun ρ => Step
  (delta% (delta% ρ.1).2)) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
  Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) v) f) r) t))) :
    a.run v f = a.run r f + a.run t f := by
  apply a.play_add; (suffices q0 : ∀ {x12 : Stage}, ∀ {x13 : Recipe x12}, ∀ (x14 : Step x12), ∀ {x15 : Recipe x12}, ∀ {x16 : Recipe x12}, (Recipe.table x13 x14 = Recipe.table x15 x14 + Recipe.table x16 x14) → @And (Gate (Stage.stock x12)
                       (Recipe.table x15 x14)) (@And (Gate (Stage.stock x12) (Recipe.table x16 x14)) (@And (Gate (Stage.stock x12) (Recipe.table x13 x14)) (@Eq (Gates x12) (Recipe.table x13 x14) (@HAdd.hAdd (Gates x12) (Gates x12)
                       (Gates x12) _ (Recipe.table x15 x14) (Recipe.table x16 x14))))) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q4 := fixed Stage
                        let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                        let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8
                        let q48 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8
                        let q50 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q9 q8 r) f
                        have q56 := fun (q32 : ShelfModel.Stage) => have q54 := (fun (q33 : ShelfModel.Sample → Stage) (q34 : Rep q32 p q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q33
                          (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q35 :); have q53 := (fun (q37 : Reidx q32) (q38 : (i : ShelfModel.Sample) → Recipe (q33 (q37.run i)))
                          (q39 : Rep q37.stage r q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q33 (q37.run i)) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q34 q37) :);
                          have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q40 :); have q52 := (fun (q42 : Reidx q37.stage) (q43 : (i : ShelfModel.Sample) → Step (q33 (q37.run (q42.run i)))) (q44 : Rep q42.stage f q43) =>
                          have q45 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q33 (q37.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q34 q37) q42) :);
                          have q46 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ r _ (fun i => q38 (q42.run i)) q45 (Rep.reidx q39 q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                          (Steps p) _ f _ q43 q46 q44 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q45 :); have q51 := (@Transfer.Prog.fits q42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                          (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q50 q48 (fun i => ⟨⟨⟨PUnit.unit, q33 (q37.run (q42.run i))⟩, q38 (q42.run i)⟩, q43 i⟩) q47 q49 :);
                          (Transfer.doneBase q42.stage _ q51 :) :); (Transfer.discharge _ _ _ _ _ q41 q52 :) :); (Transfer.discharge _ _ _ _ _ q36 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stage) q54 :)
                        have q62 := Transfer.doneClose _ _ q56
                        let q63 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q50 q48 q62
                        let q82 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q9 q8 t) f
                        have q88 := fun (q65 : ShelfModel.Stage) => have q86 := (fun (q66 : ShelfModel.Sample → Stage) (q67 : Rep q65 p q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q66
                          (@Transfer.Prog.models_empty q65) q67 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q68 :); have q85 := (fun (q70 : Reidx q65) (q71 : (i : ShelfModel.Sample) → Recipe (q66 (q70.run i)))
                          (q72 : Rep q70.stage t q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q66 (q70.run i)) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q67 q70) :);
                          have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q73 :); have q84 := (fun (q75 : Reidx q70.stage) (q76 : (i : ShelfModel.Sample) → Step (q66 (q70.run (q75.run i)))) (q77 : Rep q75.stage f q76) =>
                          have q78 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q66 (q70.run (q75.run i))) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q67 q70) q75) :);
                          have q79 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ t _ (fun i => q71 (q75.run i)) q78 (Rep.reidx q72 q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                          (Steps p) _ f _ q76 q79 q77 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q78 :); have q83 := (@Transfer.Prog.fits q75.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                          (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q82 q48 (fun i => ⟨⟨⟨PUnit.unit, q66 (q70.run (q75.run i))⟩, q71 (q75.run i)⟩, q76 i⟩) q80 q81 :);
                          (Transfer.doneBase q75.stage _ q83 :) :); (Transfer.discharge _ _ _ _ _ q74 q84 :) :); (Transfer.discharge _ _ _ _ _ q69 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Stage) q86 :)
                        let q90 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q48 q8 q63
                        have q91 := Transfer.doneClose _ _ q88
                        let q92 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q82 q48 q91
                        let q111 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q9 q8 v) f
                        have q117 := fun (q94 : ShelfModel.Stage) => have q115 := (fun (q95 : ShelfModel.Sample → Stage) (q96 : Rep q94 p q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q95
                          (@Transfer.Prog.models_empty q94) q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q97 :); have q114 := (fun (q99 : Reidx q94) (q100 : (i : ShelfModel.Sample) → Recipe (q95 (q99.run i)))
                          (q101 : Rep q99.stage v q100) => have q102 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q95 (q99.run i)) (@Transfer.Prog.models_empty q99.stage) (Rep.reidx q96 q99) :);
                          have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q102 :); have q113 := (fun (q104 : Reidx q99.stage) (q105 : (i : ShelfModel.Sample) → Step (q95 (q99.run (q104.run i))))
                          (q106 : Rep q104.stage f q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q95 (q99.run (q104.run i))) (@Transfer.Prog.models_empty q104.stage) (Rep.reidx
                          (Rep.reidx q96 q99) q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ v _ (fun i => q100 (q104.run i)) q107 (Rep.reidx q101 q104) :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
                          Step ρ.1.2) (Steps p) _ f _ q105 q108 q106 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q107 :); have q112 := (@Transfer.Prog.fits q104.stage
                          ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q111 q48 (fun i => ⟨⟨⟨PUnit.unit, q95 (q99.run (q104.run i))⟩, q100
                          (q104.run i)⟩, q105 i⟩) q109 q110 :); (Transfer.doneBase q104.stage _ q112 :) :); (Transfer.discharge _ _ _ _ _ q103 q113 :) :); (Transfer.discharge _ _ _ _ _ q98 q114 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q94 Type Stage) q115 :)
                        have q119 := Transfer.doneClose _ _ q117
                        have q136 := fun (q1 : ShelfModel.Stage) => have q134 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q131 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run i)))
                          (q7 : Rep q5.stage v q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q10 :); have q130 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Step (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage f q13) =>
                          have q127 := (fun (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run (q12.run (q15.run i))))) (q17 : Rep q15.stage r q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                          Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Recipe ρ.2) _ _ q18 :); have q126 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run (q12.run (q15.run (q20.run i)))))) (q22 : Rep q20.stage t q21) => have q23 := (Rep.reidx
                          (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q15) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run (q20.run i)))))
                          (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ v _ (fun i => q6 (q12.run (q15.run (q20.run i)))) q24 (Rep.reidx (Rep.reidx
                          (Rep.reidx q7 q12) q15) q20) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q13 (q15.run (q20.run i))) q25 (@Rep.reidx _ _ _ f _
                          (@Rep.reidx _ _ _ f q13 q14 q15) q20) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.1.1.2) q9 _ r _ (fun i => q16 (q20.run i)) q26 (@Rep.reidx _ q9 _ r q16 q17 q20) :);
                          have q28 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.1.1.1.2) q9 _ t _ q21 q27 q22 :); have q29 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                          Recipe.table ρ.1.1.1.2 ρ.1.1.2 = Recipe.table ρ.1.2 ρ.1.1.2 + Recipe.table ρ.2 ρ.1.1.2) _ _ q28 :); have q125 := (fun (q30 : Reidx q20.stage) (q31 : ∀ (i : ShelfModel.Sample), Recipe.table (q6 (q12.run (q15.run
                          (q20.run (q30.run i))))) (q13 (q15.run (q20.run (q30.run i)))) = Recipe.table (q16 (q20.run (q30.run i))) (q13 (q15.run (q20.run (q30.run i)))) + Recipe.table (q21 (q30.run i)) (q13 (q15.run (q20.run
                          (q30.run i))))) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q15.run (q20.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage)
                          (@Rep.reidx _ q4 _ p _ q23 q30) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ r _ (fun i => q16 (q20.run (q30.run i))) q57 (Rep.reidx (@Rep.reidx _ q9 _ r q16 q17 q20) q30) :);
                          have q59 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q13 q14 q15) q20) q30 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ (fun i => q13 (q15.run (q20.run
                          (q30.run i)))) q58 q59 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q56) _ q60 :); have q64 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
                          Gates ρ.2) q48 q8 q63 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q20.run (q30.run i)))))⟩) (fun i => Recipe.table (q16 (q20.run (q30.run i))) (q13 (q15.run (q20.run (q30.run i)))))
                          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ q23 q30)) q61 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _
                          (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ q9 q8 t _ _ q57 (@Rep.reidx _ q9 _ t q21 q22 q30)) q59) :); have q93 := (@Transfer.Prog.models_push q30.stage
                          ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q48 q90 q92 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q20.run (q30.run i)))))⟩, Recipe.table (q16 (q20.run (q30.run i))) (q13 (q15.run
                          (q20.run (q30.run i))))⟩) (fun i => Recipe.table (q21 (q30.run i)) (q13 (q15.run (q20.run (q30.run i))))) q64 q89 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _
                          (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ _ _ q9 q8 v _ _ q57 (@Rep.reidx _ q9 _ v _ (Rep.reidx (Rep.reidx (Rep.reidx q7 q12) q15) q20) q30)) q59) :);
                          have q120 := (@Transfer.Prog.models_push q30.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q48 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
                          (fun ρ => Gates ρ.1.2) q48 q90 q92) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q111 q48 q119)
                          (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q15.run (q20.run (q30.run i)))))⟩, Recipe.table (q16 (q20.run (q30.run i))) (q13 (q15.run (q20.run (q30.run i))))⟩, Recipe.table (q21 (q30.run i)) (q13 (q15.run
                          (q20.run (q30.run i))))⟩) (fun i => Recipe.table (q6 (q12.run (q15.run (q20.run (q30.run i))))) (q13 (q15.run (q20.run (q30.run i))))) q93 q118 :); have q121 := (Transfer.Prog.tr_readProp _ (fun ρ => Gate
                          (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q120 :); have q123 := (fun (q122 : ShelfModel.Sample) => q0 _ (q31 q122) :);
                          (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q121 q123) :) :); (Transfer.dischargeProof _ _ _ h _ q29 q125 :) :); (Transfer.discharge _ _ _ _ _ q19 q126 :) :); have q128 := (Transfer.Prog.models_push _
                          (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ =>
                          Recipe ρ.2) _ _ q128 :); (Transfer.discharge _ _ _ _ _ q129 q127 :) :); (Transfer.discharge _ _ _ _ _ q11 q130 :) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2
                          (@Transfer.Prog.models_empty q1) q3 :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q132 :); (Transfer.discharge _ _ _ _ _ q133 q131 :) :);
                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q134 :)
                        exact Transfer.doneClose _ _ q136); clear p a f run_add r t v h; intro p v f r t h)
  exact ⟨r.gate _,t.gate _,v.gate _,h⟩

/-- Exact commuting square with common recipe. -/
theorem cross {f g f' g' : Steps p} (d : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) × Step (delta% (delta% (delta% ρ.1).1).2)) × Step
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun ρ => Diamond (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) × Step (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Step (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Steps p) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) × Step (delta% (delta% ρ.1).2)) (fun ρ => Step (delta% (delta% (delta% ρ.1).1).2)) (Steps p) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Step (delta% ρ.2)) (fun ρ => Step
  (delta% (delta% ρ.1).2)) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Step (delta% ρ.2)) (Steps p) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) f) g) f') g'))) :
    (a.run r g').comp (a.run r f) = (a.run r f').comp (a.run r g) := by
  apply a.square; (suffices q0 : ∀ {p : Stage} {f g f' g' : Step p}, Diamond f g f' g' → ∀ (r : Recipe p), Gate (Stage.stock p) (Recipe.table r g') ∧ Gate (Stage.stock p) (Recipe.table r f) ∧ Gate (Stage.stock p) (Recipe.table r f') ∧ Gate
                     (Stage.stock p) (Recipe.table r g) ∧ Square (Stage.e p) (Stage.stock p) (Recipe.table r g') (Recipe.table r f) (Recipe.table r f') (Recipe.table r g) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      let q4 := fixed Stage
                      let q31 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                      let q32 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q31
                      let q49 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q31
                      let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q32 q31 r
                      let q52 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) q51 g'
                      have q58 := fun (q33 : ShelfModel.Stage) => have q56 := (fun (q34 : ShelfModel.Sample → Stage) (q35 : Rep q33 p q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q34
                        (@Transfer.Prog.models_empty q33) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q36 :); have q55 := (fun (q38 : Reidx q33) (q39 : (i : ShelfModel.Sample) → Recipe (q34 (q38.run i)))
                        (q40 : Rep q38.stage r q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q34 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q35 q38) :);
                        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q41 :); have q54 := (fun (q43 : Reidx q38.stage) (q44 : (i : ShelfModel.Sample) → Step (q34 (q38.run (q43.run i)))) (q45 : Rep q43.stage g' q44) =>
                        have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q34 (q38.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q35 q38) q43) :);
                        have q47 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q39 (q43.run i)) q46 (Rep.reidx q40 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                        (Steps p) _ g' _ q44 q47 q45 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q46 :); have q53 := (@Transfer.Prog.fits q43.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                        (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q52 q49 (fun i => ⟨⟨⟨PUnit.unit, q34 (q38.run (q43.run i))⟩, q39 (q43.run i)⟩, q44 i⟩) q48 q50 :);
                        (Transfer.doneBase q43.stage _ q53 :) :); (Transfer.discharge _ _ _ _ _ q42 q54 :) :); (Transfer.discharge _ _ _ _ _ q37 q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type Stage) q56 :)
                      have q63 := Transfer.doneClose _ _ q58
                      let q64 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q52 q49 q63
                      let q83 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) q51 f
                      have q89 := fun (q66 : ShelfModel.Stage) => have q87 := (fun (q67 : ShelfModel.Sample → Stage) (q68 : Rep q66 p q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q67
                        (@Transfer.Prog.models_empty q66) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q69 :); have q86 := (fun (q71 : Reidx q66) (q72 : (i : ShelfModel.Sample) → Recipe (q67 (q71.run i)))
                        (q73 : Rep q71.stage r q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q67 (q71.run i)) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q68 q71) :);
                        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q74 :); have q85 := (fun (q76 : Reidx q71.stage) (q77 : (i : ShelfModel.Sample) → Step (q67 (q71.run (q76.run i)))) (q78 : Rep q76.stage f q77) =>
                        have q79 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q67 (q71.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q68 q71) q76) :);
                        have q80 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q72 (q76.run i)) q79 (Rep.reidx q73 q76) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                        (Steps p) _ f _ q77 q80 q78 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q79 :); have q84 := (@Transfer.Prog.fits q76.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                        (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q83 q49 (fun i => ⟨⟨⟨PUnit.unit, q67 (q71.run (q76.run i))⟩, q72 (q76.run i)⟩, q77 i⟩) q81 q82 :);
                        (Transfer.doneBase q76.stage _ q84 :) :); (Transfer.discharge _ _ _ _ _ q75 q85 :) :); (Transfer.discharge _ _ _ _ _ q70 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type Stage) q87 :)
                      let q91 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q49 q31 q64
                      have q92 := Transfer.doneClose _ _ q89
                      let q93 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q83 q49 q92
                      let q112 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) q51 f'
                      have q118 := fun (q95 : ShelfModel.Stage) => have q116 := (fun (q96 : ShelfModel.Sample → Stage) (q97 : Rep q95 p q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q96
                        (@Transfer.Prog.models_empty q95) q97 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q98 :); have q115 := (fun (q100 : Reidx q95) (q101 : (i : ShelfModel.Sample) → Recipe (q96 (q100.run i)))
                        (q102 : Rep q100.stage r q101) => have q103 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q96 (q100.run i)) (@Transfer.Prog.models_empty q100.stage) (Rep.reidx q97 q100) :);
                        have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q103 :); have q114 := (fun (q105 : Reidx q100.stage) (q106 : (i : ShelfModel.Sample) → Step (q96 (q100.run (q105.run i))))
                        (q107 : Rep q105.stage f' q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q96 (q100.run (q105.run i))) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx
                        (Rep.reidx q97 q100) q105) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q101 (q105.run i)) q108 (Rep.reidx q102 q105) :); have q110 := (Transfer.Prog.models_push _ (fun ρ =>
                        Step ρ.1.2) (Steps p) _ f' _ q106 q109 q107 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q108 :); have q113 := (@Transfer.Prog.fits q105.stage
                        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q112 q49 (fun i => ⟨⟨⟨PUnit.unit, q96 (q100.run (q105.run i))⟩, q101
                        (q105.run i)⟩, q106 i⟩) q110 q111 :); (Transfer.doneBase q105.stage _ q113 :) :); (Transfer.discharge _ _ _ _ _ q104 q114 :) :); (Transfer.discharge _ _ _ _ _ q99 q115 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type Stage) q116 :)
                      let q121 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q49 q91 q93
                      have q122 := Transfer.doneClose _ _ q118
                      let q123 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q112 q49 q122
                      let q142 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) q51 g
                      have q148 := fun (q125 : ShelfModel.Stage) => have q146 := (fun (q126 : ShelfModel.Sample → Stage) (q127 : Rep q125 p q126) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q126
                        (@Transfer.Prog.models_empty q125) q127 :); have q129 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q128 :); have q145 := (fun (q130 : Reidx q125) (q131 : (i : ShelfModel.Sample) → Recipe (q126
                        (q130.run i))) (q132 : Rep q130.stage r q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q126 (q130.run i)) (@Transfer.Prog.models_empty q130.stage) (Rep.reidx q127 q130) :);
                        have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q133 :); have q144 := (fun (q135 : Reidx q130.stage) (q136 : (i : ShelfModel.Sample) → Step (q126 (q130.run (q135.run i))))
                        (q137 : Rep q135.stage g q136) => have q138 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q126 (q130.run (q135.run i))) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx
                        (Rep.reidx q127 q130) q135) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ (fun i => q131 (q135.run i)) q138 (Rep.reidx q132 q135) :); have q140 := (Transfer.Prog.models_push _
                        (fun ρ => Step ρ.1.2) (Steps p) _ g _ q136 q139 q137 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q138 :); have q143 := (@Transfer.Prog.fits q135.stage
                        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q142 q49 (fun i => ⟨⟨⟨PUnit.unit, q126 (q130.run (q135.run i))⟩, q131
                        (q135.run i)⟩, q136 i⟩) q140 q141 :); (Transfer.doneBase q135.stage _ q143 :) :); (Transfer.discharge _ _ _ _ _ q134 q144 :) :); (Transfer.discharge _ _ _ _ _ q129 q145 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 Type Stage) q146 :)
                      have q152 := Transfer.doneClose _ _ q148
                      have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q169 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Step (q2 (q5.run i)))
                        (q7 : Rep q5.stage f q6) => have q166 := (fun (q8 : Reidx q5.stage) (q9 : (i : ShelfModel.Sample) → Step (q2 (q5.run (q8.run i)))) (q10 : Rep q8.stage g q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                        Stage) q4 _ p _ (fun i => q2 (q5.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q5) q8) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q11 :);
                        have q165 := (fun (q13 : Reidx q8.stage) (q14 : (i : ShelfModel.Sample) → Step (q2 (q5.run (q8.run (q13.run i))))) (q15 : Rep q13.stage f' q14) => have q162 := (fun (q16 : Reidx q13.stage)
                        (q17 : (i : ShelfModel.Sample) → Step (q2 (q5.run (q8.run (q13.run (q16.run i)))))) (q18 : Rep q16.stage g' q17) => have q19 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q13) q16 :);
                        have q20 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q8.run (q13.run (q16.run i))))) (@Transfer.Prog.models_empty q16.stage) q19 :); have q21 := (Transfer.Prog.models_push _
                        (fun ρ => Step ρ.2) (Steps p) _ f _ (fun i => q6 (q8.run (q13.run (q16.run i)))) q20 (Rep.reidx (Rep.reidx (Rep.reidx q7 q8) q13) q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                        (Steps p) _ g _ (fun i => q9 (q13.run (q16.run i))) q21 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q9 q10 q13) q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.1.2) (Steps p) _ f' _ (fun i => q14
                        (q16.run i)) q22 (@Rep.reidx _ _ _ f' q14 q15 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.1.1.2) (Steps p) _ g' _ q17 q23 q18 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                        Diamond ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q24 :); have q161 := (fun (q26 : Reidx q16.stage) (q27 : ∀ (i : ShelfModel.Sample), Diamond (q6 (q8.run (q13.run (q16.run (q26.run i))))) (q9 (q13.run (q16.run (q26.run i))))
                        (q14 (q16.run (q26.run i))) (q17 (q26.run i))) => have q158 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run (q8.run (q13.run (q16.run (q26.run (q28.run i))))))))
                        (q30 : Rep q28.stage r q29) => have q59 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q8.run (q13.run (q16.run (q26.run (q28.run i))))))) (@Transfer.Prog.models_empty q28.stage)
                        (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ q19 q26) q28) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q32 _ r _ q29 q59 q30 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                        (Steps p) _ g' _ (fun i => q17 (q26.run (q28.run i))) q60 (@Rep.reidx _ _ _ g' _ (@Rep.reidx _ _ _ g' q17 q18 q26) q28) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q61 :);
                        have q65 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q49 q31 q64 (fun i => ⟨PUnit.unit, q2 (q5.run (q8.run (q13.run (q16.run (q26.run (q28.run i))))))⟩) (fun i =>
                        Recipe.table (q29 i) (q17 (q26.run (q28.run i)))) (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ q19 q26) q28)) q62 :);
                        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ (@Transfer.Prog.models_push _ _ _ _ q51 f _ _ q60 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (Rep.reidx (Rep.reidx
                        (Rep.reidx q7 q8) q13) q16) q26) q28)) :); have q94 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q49 q91 q93 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run
                        (q13.run (q16.run (q26.run (q28.run i))))))⟩, Recipe.table (q29 i) (q17 (q26.run (q28.run i)))⟩) (fun i => Recipe.table (q29 i) (q6 (q8.run (q13.run (q16.run (q26.run (q28.run i))))))) q65 q90 :);
                        have q119 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f' _ (fun i => q14 (q16.run (q26.run (q28.run i)))) q60 (@Rep.reidx _ _ _ f' _ (@Rep.reidx _ _ _ f' _
                        (@Rep.reidx _ _ _ f' q14 q15 q16) q26) q28) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q118) _ q119 :); have q124 := (@Transfer.Prog.models_push q28.stage
                        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q49 q121 q123 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q13.run (q16.run (q26.run (q28.run i))))))⟩, Recipe.table (q29 i)
                        (q17 (q26.run (q28.run i)))⟩, Recipe.table (q29 i) (q6 (q8.run (q13.run (q16.run (q26.run (q28.run i))))))⟩) (fun i => Recipe.table (q29 i) (q14 (q16.run (q26.run (q28.run i))))) q94 q120 :); have q149 := (Rep.reidx
                        (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q9 q10 q13) q16) q26) q28 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ g _ (fun i => q9 (q13.run (q16.run (q26.run
                        (q28.run i))))) q60 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _ q150 :); have q153 := (@Transfer.Prog.models_push q28.stage
                        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q49 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ =>
                        Gates ρ.1.1.2) q49 q121 q123) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q142 q49 q152)
                        (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q13.run (q16.run (q26.run (q28.run i))))))⟩, Recipe.table (q29 i) (q17 (q26.run (q28.run i)))⟩, Recipe.table (q29 i) (q6 (q8.run (q13.run (q16.run (q26.run
                        (q28.run i))))))⟩, Recipe.table (q29 i) (q14 (q16.run (q26.run (q28.run i))))⟩) (fun i => Recipe.table (q29 i) (q9 (q13.run (q16.run (q26.run (q28.run i)))))) q124 q151 :);
                        have q154 := (@Transfer.Prog.tr_readProp q28.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) × Gates ρ.1.1.1.2) (fun ρ => Gate
                        (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Square (Stage.e ρ.1.1.1.1.2)
                        (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × Gates ρ.1.1.2) (fun ρ => Gates ρ.1.1.1.2) q49 (Transfer.Prog.push
                        ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => Gates ρ.1.1.2) q49 q121 q123) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table
                        (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q142 q49 q152)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q13.run (q16.run (q26.run (q28.run i))))))⟩, Recipe.table (q29 i) (q17 (q26.run
                        (q28.run i)))⟩, Recipe.table (q29 i) (q6 (q8.run (q13.run (q16.run (q26.run (q28.run i))))))⟩, Recipe.table (q29 i) (q14 (q16.run (q26.run (q28.run i))))⟩, Recipe.table (q29 i) (q9 (q13.run (q16.run (q26.run
                        (q28.run i)))))⟩) q153 :); have q156 := (fun (q155 : ShelfModel.Sample) => q0 (q27 (q28.run q155)) (q29 q155) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q154 q156) :) :);
                        have q159 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q8.run (q13.run (q16.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ p _ q19 q26) :);
                        have q160 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q159 :); (Transfer.discharge _ _ _ _ _ q160 q158 :) :); (Transfer.dischargeProof _ _ _ d _ q25 q161 :) :);
                        have q163 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q8.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q13) :);
                        have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q163 :); (Transfer.discharge _ _ _ _ _ q164 q162 :) :); (Transfer.discharge _ _ _ _ _ q12 q165 :) :); have q167 := (Transfer.Prog.models_push _
                        (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q168 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q167 :);
                        (Transfer.discharge _ _ _ _ _ q168 q166 :) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        Step ρ.2) _ _ q170 :); (Transfer.discharge _ _ _ _ _ q171 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q172 :)
                      exact Transfer.doneClose _ _ q174); clear p a r cross f g f' g' d; intro p f g f' g' d r)
  exact ⟨r.gate _,r.gate _,r.gate _,r.gate _,r.square _ d⟩

/-- Global phase shift in HX. -/
def wave (n : ℤˢ) := a.chip (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar (delta% (delta% ρ.1).2)) (fun ρ => rotor (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ =>
  ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) n) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                   (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q6 :); have q10 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 n q4) =>
                                   have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q4 q6 q5 :); have q9 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
                                   rotor ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) n) (Transfer.Prog.readType
                                   ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q8 :);
                                   (Transfer.doneBase q1 _ q9 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q12 :)
                                 exact Transfer.doneClose _ _ q14)))
theorem legal_wave : Legal a.wave := by unfold wave; exact fun I => plot_fun fun J r x a_1 => Plot.app (legal_chip a J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) ‹Plot x›))

theorem run_lock (n) : (a.run r f).comp (a.wave n) = (a.wave n).comp (a.run r f) := by
  apply a.swap; (suffices q0 : ∀ {p : Stage} (r : Recipe p) (f : Step p) (n : ℤ), Gate (Stage.stock p) (Recipe.table r f) ∧ Gate (Stage.stock p) (Recipe.table r f) ∧ Scalar (Stage.stock p) (rotor p n) ∧ Scalar (Stage.stock p)
                   (rotor p n) ∧ Stock.pre (Stage.stock p) (Recipe.table r f) (rotor p n) = Stock.post (Stage.stock p) (rotor p n) (Recipe.table r f) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                    let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q7
                    let q34 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q7
                    let q36 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8 q7 r) f
                    have q42 := fun (q18 : ShelfModel.Stage) => have q40 := (fun (q19 : ShelfModel.Sample → Stage) (q20 : Rep q18 p q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q19
                      (@Transfer.Prog.models_empty q18) q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q21 :); have q39 := (fun (q23 : Reidx q18) (q24 : (i : ShelfModel.Sample) → Recipe (q19 (q23.run i)))
                      (q25 : Rep q23.stage r q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q19 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q20 q23) :);
                      have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q26 :); have q38 := (fun (q28 : Reidx q23.stage) (q29 : (i : ShelfModel.Sample) → Step (q19 (q23.run (q28.run i)))) (q30 : Rep q28.stage f q29) =>
                      have q31 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q19 (q23.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q20 q23) q28) :);
                      have q32 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ r _ (fun i => q24 (q28.run i)) q31 (Rep.reidx q25 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                      (Steps p) _ f _ q29 q32 q30 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q31 :); have q37 := (@Transfer.Prog.fits q28.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                      (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q36 q34 (fun i => ⟨⟨⟨PUnit.unit, q19 (q23.run (q28.run i))⟩, q24 (q28.run i)⟩, q29 i⟩) q33 q35 :);
                      (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.discharge _ _ _ _ _ q27 q38 :) :); (Transfer.discharge _ _ _ _ _ q22 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stage) q40 :)
                    have q46 := Transfer.doneClose _ _ q42
                    let q47 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q36 q34 q46
                    let q49 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q34 q7 q47
                    let q59 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                    let q60 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q7 n
                    have q66 := fun (q51 : ShelfModel.Stage) => have q64 := (fun (q52 : ShelfModel.Sample → Stage) (q53 : Rep q51 p q52) => have q56 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q52
                      (@Transfer.Prog.models_empty q51) q53 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q56 :); have q62 := (fun (q54 : ShelfModel.Sample → ℤ) (q55 : Rep q51 n q54) =>
                      have q57 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q54 q56 q55 :); have q61 := (@Transfer.Prog.fits q51 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
                      rotor ρ.1.2 ρ.2) q60 q59 (fun i => ⟨⟨PUnit.unit, q52 i⟩, q54 i⟩) q57 q58 :); (Transfer.doneBase q51 _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℤ) q62 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type Stage) q64 :)
                    let q68 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => Gates ρ.1.2) q34 q49 q47
                    have q69 := Transfer.doneClose _ _ q66
                    let q70 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q60 q59 q69
                    have q87 := fun (q1 : ShelfModel.Stage) => have q85 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q82 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Recipe (q2 (q4.run i)))
                      (q6 : Rep q4.stage r q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q9 :); have q80 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Step (q2 (q4.run (q11.run i)))) => let q14 := (q11.stage :); fun
                      (q13 : Rep q14 f q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q14) (Rep.reidx (Rep.reidx q3 q4) q11) :);
                      have q43 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q8 _ r _ (fun i => q5 (q11.run i)) q17 (Rep.reidx q6 q11) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                      (Steps p) _ f _ q12 q43 q13 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q44 :); have q48 := (@Transfer.Prog.models_push q14 ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q34 q7 q47
                      (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run i))⟩) (fun i => Recipe.table (q5 (q11.run i)) (q12 i)) q17 q45 :); have q50 := (@Transfer.Prog.models_push q14 ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
                      Gates ρ.1.2) q34 q49 q47 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Recipe.table (q5 (q11.run i)) (q12 i)⟩) (fun i => Recipe.table (q5 (q11.run i)) (q12 i)) q48 q45 :); have q78 := (fun
                      (q15 : ShelfModel.Sample → ℤ) (q16 : Rep q14 n q15) => have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ (@Transfer.Prog.models_push q14 _ _ _ q7 n _ q15 q17 q16) :);
                      have q71 := (@Transfer.Prog.models_push q14 ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q59 q68 q70 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Recipe.table (q5
                      (q11.run i)) (q12 i)⟩, Recipe.table (q5 (q11.run i)) (q12 i)⟩) (fun i => rotor (q2 (q4.run (q11.run i))) (q15 i)) q50 q67 :); have q72 := (@Transfer.Prog.models_push q14
                      ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => ChipScalar ρ.1.1.1.2) q59 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2)
                      (fun ρ => ChipScalar ρ.1.1.2) q59 q68 q70) q70 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Recipe.table (q5 (q11.run i)) (q12 i)⟩, Recipe.table (q5 (q11.run i)) (q12 i)⟩, rotor (q2 (q4.run (q11.run i)))
                      (q15 i)⟩) (fun i => rotor (q2 (q4.run (q11.run i))) (q15 i)) q71 q67 :); have q73 := (@Transfer.Prog.tr_readProp q14
                      ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) × ChipScalar ρ.1.1.1.2) (fun ρ => Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate
                      (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Stock.pre (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.2 = Stock.post
                      (Stage.stock ρ.1.1.1.1.2) ρ.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => ChipScalar ρ.1.1.1.2) q59 (Transfer.Prog.push
                      ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q59 q68 q70) q70) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run i))⟩, Recipe.table (q5 (q11.run i)) (q12 i)⟩, Recipe.table
                      (q5 (q11.run i)) (q12 i)⟩, rotor (q2 (q4.run (q11.run i))) (q15 i)⟩, rotor (q2 (q4.run (q11.run i))) (q15 i)⟩) q72 :); have q76 := (fun (q74 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run q74))) (q5 (q11.run q74))
                      (q12 q74) (q15 q74) :); (Transfer.doneBase q14 _ (Transfer.finish _ _ q73 q76) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℤ) q78 :) :); (@Transfer.discharge.{0} q4.stage
                      (Transfer.charge ShelfModel.Stage.first (fixed ℤ) n) (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) × ChipScalar ρ.1.1.1.2) (fun ρ => Gate
                      (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ∧ Gate (Stage.stock ρ.1.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.1.2) ρ.2 ∧ Stock.pre
                      (Stage.stock ρ.1.1.1.1.2) ρ.1.1.1.2 ρ.1.2 = Stock.post (Stage.stock ρ.1.1.1.1.2) ρ.2 ρ.1.1.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ =>
                      ChipScalar ρ.1.1.1.2) q59 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × Gates ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q59 q68 q70) q70)) (Steps p) f (fun i => Step (q2 (q4.run i))) q10 q80 :) :);
                      have q83 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q83 :);
                      (Transfer.discharge _ _ _ _ _ q84 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q85 :)
                    exact Transfer.doneClose _ _ q87); clear p a r f run_lock n; intro p r f n)
  exact ⟨r.gate _, r.gate _, rotor.scalar .., rotor.scalar .., r.lock ..⟩

theorem phase {r t : Stories p} (n : ℤˢ) (h : (Transfer.Prog.readProp ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Recipe (delta% (delta% ρ.1).2)) × ℤ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) = Recipe.offset
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe (delta% ρ.2)) × Recipe (delta% (delta% ρ.1).2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe
  (delta% ρ.2)) (fun ρ => Recipe (delta% (delta% ρ.1).2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) t) r) n))) :
    a.run t f = (a.wave n).comp (a.run r f) := by
  apply a.post; (suffices q0 : ∀ {x12 : Stage}, ∀ {x13 : Recipe x12}, ∀ {x14 : Recipe x12}, ∀ (x15 : ℤ), (x13 = Recipe.offset x14 x15) → ∀ (x17 : Step x12), @And (Gate (Stage.stock x12) (Recipe.table x14 x17)) (@And (Scalar
                   (Stage.stock x12) (rotor x12 x15)) (@Eq (Gates x12) (Recipe.table x13 x17) (Stock.post (Stage.stock x12) (rotor x12 x15) (Recipe.table x14 x17)))) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q4 := fixed Stage
                    let q8 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
                    let q9 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q8
                    let q43 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q8
                    let q45 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q9 q8 r) f
                    have q51 := fun (q27 : ShelfModel.Stage) => have q49 := (fun (q28 : ShelfModel.Sample → Stage) (q29 : Rep q27 p q28) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q28
                      (@Transfer.Prog.models_empty q27) q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q30 :); have q48 := (fun (q32 : Reidx q27) (q33 : (i : ShelfModel.Sample) → Recipe (q28 (q32.run i)))
                      (q34 : Rep q32.stage r q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q28 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q29 q32) :);
                      have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q35 :); have q47 := (fun (q37 : Reidx q32.stage) (q38 : (i : ShelfModel.Sample) → Step (q28 (q32.run (q37.run i)))) (q39 : Rep q37.stage f q38) =>
                      have q40 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q28 (q32.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q29 q32) q37) :);
                      have q41 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ r _ (fun i => q33 (q37.run i)) q40 (Rep.reidx q34 q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                      (Steps p) _ f _ q38 q41 q39 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q40 :); have q46 := (@Transfer.Prog.fits q37.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                      (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q45 q43 (fun i => ⟨⟨⟨PUnit.unit, q28 (q32.run (q37.run i))⟩, q33 (q37.run i)⟩, q38 i⟩) q42 q44 :);
                      (Transfer.doneBase q37.stage _ q46 :) :); (Transfer.discharge _ _ _ _ _ q36 q47 :) :); (Transfer.discharge _ _ _ _ _ q31 q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 Type Stage) q49 :)
                    have q57 := Transfer.doneClose _ _ q51
                    let q58 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q45 q43 q57
                    let q68 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q8
                    let q69 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q8 n
                    have q75 := fun (q60 : ShelfModel.Stage) => have q73 := (fun (q61 : ShelfModel.Sample → Stage) (q62 : Rep q60 p q61) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q61
                      (@Transfer.Prog.models_empty q60) q62 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q65 :); have q71 := (fun (q63 : ShelfModel.Sample → ℤ) (q64 : Rep q60 n q63) =>
                      have q66 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q63 q65 q64 :); have q70 := (@Transfer.Prog.fits q60 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
                      rotor ρ.1.2 ρ.2) q69 q68 (fun i => ⟨⟨PUnit.unit, q61 i⟩, q63 i⟩) q66 q67 :); (Transfer.doneBase q60 _ q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type ℤ) q71 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 Type Stage) q73 :)
                    let q77 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Gates ρ.2) q43 q8 q58
                    have q78 := Transfer.doneClose _ _ q75
                    let q79 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q69 q68 q78
                    let q98 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) (fun ρ => Step ρ.1.2) (Steps p) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Recipe ρ.2) q9 q8 t) f
                    have q104 := fun (q81 : ShelfModel.Stage) => have q102 := (fun (q82 : ShelfModel.Sample → Stage) (q83 : Rep q81 p q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q82
                      (@Transfer.Prog.models_empty q81) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q84 :); have q101 := (fun (q86 : Reidx q81) (q87 : (i : ShelfModel.Sample) → Recipe (q82 (q86.run i)))
                      (q88 : Rep q86.stage t q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q82 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q83 q86) :);
                      have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q89 :); have q100 := (fun (q91 : Reidx q86.stage) (q92 : (i : ShelfModel.Sample) → Step (q82 (q86.run (q91.run i)))) (q93 : Rep q91.stage f q92) =>
                      have q94 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q82 (q86.run (q91.run i))) (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q83 q86) q91) :);
                      have q95 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ t _ (fun i => q87 (q91.run i)) q94 (Rep.reidx q88 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                      (Steps p) _ f _ q92 q95 q93 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Gates ρ.2) _ _ q94 :); have q99 := (@Transfer.Prog.fits q91.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2)
                      (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q98 q43 (fun i => ⟨⟨⟨PUnit.unit, q82 (q86.run (q91.run i))⟩, q87 (q91.run i)⟩, q92 i⟩) q96 q97 :);
                      (Transfer.doneBase q91.stage _ q99 :) :); (Transfer.discharge _ _ _ _ _ q90 q100 :) :); (Transfer.discharge _ _ _ _ _ q85 q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type Stage) q102 :)
                    have q108 := Transfer.doneClose _ _ q104
                    have q126 := fun (q1 : ShelfModel.Stage) => have q124 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q121 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run i)))
                      (q7 : Rep q5.stage t q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
                      have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q10 :); have q120 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Recipe (q2 (q5.run (q12.run i)))) (q14 : Rep q12.stage r q13) =>
                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :);
                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ t _ (fun i => q6 (q12.run i)) q17 (Rep.reidx q7 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.1.2) q9 _ r _ q13 q18 q14 :);
                      have q118 := (fun (q15 : ShelfModel.Sample → ℤ) (q16 : Rep q12.stage n q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      ρ.1.1.2 = Recipe.offset ρ.1.2 ρ.2) _ _ q20 :); have q117 := (fun (q22 : Reidx q12.stage) (q23 : ∀ (i : ShelfModel.Sample), q6 (q12.run (q22.run i)) = Recipe.offset (q13 (q22.run i)) (q15 (q22.run i))) =>
                      have q114 := (fun (q24 : Reidx q22.stage) (q25 : (i : ShelfModel.Sample) → Step (q2 (q5.run (q12.run (q22.run (q24.run i)))))) (q26 : Rep q24.stage f q25) => have q52 := (Rep.reidx (Rep.reidx (Rep.reidx
                      (Rep.reidx q3 q5) q12) q22) q24 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q22.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q52 :);
                      have q54 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ r _ (fun i => q13 (q22.run (q24.run i))) q53 (Rep.reidx (Rep.reidx q14 q22) q24) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2)
                      (Steps p) _ f _ q25 q54 q26 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q51) _ q55 :); have q59 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Stage) (fun ρ =>
                      Gates ρ.2) q43 q8 q58 (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run (q22.run (q24.run i))))⟩) (fun i => Recipe.table (q13 (q22.run (q24.run i))) (q25 i)) (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p _ _
                      (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p _ (@Rep.reidx _ q4 _ p _ (Rep.reidx (Rep.reidx q3 q5) q12) q22) q24)) q56 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _
                      (@Transfer.Prog.models_push _ _ _ _ q8 n _ _ q53 (@Rep.reidx _ _ _ n _ (@Rep.reidx _ _ _ n q15 q16 q22) q24)) :); have q80 := (@Transfer.Prog.models_push q24.stage ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ =>
                      ChipScalar ρ.1.2) q68 q77 q79 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q12.run (q22.run (q24.run i))))⟩, Recipe.table (q13 (q22.run (q24.run i))) (q25 i)⟩) (fun i => rotor (q2 (q5.run (q12.run (q22.run (q24.run i))))) (q15
                      (q22.run (q24.run i)))) q59 q76 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Recipe ρ.2) q9 _ t _ (fun i => q6 (q12.run (q22.run (q24.run i)))) q53 (@Rep.reidx _ q9 _ t _ (@Rep.reidx _ q9 _ t _
                      (Rep.reidx q7 q12) q22) q24) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Step ρ.1.2) (Steps p) _ f _ q25 q105 q26 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q106 :);
                      have q109 := (@Transfer.Prog.models_push q24.stage ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q43 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2)
                      (fun ρ => ChipScalar ρ.1.2) q68 q77 q79) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q98 q43 q108)
                      (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q12.run (q22.run (q24.run i))))⟩, Recipe.table (q13 (q22.run (q24.run i))) (q25 i)⟩, rotor (q2 (q5.run (q12.run (q22.run (q24.run i))))) (q15 (q22.run (q24.run i)))⟩) (fun i =>
                      Recipe.table (q6 (q12.run (q22.run (q24.run i)))) (q25 i)) q80 q107 :); have q110 := (@Transfer.Prog.tr_readProp q24.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) × Gates ρ.1.1.2)
                      (fun ρ => Gate (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.post (Stage.stock ρ.1.1.1.2) ρ.1.2 ρ.1.1.2) (Transfer.Prog.push
                      ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) × ChipScalar ρ.1.2) (fun ρ => Gates ρ.1.1.2) q43 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × Gates ρ.2) (fun ρ => ChipScalar ρ.1.2) q68 q77 q79)
                      (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × Recipe ρ.2) × Step ρ.1.2) (fun ρ => Stock.Table (Stage.stock ρ.1.1.2)) (fun ρ => Recipe.table ρ.1.2 ρ.2) q98 q43 q108)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run
                      (q12.run (q22.run (q24.run i))))⟩, Recipe.table (q13 (q22.run (q24.run i))) (q25 i)⟩, rotor (q2 (q5.run (q12.run (q22.run (q24.run i))))) (q15 (q22.run (q24.run i)))⟩, Recipe.table (q6 (q12.run (q22.run (q24.run i))))
                      (q25 i)⟩) q109 :); have q112 := (fun (q111 : ShelfModel.Sample) => q0 _ (q23 (q24.run q111)) (q25 q111) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q110 q112) :) :);
                      have q115 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ (fun i => q2 (q5.run (q12.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q22) :);
                      have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Step ρ.2) _ _ q115 :); (Transfer.discharge _ _ _ _ _ q116 q114 :) :); (Transfer.dischargeProof _ _ _ h _ q21 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _
                      (@Transfer.tr_std q12.stage Type ℤ) q118 :) :); (Transfer.discharge _ _ _ _ _ q11 q120 :) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                      have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Recipe ρ.2) _ _ q122 :); (Transfer.discharge _ _ _ _ _ q123 q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q124 :)
                    exact Transfer.doneClose _ _ q126); clear p a f phase r t n h; intro p t r n h f); subst t
  exact ⟨r.gate _,rotor.scalar ..,(r.post ..).symm⟩

theorem wave_stable {P : Window p} (h : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Stage) × Scope (delta% ρ.2)) (fun ρ => Rotates (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2))
  (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage)
  (fixed Stage) Transfer.Prog.empty p) P))) (n) :
    (a.wave n).image (a.view P) ≤ a.view P := by
  apply a.chip_sends; (suffices q0 : ∀ {p : Stage} {P : Scope p}, Rotates P → ∀ (n : ℤ), Scalar (Stage.stock p) (rotor p n) ∧ ∀ (j i : (Stage.stock p).slot), rotor p n j i ≠ 0 → P i → P j from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q7 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                          let q8 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => Scope ρ.2) q7
                          let q25 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q7
                          let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q7 n
                          have q32 := fun (q17 : ShelfModel.Stage) => have q30 := (fun (q18 : ShelfModel.Sample → Stage) (q19 : Rep q17 p q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q18
                            (@Transfer.Prog.models_empty q17) q19 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q22 :); have q28 := (fun (q20 : ShelfModel.Sample → ℤ) (q21 : Rep q17 n q20) =>
                            have q23 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q20 q22 q21 :); have q27 := (@Transfer.Prog.fits q17 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
                            rotor ρ.1.2 ρ.2) q26 q25 (fun i => ⟨⟨PUnit.unit, q18 i⟩, q20 i⟩) q23 q24 :); (Transfer.doneBase q17 _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℤ) q28 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Stage) q30 :)
                          have q34 := Transfer.doneClose _ _ q32
                          have q50 := fun (q1 : ShelfModel.Stage) => have q48 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q45 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Scope (q2 (q4.run i)))
                            (q6 : Rep q4.stage P q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                            have q10 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.2) q8 _ P _ q5 q9 q6 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Rotates ρ.2) _ _ q10 :); have q44 := (fun (q12 : Reidx q4.stage)
                            (q13 : ∀ (i : ShelfModel.Sample), Rotates (q5 (q12.run i))) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ (fun i => q2 (q4.run (q12.run i)))
                            (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q4) q12) :); have q42 := (fun (q14 : ShelfModel.Sample → ℤ) (q15 : Rep q12.stage n q14) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _
                            (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ _ q7 n _ q14 q16 q15) :); have q35 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q25 q7
                            (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q26 q25 q34) (fun i => ⟨PUnit.unit, q2 (q4.run (q12.run i))⟩) (fun i => rotor (q2 (q4.run
                            (q12.run i))) (q14 i)) q16 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Scope ρ.1.2) q8 _ P _ (fun i => q5 (q12.run i)) q35 (Rep.reidx q6 q12) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                            Scope ρ.1.1.2) q8 _ P _ (fun i => q5 (q12.run i)) q36 (Rep.reidx q6 q12) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar
                            (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ ∀ (j i : (Stage.stock ρ.1.1.1.2).slot), ρ.1.1.2 j i ≠ 0 → ρ.1.2 i → ρ.2 j) _ _ q37 :); have q40 := (fun (q39 : ShelfModel.Sample) => q0 (q13 q39) (q14 q39) :);
                            (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q38 q40) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℤ) q42 :) :); (Transfer.dischargeProof _ _ _ h _ q11 q44 :) :);
                            have q46 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Scope ρ.2) _ _ q46 :);
                            (Transfer.discharge _ _ _ _ _ q47 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q48 :)
                          exact Transfer.doneClose _ _ q50); clear p a wave_stable P h n; intro p P h n)
  exact ⟨rotor.scalar .., h.sends _⟩

theorem wave_zero : a.wave 0 = .id V :=
  a.chip_identity (by (suffices q0 : ∀ {x7 : Stage}, @Eq (ChipScalar x7) (@rotor x7 (@OfNat.ofNat ℤ (nat_lit 0) Zero.toOfNat0)) (Stock.identity (Stage.stock x7)) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
                          let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q10
                          let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q10 0
                          have q21 := fun (q5 : ShelfModel.Stage) => have q19 := (fun (q6 : ShelfModel.Sample → Stage) (q7 : Rep q5 p q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q6
                            (@Transfer.Prog.models_empty q5) q7 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q12 :); have q17 := (fun (q8 : ShelfModel.Sample → ℤ) (q9 : @Rep q5 (fixed ℤ) (fun i => ℤ) 0 q8) =>
                            have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ q8 q12 q9 :); have q16 := (@Transfer.Prog.fits q5 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
                            rotor ρ.1.2 ρ.2) q15 q11 (fun i => ⟨⟨PUnit.unit, q6 i⟩, q8 i⟩) q13 q14 :); (Transfer.doneBase q5 _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type ℤ) q17 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5 Type Stage) q19 :)
                          have q24 := Transfer.doneClose _ _ q21
                          have q31 := fun (q1 : ShelfModel.Stage) => have q29 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q4 (@Transfer.tr_std q1 ℤ 0) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
                            (Transfer.doneClose _ _ q21) _ q22 :); have q25 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q11 q10 (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ =>
                            ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q15 q11 q24) (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => rotor (q2 i) 0) q4 q23 :); have q26 := (@Transfer.Prog.tr_readProp q1
                            ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ρ.2 = Stock.identity (Stage.stock ρ.1.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q11 q10 (Transfer.Prog.read
                            ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q15 q11 q24)) (fun i => ⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i) 0⟩) q25 :); have q28 := (Transfer.finish _ _ q26 (fun
                            (q27 : ShelfModel.Sample) => @q0 (q2 q27)) :); (Transfer.doneBase q1 _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q29 :)
                          exact Transfer.doneClose _ _ q31); clear p a wave_zero; intro p); exact rotor.zero _)

theorem wave_add (m n) : a.wave (m+n) = (a.wave m).comp (a.wave n) := by
  apply a.chip_mul
  (suffices q0 : ∀ {p : Stage} (m n : ℤ), Scalar (Stage.stock p) (rotor p m) ∧ Scalar (Stage.stock p) (rotor p n) ∧ rotor p (m + n) = Stock.mul (Stage.stock p) (rotor p m) (rotor p n) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q14 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      let q15 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q14
      let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q14 m
      have q25 := fun (q9 : ShelfModel.Stage) => have q23 := (fun (q10 : ShelfModel.Sample → Stage) (q11 : Rep q9 p q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q10
        (@Transfer.Prog.models_empty q9) q11 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q16 :); have q21 := (fun (q12 : ShelfModel.Sample → ℤ) (q13 : Rep q9 m q12) => have q17 := (Transfer.Prog.models_push _
        (fun ρ => ℤ) (fixed ℤ) _ m _ q12 q16 q13 :); have q20 := (@Transfer.Prog.fits q9 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q19 q15 (fun i => ⟨⟨PUnit.unit, q10 i⟩, q12 i⟩) q17 q18 :);
        (Transfer.doneBase q9 _ q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℤ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type Stage) q23 :)
      have q28 := Transfer.doneClose _ _ q25
      let q29 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q19 q15 q28
      let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q14 n
      have q45 := fun (q31 : ShelfModel.Stage) => have q43 := (fun (q32 : ShelfModel.Sample → Stage) (q33 : Rep q31 p q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q36 :); have q41 := (fun (q34 : ShelfModel.Sample → ℤ) (q35 : Rep q31 n q34) =>
        have q37 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q34 q36 q35 :); have q40 := (@Transfer.Prog.fits q31 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q39 q15 (fun i =>
        ⟨⟨PUnit.unit, q32 i⟩, q34 i⟩) q37 q38 :); (Transfer.doneBase q31 _ q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℤ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Stage) q43 :)
      let q48 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q15 q14 q29
      have q49 := Transfer.doneClose _ _ q45
      let q50 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q39 q15 q49
      let q60 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q14 (m + n)
      have q66 := fun (q52 : ShelfModel.Stage) => have q64 := (fun (q53 : ShelfModel.Sample → Stage) (q54 : Rep q52 p q53) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q53
        (@Transfer.Prog.models_empty q52) q54 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q57 :); have q62 := (fun (q55 : ShelfModel.Sample → ℤ) (q56 : Rep q52 (m + n) q55) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (m + n) _ q55 q57 q56 :); have q61 := (@Transfer.Prog.fits q52 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q60 q15
        (fun i => ⟨⟨PUnit.unit, q53 i⟩, q55 i⟩) q58 q59 :); (Transfer.doneBase q52 _ q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type ℤ) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type Stage) q64 :)
      have q72 := Transfer.doneClose _ _ q66
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q80 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 m q4) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ q4 q8 q5 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q25) _ q26 :); have q30 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q15 q14 q29 (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => rotor (q2 i) (q4 i)) q8 q27 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ m _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q78 := (fun (q6 : ShelfModel.Sample → ℤ) (q7 : Rep q1 n q6) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        ℤ) (fixed ℤ) _ n _ q6 q8 q7 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q45) _ q46 :); have q51 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
        ChipScalar ρ.1.2) q15 q48 q50 (fun i => ⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i) (q4 i)⟩) (fun i => rotor (q2 i) (q6 i)) q30 q47 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q6 q67 q7 :);
        have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd m n) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (m + n) _ (fun i => q4 i + q6 i) q8 q69 :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ q70 :); have q73 := (@Transfer.Prog.models_push q1 ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ =>
        ChipScalar ρ.1.1.2) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q15 q48 q50) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ =>
        rotor ρ.1.2 ρ.2) q60 q15 q72) (fun i => ⟨⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i) (q4 i)⟩, rotor (q2 i) (q6 i)⟩) (fun i => rotor (q2 i) (q4 i + q6 i)) q51 q71 :); have q74 := (@Transfer.Prog.tr_readProp q1
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) × ChipScalar ρ.1.1.2) (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ ρ.2 = Stock.mul
        (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ρ.1.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q15 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q15 q48 q50) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q60 q15 q72)) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i) (q4 i)⟩, rotor (q2 i) (q6 i)⟩, rotor (q2 i) (q4 i + q6 i)⟩) q73 :); have q76 := (fun (q75 : ShelfModel.Sample) => @q0 (q2 q75) (q4 q75) (q6 q75) :); (Transfer.doneBase q1 _
        (Transfer.finish _ _ q74 q76) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q82 :)
      exact Transfer.doneClose _ _ q84); clear p a wave_add m n; intro p m n); exact ⟨rotor.scalar .., rotor.scalar .., rotor.add ..⟩

theorem wave_period [Track p G] (n : ℤˢ) : a.wave ((meter p G).N * n) = .id V := by
  have e : (meter p G).N = (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * (delta% ρ.2).half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                exact Transfer.doneClose _ _ q8))) := Track.turn.symm
  rw [e]
  apply a.chip_identity
  (suffices q0 : ∀ {p : Stage} (n : ℤ), rotor p (Nat.cast (2 * p.half) * n) = Stock.identity (Stage.stock p) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q12 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p
      have q20 := fun (q13 : ShelfModel.Stage) => have q18 := (fun (q14 : ShelfModel.Sample → Stage) (q15 : Rep q13 p q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q14
        (@Transfer.Prog.models_empty q13) q15 :); have q17 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q16 (@Transfer.tr_std q13 Type ℕ) :); (Transfer.doneBase q13 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type Stage) q18 :)
      have q21 := Transfer.doneClose _ _ q20
      let q22 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) q12 (fixed ℕ) q21
      let q23 : (Hy ℤ) := hnatCast q22
      let q24 := q23 * n
      let q28 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q12
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q12 q24
      have q35 := fun (q7 : ShelfModel.Stage) => have q33 := (fun (q8 : ShelfModel.Sample → Stage) (q9 : Rep q7 p q8) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q8
        (@Transfer.Prog.models_empty q7) q9 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q25 :); have q31 := (fun (q10 : ShelfModel.Sample → ℤ) (q11 : Rep q7 q24 q10) =>
        have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q24 _ q10 q25 q11 :); have q30 := (@Transfer.Prog.fits q7 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q29 q28 (fun i =>
        ⟨⟨PUnit.unit, q8 i⟩, q10 i⟩) q26 q27 :); (Transfer.doneBase q7 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type ℤ) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 Type Stage) q33 :)
      have q43 := Transfer.doneClose _ _ q35
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q22 _ (fun i => 2 * (q2 i).half) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q6) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt q22) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q23 _ (fun i => Nat.cast (2 * (q2 i).half)) (@Transfer.Prog.models_empty q1) q37 :); have q49 := (fun
        (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 n q4) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ n _ q4 q38 q5 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul q23 n) _ q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q24 _ (fun i => Nat.cast (2 * (q2 i).half) * q4 i) q6 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q41 :);
        have q44 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q28 q12 (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q29 q28 q43)
        (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => rotor (q2 i) (Nat.cast (2 * (q2 i).half) * q4 i)) q6 q42 :); have q45 := (@Transfer.Prog.tr_readProp q1 ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ρ.2 = Stock.identity
        (Stage.stock ρ.1.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q28 q12 (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q29 q28 q43))
        (fun i => ⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i) (Nat.cast (2 * (q2 i).half) * q4 i)⟩) q44 :); have q47 := (fun (q46 : ShelfModel.Sample) => @q0 (q2 q46) (q4 q46) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q45 q47) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q51 :)
      exact Transfer.doneClose _ _ q53); rename_i qc0; clear p a wave_period qc0 n e; intro p n)
  exact rotor.period ..

theorem wave_half [Track p G] : a.wave (((meter p G).N / 2 : ℕˢ) : ℤˢ) = -Hom.id V := by
  have e : (meter p G).N = (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * (delta% ρ.2).half) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (fixed ℕ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q6 :)
                                exact Transfer.doneClose _ _ q8))) := Track.turn.symm
  rw [e, ←a.wave_zero]
  apply eq_neg_of_add_eq_zero_left
  rw [←a.chip_zero (u:=Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType
    ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Stage) (fixed Stage) _ p _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2)
                              (fun ρ => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) (Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q7 :)
                            exact Transfer.doneClose _ _ q9))) (by (suffices q0 : ∀ {x9 : Stage}, @Eq (ChipScalar x9) 0 0 from (by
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
                                                                       exact Transfer.doneClose _ _ q24); rename_i qc0; clear p a wave_half qc0 e; intro p); rfl)]
  symm
  apply a.chip_add
  (suffices q0 : ∀ {p : Stage}, Scalar (Stage.stock p) (rotor p (Nat.cast (2 * p.half / Nat.cast 2))) ∧ Scalar (Stage.stock p) (rotor p 0) ∧ Scalar (Stage.stock p) 0 ∧ 0 = rotor p (Nat.cast (2 * p.half / Nat.cast 2)) + rotor p 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Stage
      let q11 := Transfer.Prog.push PUnit.{1} (fun ρ => Stage) q4 Transfer.Prog.empty p
      have q19 := fun (q12 : ShelfModel.Stage) => have q17 := (fun (q13 : ShelfModel.Sample → Stage) (q14 : Rep q12 p q13) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q13 (@Transfer.Prog.models_empty q12) q14 :);
        have q16 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) _ (fixed ℕ) _ q15 (@Transfer.tr_std q12 Type ℕ) :); (Transfer.doneBase q12 _ q16 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 Type Stage) q17 :)
      have q20 := Transfer.doneClose _ _ q19
      let q21 := Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ℕ) (fun ρ => 2 * ρ.2.half) q11 (fixed ℕ) q20
      have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q23 := q21 / 2
      let q24 : (Hy ℤ) := hnatCast q23
      let q28 := Transfer.Prog.readType ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q11
      let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q11 q24
      have q35 := fun (q6 : ShelfModel.Stage) => have q33 := (fun (q7 : ShelfModel.Sample → Stage) (q8 : Rep q6 p q7) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q7 (@Transfer.Prog.models_empty q6) q8 :);
        have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q25 :); have q31 := (fun (q9 : ShelfModel.Sample → ℤ) (q10 : Rep q6 q24 q9) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ q24 _ q9 q25 q10 :); have q30 := (@Transfer.Prog.fits q6 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q29 q28 (fun i => ⟨⟨PUnit.unit, q7 i⟩, q9 i⟩) q26 q27 :);
        (Transfer.doneBase q6 _ q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type ℤ) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 Type Stage) q33 :)
      have q41 := Transfer.doneClose _ _ q35
      let q42 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q29 q28 q41
      let q52 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ℤ) (fixed ℤ) q11 0
      have q58 := fun (q44 : ShelfModel.Stage) => have q56 := (fun (q45 : ShelfModel.Sample → Stage) (q46 : Rep q44 p q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q45 (@Transfer.Prog.models_empty q44) q46 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q49 :); have q54 := (fun (q47 : ShelfModel.Sample → ℤ) (q48 : @Rep q44 (fixed ℤ) (fun i => ℤ) 0 q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ 0 _ q47 q49 q48 :); have q53 := (@Transfer.Prog.fits q44 ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q52 q28 (fun i => ⟨⟨PUnit.unit, q45 i⟩, q47 i⟩) q50 q51 :);
        (Transfer.doneBase q44 _ q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type ℤ) q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 Type Stage) q56 :)
      let q61 := Transfer.Prog.push ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) q28 q11 q42
      have q62 := Transfer.doneClose _ _ q58
      let q63 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Stage) × ℤ) (fun ρ => ChipScalar ρ.1.2) (fun ρ => rotor ρ.1.2 ρ.2) q52 q28 q62
      have q73 := fun (q65 : ShelfModel.Stage) => have q71 := (fun (q66 : ShelfModel.Sample → Stage) (q67 : Rep q65 p q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q66 (@Transfer.Prog.models_empty q65) q67 :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ChipScalar ρ.2) _ _ q68 :); have q70 := (@Transfer.Prog.fits q65 ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q11 q28 (fun i => ⟨PUnit.unit, q66 i⟩) q68 q69 :);
        (Transfer.doneBase q65 _ q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Stage) q71 :)
      have q75 := Transfer.doneClose _ _ q73
      have q82 := fun (q1 : ShelfModel.Stage) => have q80 := (fun (q2 : ShelfModel.Sample → Stage) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Stage) q4 _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instDivHy._proof_1 ℕ Nat.instDiv q21 2) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q21 _ _ (@Transfer.Prog.models_empty q1)
        (@Transfer.Prog.rep_read q1 _ _ _ q11 _ q20 _ q5)) (@Transfer.tr_std q1 ℕ _)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q23 _ (fun i => 2 * (q2 i).half / Nat.cast 2)
        (@Transfer.Prog.models_empty q1) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q23) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q24 _ (fun i => Nat.cast
        (2 * (q2 i).half / Nat.cast 2)) q5 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q39 :); have q43 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Stage) (fun ρ =>
        ChipScalar ρ.2) q28 q11 q42 (fun i => ⟨PUnit.unit, q2 i⟩) (fun i => rotor (q2 i) (Nat.cast (2 * (q2 i).half / Nat.cast 2))) q5 q40 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q5
        (@Transfer.tr_std q1 ℤ 0) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q58) _ q59 :); have q64 := (@Transfer.Prog.models_push q1 ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ =>
        ChipScalar ρ.1.2) q28 q61 q63 (fun i => ⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i) (Nat.cast (2 * (q2 i).half / Nat.cast 2))⟩) (fun i => rotor (q2 i) 0) q43 q60 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q73) _ q5 :); have q76 := (@Transfer.Prog.models_push q1 ((ρ : (ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) × ChipScalar ρ.1.2) (fun ρ => ChipScalar ρ.1.1.2) q28 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Stage) × ChipScalar ρ.2) (fun ρ => ChipScalar ρ.1.2) q28 q61 q63) (Transfer.Prog.read ((_ : PUnit.{1}) × Stage) (fun ρ => ChipScalar ρ.2) (fun ρ => 0) q11 q28 q75) (fun i => ⟨⟨⟨PUnit.unit, q2 i⟩, rotor (q2 i)
        (Nat.cast (2 * (q2 i).half / Nat.cast 2))⟩, rotor (q2 i) 0⟩) (fun i => 0) q64 q74 :); have q77 := (Transfer.Prog.tr_readProp _ (fun ρ => Scalar (Stage.stock ρ.1.1.1.2) ρ.1.1.2 ∧ Scalar (Stage.stock ρ.1.1.1.2) ρ.1.2 ∧ Scalar
        (Stage.stock ρ.1.1.1.2) ρ.2 ∧ ρ.2 = ρ.1.1.2 + ρ.1.2) _ _ q76 :); have q79 := (Transfer.finish _ _ q77 (fun (q78 : ShelfModel.Sample) => @q0 (q2 q78)) :); (Transfer.doneBase q1 _ q79 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stage) q80 :)
      exact Transfer.doneClose _ _ q82); rename_i qc0; clear p a wave_half qc0 e; intro p)
  refine ⟨rotor.scalar ..,rotor.scalar ..,Scalar.zero,?_⟩
  change 0 = rotor p ((2*p.half / 2 : ℕ) : ℤ) + rotor p 0
  rw [show 2 * p.half / 2 = p.half by omega, rotor.half,rotor.zero,neg_add_cancel]

end Console
end OAI.NumberTheory.EllipticRank.Geo
