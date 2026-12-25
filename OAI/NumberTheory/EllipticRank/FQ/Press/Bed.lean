-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Slab
public import OAI.NumberTheory.EllipticRank.FQ.Press.Marginal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input}

def beds (z : Input) : Obj.{1} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))

/-- Timed source (`Slab` after transfer). -/
abbrev Bed (z : Input) : Type 1 := beds z

namespace Bed

def stage (x : Bed z) : Stage z := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => (delta% ρ.2).c)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) (contexts z) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                          (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                          (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q7 q6 :);
                                          have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                          (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                          (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) (contexts z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                          (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                          (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
                                        exact Transfer.doneClose _ _ q15))
def start (x : Bed z) (i : x.stage.idx) : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × (delta% ρ.2).c.I) (fun ρ => ℝ) (fun ρ => (delta% (delta% ρ.1).2).s (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => (delta% ρ.2).c.I) (Stage.idx (stage x)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
  (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) i) (fixed ℝ) (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Frame) (q10 : Rep q8 z.f q9) => have q18 := (fun (q11 : Reidx q8)
                                                       (q12 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q9 (q11.run i)).C))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                       (fixed Frame) _ z.f _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                       (Catalog.tokens ρ.2.C))) (beds z) _ x _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q14 :);
                                                       have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
                                                       ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                       (fixed Frame) Transfer.Prog.empty z.f) x) (contexts z) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _
                                                       (beds z) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ z.f _ q9 (@Transfer.Prog.models_empty q8) q10)) q18 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Frame) q20 :)
                                                     have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q35 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                                       (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                       (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ x _ q5 q7 q6) :); have q24 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                       (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (q5 i).c) q7 q23 :);
                                                       have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q24 :); have q33 := (fun (q26 : Reidx q4.stage) (q27 : (i : ShelfModel.Sample) → (q5 (q26.run i)).c.I)
                                                       (q28 : Rep q26.stage i q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage)
                                                       (Rep.reidx (Rep.reidx q3 q4) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q26.run i)) q29
                                                       (@Rep.reidx _ _ _ x q5 q6 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) (Stage.idx (stage x)) _ i _ q27 q30 q28 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ)
                                                       (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q31 (@Transfer.tr_std q26.stage Type ℝ) :); (Transfer.doneBase q26.stage _ q32 :) :); (Transfer.discharge _ _ (Stage.idx
                                                       (stage x)) _ _ q25 q33 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                       (@Transfer.Prog.models_empty q1) q3)) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q37 :)
                                                     exact Transfer.doneClose _ _ q39))
def Clamp (x : Bed z) (H : ℝˢ) := Transfer.Prog.readProp ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × ℝ) (fun ρ => Slab.Clamp (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) H)

structure Ready (x : Bed z) : Prop where
  sound : x.stage.Sound
  moderate : ∀ i, z.G.Mod (x.start i)

variable {x y : Bed z}

theorem Ready.bounds (h : x.Ready) : ∃ H, z.G.Mod H ∧ x.Clamp H := by
  have := h.sound.small
  obtain ⟨H,m,_,b⟩ := Legal.exists_mod_bound (by exact fun I => plot_fun fun J r x_1 a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.c.I) (fun ρ => ℝ) (fun ρ =>
                                                   ρ.1.2.s ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.c.I) (legal_auto (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) x) J) ‹Plot x_1›)) h.moderate
  exact ⟨H,m,by (suffices q0 : ∀ (capture : Frame), ∀ {x10 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ (x11 : ℝ), (∀ (x12 : x10.c.I), @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _
                   (x10.s x12)) x11) → Slab.Clamp x10 x11 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    have q24 := fun (q10 : ShelfModel.Stage) => have q22 := (fun (q11 : ShelfModel.Sample → Frame) (q12 : Rep q10 z.f q11) => have q20 := (fun (q13 : Reidx q10) (q14 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                      (Catalog.tokens (q11 (q13.run i)).C))) (q15 : Rep q13.stage x q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q11 (q13.run i)) (@Transfer.Prog.models_empty q13.stage)
                      (Rep.reidx q12 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q14 q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
                      (Catalog.tokens ρ.2.C))) _ _ q16 :); have q19 := (@Transfer.Prog.fits q13.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                      (fun ρ => ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x)
                      (contexts z) (fun i => ⟨⟨PUnit.unit, q11 (q13.run i)⟩, q14 i⟩) q17 q18 :); (Transfer.doneBase q13.stage _ q19 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q10 _ _ _ _
                      (@Transfer.Prog.models_push q10 (PUnit.{1}) _ _ _ z.f _ q11 (@Transfer.Prog.models_empty q10) q12)) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 2) Frame) q22 :)
                    let q29 := Stage.idx (stage x)
                    have q92 := fun (q1 : ShelfModel.Stage) => have q90 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q88 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
                      (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q5 q9 q6) :); have q26 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
                      Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
                      (q5 i).c) q9 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q26 :); have q86 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage H q7) => have q74 := (fun (q28 : Obj.El q29)
                      (q30 : Reidx q4.stage) (q31 : (i : ShelfModel.Sample) → (q5 (q30.run i)).c.I) (q32 : Rep q30.stage q28 q31) => have q33 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup (start x q28) :); have q41 := (fun
                      (q34 : ShelfModel.Stage) => have q39 := (fun (q35 : ShelfModel.Sample → ℝ) (q36 : Rep q34 (start x q28) q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (start x q28) _ q35
                      (@Transfer.Prog.models_empty q34) q36 :); have q38 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ (fixed ℝ) _ q37 (@Transfer.tr_std q34 Type ℝ) :); (Transfer.doneBase q34 _ q38 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 Type ℝ) q39 :) :); have q64 := (fun (q42 : ShelfModel.Stage) => have q62 := (fun (q43 : ShelfModel.Sample → Frame) (q44 : Rep q42 z.f q43) => have q60 := (fun
                      (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q43 (q45.run i)).C))) (q47 : Rep q45.stage x q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                      (fun i => q43 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q44 q45) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q24) _
                      (@Transfer.Prog.models_push _ _ _ _ _ x _ q46 q48 q47) :); have q50 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q43 (q45.run i)⟩) (fun i => (q46 i).c) q48 q49 :); have q51 := (Transfer.Prog.rep_readType _
                      (fun ρ => ρ.2.I) _ _ q50 :); have q59 := (fun (q52 : Reidx q45.stage) (q53 : (i : ShelfModel.Sample) → (q46 (q52.run i)).c.I) (q54 : Rep q52.stage q28 q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                      (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q52.run i))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx (Rep.reidx q44 q45) q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                      (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q46 (q52.run i)) q55 (@Rep.reidx _ _ _ x q46 q47 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q29 _ q28 _ q53 q56 q54 :);
                      have q58 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q57 (@Transfer.tr_std q52.stage Type ℝ) :); (Transfer.doneBase q52.stage _ q58 :) :); (Transfer.discharge _ _ q29 _ _ q51 q59 :) :);
                      (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ z.f _ q43 (@Transfer.Prog.models_empty q42) q44)) q60 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Frame) q62 :) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q30.run i)))
                      (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q4) q30) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q30.run i)) q65
                      (@Rep.reidx _ _ _ x q5 q6 q30) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q29 _ q28 _ q31 q66 q32 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q67 :);
                      have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (start x q28) _ (fun i => (q5 (q30.run i)).s (q31 i)) (@Transfer.Prog.models_empty q30.stage) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
                      (Transfer.doneClose _ _ q41) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (|start x q28|) _ (fun i => |(q5 (q30.run i)).s (q31 i)|) (@Transfer.Prog.models_empty q30.stage)
                      (Transfer.rep_rewrite _ _ _ q33 _ _ q70) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ H _ (fun i => q7 (q30.run i)) q71 (Rep.reidx q8 q30) :); (Transfer.Prog.tr_readProp _ (fun ρ =>
                      ρ.1.2 ≤ ρ.2) _ _ q72 :) :); have q75 := (@Transfer.tr_all q4.stage q29 (fun i => (q5 i).c.I) (fun x_1 => |start x x_1| ≤ H) (fun i x => |(q5 i).s x| ≤ q7 i) q27 q74 :); have q85 := (fun (q76 : Reidx q4.stage)
                      (q77 : ∀ (i : ShelfModel.Sample) (x : (q5 (q76.run i)).c.I), |(q5 (q76.run i)).s x| ≤ q7 (q76.run i)) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                      (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q3 q4) q76) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5
                      (q76.run i)) q78 (@Rep.reidx _ _ _ x q5 q6 q76) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ H _ (fun i => q7 (q76.run i)) q79 (Rep.reidx q8 q76) :); have q81 := (Transfer.Prog.tr_readProp _
                      (fun ρ => Slab.Clamp ρ.1.2 ρ.2) _ _ q80 :); have q83 := (fun (q82 : ShelfModel.Sample) => q0 _ _ (q77 q82) :); (Transfer.doneBase q76.stage _ (Transfer.finish (Clamp x H) _ q81 q83) :) :);
                      (Transfer.dischargeProof _ _ _ b _ q75 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q86 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q90 :)
                    exact Transfer.doneClose _ _ q92); rename_i qc0; clear x bounds h this H m qc0 b; intro capture x H b); exact b⟩

def prod (x y : Bed z) : Bed z := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Slab (Catalog.Sym
  (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Slab.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Slab
  (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) y) (beds z) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                         (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C)))
                                         (q9 : Rep q7.stage y q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                         (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ x q5 q6 q7) :);
                                         have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ y _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
                                         (Catalog.tokens ρ.2.C))) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym
                                         (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.prod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                         (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) y) (beds z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :);
                                         (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                         (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                         (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                       exact Transfer.doneClose _ _ q21))

theorem stage_prod (x y : Bed z) :
    (x.prod y).stage = x.stage.prod y.stage := by (suffices q0 : ∀ (capture : Frame) (x y : Slab (Catalog.Sym (Catalog.tokens capture.C))), (Slab.prod x y).c = Ctx.prod x.c y.c from (by
                                                      set_option backward.isDefEq.respectTransparency false in
                                                      let q7 := beds z
                                                      have q25 := fun (q11 : ShelfModel.Stage) => have q23 := (fun (q12 : ShelfModel.Sample → Frame) (q13 : Rep q11 z.f q12) => have q21 := (fun (q14 : Reidx q11)
                                                        (q15 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q12 (q14.run i)).C))) (q16 : Rep q14.stage (prod x y) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) (fixed Frame) _ z.f _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                                        (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (prod x y) _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q17 :);
                                                        have q20 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
                                                        ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                        (fixed Frame) Transfer.Prog.empty z.f) (prod x y)) (contexts z) (fun i => ⟨⟨PUnit.unit, q12 (q14.run i)⟩, q15 i⟩) q18 q19 :); (Transfer.doneBase q14.stage _ q20 :) :);
                                                        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11 (PUnit.{1}) _ _ _ z.f _ q12 (@Transfer.Prog.models_empty q11) q13)) q21 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Frame) q23 :)
                                                      have q47 := fun (q27 : ShelfModel.Stage) => have q45 := (fun (q28 : ShelfModel.Sample → Frame) (q29 : Rep q27 z.f q28) => have q43 := (fun (q30 : Reidx q27)
                                                        (q31 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q28 (q30.run i)).C))) (q32 : Rep q30.stage x q31) => have q41 := (fun (q33 : Reidx q30.stage)
                                                        (q34 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q28 (q30.run (q33.run i))).C))) (q35 : Rep q33.stage y q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                        Frame) (fixed Frame) _ z.f _ (fun i => q28 (q30.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q29 q30) q33) :);
                                                        have q37 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q31 (q33.run i)) q36 (@Rep.reidx _ q7 _ x q31 q32 q33) :);
                                                        have q38 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ y _ q34 q37 q35 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Slab
                                                        (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q36 :); have q40 := (@Transfer.Prog.fits q33.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab
                                                        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.prod ρ.1.2 ρ.2) (Transfer.Prog.push
                                                        ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                                        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) y) q7 (fun i => ⟨⟨⟨PUnit.unit, q28
                                                        (q30.run (q33.run i))⟩, q31 (q33.run i)⟩, q34 i⟩) q38 q39 :); (Transfer.doneBase q33.stage _ q40 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q27 _ _ z.f q28 q29 q30))) q41 :) :); (Transfer.discharge _ _ q7 _ _
                                                        (@Transfer.Prog.rep_readType q27 _ _ _ _ (@Transfer.Prog.models_push q27 (PUnit.{1}) _ _ _ z.f _ q28 (@Transfer.Prog.models_empty q27) q29)) q43 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27 (Type 2) Frame) q45 :)
                                                      have q65 := fun (q51 : ShelfModel.Stage) => have q63 := (fun (q52 : ShelfModel.Sample → Frame) (q53 : Rep q51 z.f q52) => have q61 := (fun (q54 : Reidx q51)
                                                        (q55 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q52 (q54.run i)).C))) (q56 : Rep q54.stage x q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                        (fixed Frame) _ z.f _ (fun i => q52 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q53 q54) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                        (Catalog.tokens ρ.2.C))) q7 _ x _ q55 q57 q56 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q57 :);
                                                        have q60 := (@Transfer.Prog.fits q54.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
                                                        ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                        (fixed Frame) Transfer.Prog.empty z.f) x) (contexts z) (fun i => ⟨⟨PUnit.unit, q52 (q54.run i)⟩, q55 i⟩) q58 q59 :); (Transfer.doneBase q54.stage _ q60 :) :);
                                                        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q51 _ _ _ _ (@Transfer.Prog.models_push q51 (PUnit.{1}) _ _ _ z.f _ q52 (@Transfer.Prog.models_empty q51) q53)) q61 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Frame) q63 :)
                                                      have q82 := fun (q68 : ShelfModel.Stage) => have q80 := (fun (q69 : ShelfModel.Sample → Frame) (q70 : Rep q68 z.f q69) => have q78 := (fun (q71 : Reidx q68)
                                                        (q72 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q69 (q71.run i)).C))) (q73 : Rep q71.stage y q72) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                        (fixed Frame) _ z.f _ (fun i => q69 (q71.run i)) (@Transfer.Prog.models_empty q71.stage) (Rep.reidx q70 q71) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                        (Catalog.tokens ρ.2.C))) q7 _ y _ q72 q74 q73 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q74 :);
                                                        have q77 := (@Transfer.Prog.fits q71.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
                                                        ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                        (fixed Frame) Transfer.Prog.empty z.f) y) (contexts z) (fun i => ⟨⟨PUnit.unit, q69 (q71.run i)⟩, q72 i⟩) q75 q76 :); (Transfer.doneBase q71.stage _ q77 :) :);
                                                        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q68 _ _ _ _ (@Transfer.Prog.models_push q68 (PUnit.{1}) _ _ _ z.f _ q69 (@Transfer.Prog.models_empty q68) q70)) q78 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 2) Frame) q80 :)
                                                      have q97 := fun (q1 : ShelfModel.Stage) => have q95 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q93 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                                        (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q91 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens
                                                        (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage y q9) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i)))
                                                        (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _
                                                        (@Transfer.Prog.models_push _ _ _ q7 _ y _ q9 (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q26 (@Rep.reidx _ q7 _ x q5 q6 q8)) q10) :); have q49 := (@Transfer.Prog.models_push q8.stage
                                                        ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (prod x y)
                                                        (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => Slab.prod (q5 (q8.run i)) (q9 i)) q26 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (Transfer.doneClose _ _ q25) _ q49 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q65) _ (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q26
                                                        (@Rep.reidx _ q7 _ x q5 q6 q8)) :); have q67 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                                        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => (q5 (q8.run i)).c) q26 q66 :);
                                                        have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q82) _ (@Transfer.Prog.models_push _ _ _ q7 _ y _ q9 q26 q10) :); have q84 := (@Transfer.Prog.models_push q8.stage
                                                        ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push
                                                        ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
                                                        (stage x)) (stage y) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run i))⟩, (q5 (q8.run i)).c⟩) (fun i => (q9 i).c) q67 q83 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
                                                        (@Stage.prod._proof_1 z (stage x) (stage y)) _ q84 :); have q86 := (Transfer.tr_eq _ _ (stage (prod x y)) (Stage.prod (stage x) (stage y)) _ _ q50 q85 :); have q89 := (fun
                                                        (q87 : ShelfModel.Sample) => q0 (q2 (q4.run (q8.run q87))) (q5 (q8.run q87)) (q9 q87) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q86 q89) :) :);
                                                        (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                        (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q91 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                        (@Transfer.Prog.models_empty q1) q3)) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q95 :)
                                                      exact Transfer.doneClose _ _ q97); clear x y; intro capture x y); rfl

theorem Ready.prod (hx : x.Ready) (hy : y.Ready) : (x.prod y).Ready := by
  refine ⟨by rw [stage_prod]; exact hx.sound.prod hy.sound, fun i => ?_⟩
  have : (∃ j, (x.prod y).start i = x.start j) ∨ ∃ j, (x.prod y).start i = y.start j := by
    (suffices q0 : ∀ (capture : Frame) {x y : Slab (Catalog.Sym (Catalog.tokens capture.C))} (i : (Slab.prod x y).c.I), (∃ j, (Slab.prod x y).s i = x.s j) ∨ ∃ j, (Slab.prod x y).s i = y.s j from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Frame
        let q8 := beds z
        let q19 := Bed.prod x y
        let q20 := contexts z
        have q29 := fun (q13 : ShelfModel.Stage) => have q27 := (fun (q14 : ShelfModel.Sample → Frame) (q15 : Rep q13 z.f q14) => have q25 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q14
          (q16.run i)).C))) (q18 : Rep q16.stage q19 q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q14 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q15 q16) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ q19 _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q21 :);
          have q24 := (@Transfer.Prog.fits q16.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q19) q20 (fun i => ⟨⟨PUnit.unit, q14 (q16.run i)⟩, q17 i⟩) q22 q23 :);
          (Transfer.doneBase q16.stage _ q24 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ q4 _ z.f _ q14 (@Transfer.Prog.models_empty q13) q15)) q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Frame) q27 :)
        have q50 := fun (q30 : ShelfModel.Stage) => have q48 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q46 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q31
          (q33.run i)).C))) (q35 : Rep q33.stage x q34) => have q44 := (fun (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q31 (q33.run (q36.run i))).C))) (q38 : Rep q36.stage y q37) =>
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q31 (q33.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q32 q33) q36) :); have q40 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ x _ (fun i => q34 (q36.run i)) q39 (@Rep.reidx _ q8 _ x q34 q35 q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q8 _ y _ q37 q40 q38 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q39 :); have q43 := (@Transfer.Prog.fits q36.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.prod ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) x) y) q8 (fun i => ⟨⟨⟨PUnit.unit, q31 (q33.run (q36.run i))⟩, q34 (q36.run i)⟩, q37 i⟩) q41 q42 :);
          (Transfer.doneBase q36.stage _ q43 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q30 q4 _ z.f q31 q32 q33))) q44 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ q4 _ z.f _ q31
          (@Transfer.Prog.models_empty q30) q32)) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q48 :)
        let q59 := Stage.idx (stage q19)
        have q75 := fun (q61 : ShelfModel.Stage) => have q73 := (fun (q62 : ShelfModel.Sample → Frame) (q63 : Rep q61 z.f q62) => have q71 := (fun (q64 : Reidx q61) (q65 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q62
          (q64.run i)).C))) (q66 : Rep q64.stage x q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q62 (q64.run i)) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx q63 q64) :);
          have q68 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ x _ q65 q67 q66 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q67 :);
          have q70 := (@Transfer.Prog.fits q64.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) x) q20 (fun i => ⟨⟨PUnit.unit, q62 (q64.run i)⟩, q65 i⟩) q68 q69 :);
          (Transfer.doneBase q64.stage _ q70 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q61 _ _ _ _ (@Transfer.Prog.models_push q61 (PUnit.{1}) _ q4 _ z.f _ q62 (@Transfer.Prog.models_empty q61) q63)) q71 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61 (Type 2) Frame) q73 :)
        have q105 := fun (q83 : ShelfModel.Stage) => have q103 := (fun (q84 : ShelfModel.Sample → Frame) (q85 : Rep q83 z.f q84) => have q101 := (fun (q86 : Reidx q83) (q87 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q84
          (q86.run i)).C))) (q88 : Rep q86.stage q19 q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q84 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q85 q86) :);
          have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ (@Transfer.Prog.models_push _ _ _ q8 _ q19 _ q87 q89 q88) :); have q91 := (@Transfer.Prog.models_push q86.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (stage q19) (fun i => ⟨PUnit.unit, q84 (q86.run i)⟩) (fun i => (q87 i).c) q89 q90 :);
          have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q91 :); have q100 := (fun (q93 : Reidx q86.stage) (q94 : (i : ShelfModel.Sample) → (q87 (q93.run i)).c.I) (q95 : Rep q93.stage i q94) =>
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q84 (q86.run (q93.run i))) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx (Rep.reidx q85 q86) q93) :); have q97 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ q19 _ (fun i => q87 (q93.run i)) q96 (@Rep.reidx _ q8 _ q19 q87 q88 q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q59 _ i _ q94 q97 q95 :);
          have q99 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q98 (@Transfer.tr_std q93.stage Type ℝ) :); (Transfer.doneBase q93.stage _ q99 :) :); (Transfer.discharge _ _ q59 _ _ q92 q100 :) :);
          (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q83 _ _ _ _ (@Transfer.Prog.models_push q83 (PUnit.{1}) _ q4 _ z.f _ q84 (@Transfer.Prog.models_empty q83) q85)) q101 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q83 (Type 2) Frame) q103 :)
        have q157 := fun (q143 : ShelfModel.Stage) => have q155 := (fun (q144 : ShelfModel.Sample → Frame) (q145 : Rep q143 z.f q144) => have q153 := (fun (q146 : Reidx q143) (q147 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
          (Catalog.tokens (q144 (q146.run i)).C))) (q148 : Rep q146.stage y q147) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q144 (q146.run i)) (@Transfer.Prog.models_empty q146.stage)
          (Rep.reidx q145 q146) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ y _ q147 q149 q148 :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) _ _ q149 :); have q152 := (@Transfer.Prog.fits q146.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) y) q20 (fun i => ⟨⟨PUnit.unit, q144
          (q146.run i)⟩, q147 i⟩) q150 q151 :); (Transfer.doneBase q146.stage _ q152 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q143 _ _ _ _ (@Transfer.Prog.models_push q143 (PUnit.{1}) _ q4 _ z.f _ q144
          (@Transfer.Prog.models_empty q143) q145)) q153 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143 (Type 2) Frame) q155 :)
        let q162 := Stage.idx (stage y)
        have q215 := fun (q1 : ShelfModel.Stage) => have q213 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q211 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
          (q5.run i)).C))) (q7 : Rep q5.stage x q6) => have q209 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q9.run i))).C))) (q11 : Rep q9.stage y q10) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q50) _ (@Transfer.Prog.models_push _ _ _ q8 _ y _ q10 (@Transfer.Prog.models_push _ _ _ q8 _ x _ _ q12 (@Rep.reidx _ q8 _ x q6 q7 q9)) q11) :); have q52 := (@Transfer.Prog.models_push q9.stage
          ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q19 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run i))⟩) (fun i => Slab.prod
          (q6 (q9.run i)) (q10 i)) q12 q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q29) _ q52 :); have q54 := (@Transfer.Prog.models_push q9.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (stage q19) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run i))⟩) (fun i => (Slab.prod (q6 (q9.run i)) (q10 i)).c) q12 q53 :);
          have q55 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q54 :); have q208 := (fun (q56 : Reidx q9.stage) (q57 : (i : ShelfModel.Sample) → (Slab.prod (q6 (q9.run (q56.run i))) (q10 (q56.run i))).c.I)
          (q58 : Rep q56.stage i q57) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q56.run i)))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q9) q56) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ (@Transfer.Prog.models_push _ _ _ q8 _ x _ _ q60 (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x q6 q7 q9) q56)) :);
          have q77 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (stage x) (fun i =>
          ⟨PUnit.unit, q2 (q5.run (q9.run (q56.run i)))⟩) (fun i => (q6 (q9.run (q56.run i))).c) q60 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q77 :); have q141 := (fun (q79 : Obj.El (Stage.idx (stage x)))
          (q80 : Reidx q56.stage) (q81 : (i : ShelfModel.Sample) → (q6 (q9.run (q56.run (q80.run i)))).c.I) (q82 : Rep q80.stage q79 q81) => have q106 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q56) q80 :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q56.run (q80.run i))))) (@Transfer.Prog.models_empty q80.stage) q106 :); have q108 := (Rep.reidx (@Rep.reidx _ q8 _ x _
          (@Rep.reidx _ q8 _ x q6 q7 q9) q56) q80 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ x _ (fun i => q6 (q9.run (q56.run (q80.run i)))) q107 q108 :);
          have q110 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q10 (q56.run (q80.run i))) q109 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q10 q11 q56) q80) :);
          have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q110 :); have q112 := (@Transfer.Prog.models_push q80.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q19 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q56.run (q80.run i))))⟩) (fun i => Slab.prod (q6 (q9.run (q56.run (q80.run i)))) (q10 (q56.run
          (q80.run i)))) q107 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q59 _ i _ (fun i => q57 (q80.run i)) q112 (@Rep.reidx _ q59 _ i q57 q58 q80) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q105) _ q113 :); have q138 := (fun (q115 : ShelfModel.Stage) => have q136 := (fun (q116 : ShelfModel.Sample → Frame) (q117 : Rep q115 z.f q116) => have q134 := (fun (q118 : Reidx q115)
          (q119 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q116 (q118.run i)).C))) (q120 : Rep q118.stage x q119) => have q121 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q116 (q118.run i))
          (@Transfer.Prog.models_empty q118.stage) (Rep.reidx q117 q118) :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q75) _ (@Transfer.Prog.models_push _ _ _ q8 _ x _ q119 q121 q120) :);
          have q123 := (@Transfer.Prog.models_push q118.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (stage x) (fun i =>
          ⟨PUnit.unit, q116 (q118.run i)⟩) (fun i => (q119 i).c) q121 q122 :); have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q123 :); have q132 := (fun (q125 : Reidx q118.stage) (q126 : (i : ShelfModel.Sample) → (q119
          (q125.run i)).c.I) (q127 : Rep q125.stage q79 q126) => have q128 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q116 (q118.run (q125.run i))) (@Transfer.Prog.models_empty q125.stage) (Rep.reidx
          (Rep.reidx q117 q118) q125) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ x _ (fun i => q119 (q125.run i)) q128 (@Rep.reidx _ q8 _ x q119 q120 q125) :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) (Stage.idx (stage x)) _ q79 _ q126 q129 q127 :); have q131 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q130
          (@Transfer.tr_std q125.stage Type ℝ) :); (Transfer.doneBase q125.stage _ q131 :) :); (Transfer.discharge _ _ (Stage.idx (stage x)) _ _ q124 q132 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q115 _ _ _ _
          (@Transfer.Prog.models_push q115 (PUnit.{1}) _ q4 _ z.f _ q116 (@Transfer.Prog.models_empty q115) q117)) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q115 (Type 2) Frame) q136 :) :);
          have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q138) _ (@Transfer.Prog.models_push _ _ _ _ _ q79 _ q81 q109 q82) :); (Transfer.tr_eq _ _ (start q19 i) (start x q79) _ _ q114 q139 :) :);
          have q142 := (@Transfer.tr_ex q56.stage (Stage.idx (stage x)) (fun i => (q6 (q9.run (q56.run i))).c.I) (fun j => start q19 i = start x j) (fun i j => (Slab.prod (q6 (q9.run (q56.run i))) (q10 (q56.run i))).s (q57 i) = (q6 (q9.run
          (q56.run i))).s j) q78 q141 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q157) _ (@Transfer.Prog.models_push _ _ _ q8 _ y _ _ q60 (@Rep.reidx _ q8 _ y q10 q11 q56)) :);
          have q159 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (stage y) (fun i =>
          ⟨PUnit.unit, q2 (q5.run (q9.run (q56.run i)))⟩) (fun i => (q10 (q56.run i)).c) q60 q158 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q159 :); have q202 := (fun (q161 : Obj.El q162) (q163 : Reidx q56.stage)
          (q164 : (i : ShelfModel.Sample) → (q10 (q56.run (q163.run i))).c.I) (q165 : Rep q163.stage q161 q164) => have q166 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q56) q163 :); have q167 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q56.run (q163.run i))))) (@Transfer.Prog.models_empty q163.stage) q166 :); have q168 := (Rep.reidx (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x q6 q7 q9) q56) q163 :);
          have q169 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ x _ (fun i => q6 (q9.run (q56.run (q163.run i)))) q167 q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q10 (q56.run (q163.run i))) q169 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q10 q11 q56) q163) :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q50) _ q170 :); have q172 := (@Transfer.Prog.models_push q163.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) q4 Transfer.Prog.empty z.f) q19 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q56.run (q163.run i))))⟩) (fun i => Slab.prod (q6 (q9.run (q56.run (q163.run i)))) (q10 (q56.run (q163.run i)))) q167 q171 :);
          have q173 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q59 _ i _ (fun i => q57 (q163.run i)) q172 (@Rep.reidx _ q59 _ i q57 q58 q163) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q105) _ q173 :); have q197 := (fun (q175 : ShelfModel.Stage) => have q195 := (fun (q176 : ShelfModel.Sample → Frame) (q177 : Rep q175 z.f q176) => have q193 := (fun (q178 : Reidx q175)
          (q179 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q176 (q178.run i)).C))) (q180 : Rep q178.stage y q179) => have q181 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q176 (q178.run i))
          (@Transfer.Prog.models_empty q178.stage) (Rep.reidx q177 q178) :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q157) _ (@Transfer.Prog.models_push _ _ _ q8 _ y _ q179 q181 q180) :);
          have q183 := (@Transfer.Prog.models_push q178.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (stage y) (fun i =>
          ⟨PUnit.unit, q176 (q178.run i)⟩) (fun i => (q179 i).c) q181 q182 :); have q184 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q183 :); have q192 := (fun (q185 : Reidx q178.stage) (q186 : (i : ShelfModel.Sample) → (q179
          (q185.run i)).c.I) (q187 : Rep q185.stage q161 q186) => have q188 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q176 (q178.run (q185.run i))) (@Transfer.Prog.models_empty q185.stage) (Rep.reidx
          (Rep.reidx q177 q178) q185) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ y _ (fun i => q179 (q185.run i)) q188 (@Rep.reidx _ q8 _ y q179 q180 q185) :);
          have q190 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q162 _ q161 _ q186 q189 q187 :); have q191 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q190 (@Transfer.tr_std q185.stage Type ℝ) :);
          (Transfer.doneBase q185.stage _ q191 :) :); (Transfer.discharge _ _ q162 _ _ q184 q192 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q175 _ _ _ _ (@Transfer.Prog.models_push q175 (PUnit.{1}) _ q4 _ z.f _ q176
          (@Transfer.Prog.models_empty q175) q177)) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q175 (Type 2) Frame) q195 :) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q8 _ y _ (fun i => q10 (q56.run (q163.run i))) q167 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q10 q11 q56) q163) :); have q199 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.2.c.I) q162 _ q161 _ q164 q198 q165 :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q197) _ q199 :); (Transfer.tr_eq _ _ (start q19 i) (start y q161) _ _ q174 q200 :) :);
          have q203 := (@Transfer.tr_ex q56.stage q162 (fun i => (q10 (q56.run i)).c.I) (fun j => start q19 i = start y j) (fun i j => (Slab.prod (q6 (q9.run (q56.run i))) (q10 (q56.run i))).s (q57 i) = (q10 (q56.run i)).s j) q160 q202 :);
          have q206 := (fun (q204 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run (q56.run q204)))) (q6 (q9.run (q56.run q204))) (q10 (q56.run q204)) (q57 q204) :); have q207 := (Transfer.finish _ _
          (Transfer.tr_or _ _ _ _ q142 q203) q206 :); (Transfer.doneBase q56.stage _ q207 :) :); (Transfer.discharge _ _ q59 _ _ q55 q208 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q209 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q213 :)
        exact Transfer.doneClose _ _ q215); clear x y prod hx hy i; intro capture x y i); cases i; exact .inl ⟨_,rfl⟩; exact .inr ⟨_,rfl⟩
  rcases this with ⟨j,e⟩|⟨j,e⟩
  · rw [e]; exact hx.moderate _
  · rw [e]; exact hy.moderate _

def late (x : Bed z) (d : ℝˢ) : Bed z := Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × ℝ) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)))
  (fun ρ => Slab.late (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) x) d) (beds z) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q16 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                                (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q9 q6 :);
                                                have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q9 :); have q14 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) =>
                                                have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q7 q10 q8 :); have q13 := (@Transfer.Prog.fits q4.stage ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                (Catalog.tokens ρ.2.C))) × ℝ) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.late ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                (Catalog.tokens ρ.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z)
                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) d) (beds z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩, q7 i⟩) q11 q12 :);
                                                (Transfer.doneBase q4.stage _ q13 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q14 :) :); (Transfer.discharge _ _ (beds z) _ _
                                                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q16 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q18 :)
                                              exact Transfer.doneClose _ _ q20))

theorem stage_late (x : Bed z) (d) : (x.late d).stage = x.stage := by (suffices q0 : ∀ (capture : Frame) (x : Slab (Catalog.Sym (Catalog.tokens capture.C))) (d : ℝ), (Slab.late x d).c = x.c from (by
                                                                          set_option backward.isDefEq.respectTransparency false in
                                                                          have q23 := fun (q9 : ShelfModel.Stage) => have q21 := (fun (q10 : ShelfModel.Sample → Frame) (q11 : Rep q9 z.f q10) => have q19 := (fun (q12 : Reidx q9)
                                                                            (q13 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q10 (q12.run i)).C))) (q14 : Rep q12.stage (late x d) q13) =>
                                                                            have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q10 (q12.run i)) (@Transfer.Prog.models_empty q12.stage)
                                                                            (Rep.reidx q11 q12) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ (late x d) _ q13 q15 q14 :);
                                                                            have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q15 :); have q18 := (@Transfer.Prog.fits q12.stage
                                                                            ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c)
                                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                            (fixed Frame) Transfer.Prog.empty z.f) (late x d)) (contexts z) (fun i => ⟨⟨PUnit.unit, q10 (q12.run i)⟩, q13 i⟩) q16 q17 :);
                                                                            (Transfer.doneBase q12.stage _ q18 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q9 _ _ _ _ (@Transfer.Prog.models_push q9
                                                                            (PUnit.{1}) _ _ _ z.f _ q10 (@Transfer.Prog.models_empty q9) q11)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Frame) q21 :)
                                                                          have q44 := fun (q25 : ShelfModel.Stage) => have q42 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q25 z.f q26) => have q40 := (fun (q28 : Reidx q25)
                                                                            (q29 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q26 (q28.run i)).C))) (q30 : Rep q28.stage x q29) => have q33 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :);
                                                                            have q34 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q29 q33 q30 :);
                                                                            have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q33 :); have q38 := (fun (q31 : ShelfModel.Sample → ℝ)
                                                                            (q32 : Rep q28.stage d q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q31 q34 q32 :); have q37 := (@Transfer.Prog.fits q28.stage
                                                                            ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × ℝ) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
                                                                            Slab.late ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                                            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                            (fixed Frame) Transfer.Prog.empty z.f) x) d) (beds z) (fun i => ⟨⟨⟨PUnit.unit, q26 (q28.run i)⟩, q29 i⟩, q31 i⟩) q35 q36 :);
                                                                            (Transfer.doneBase q28.stage _ q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℝ) q38 :) :); (Transfer.discharge _ _ (beds z) _ _
                                                                            (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ z.f _ q26 (@Transfer.Prog.models_empty q25) q27)) q40 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q42 :)
                                                                          have q62 := fun (q48 : ShelfModel.Stage) => have q60 := (fun (q49 : ShelfModel.Sample → Frame) (q50 : Rep q48 z.f q49) => have q58 := (fun (q51 : Reidx q48)
                                                                            (q52 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q49 (q51.run i)).C))) (q53 : Rep q51.stage x q52) => have q54 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q49 (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q50 q51) :);
                                                                            have q55 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q52 q54 q53 :);
                                                                            have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q54 :); have q57 := (@Transfer.Prog.fits q51.stage
                                                                            ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c)
                                                                            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                            (fixed Frame) Transfer.Prog.empty z.f) x) (contexts z) (fun i => ⟨⟨PUnit.unit, q49 (q51.run i)⟩, q52 i⟩) q55 q56 :); (Transfer.doneBase q51.stage _ q57 :) :);
                                                                            (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q48 _ _ _ _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ z.f _ q49
                                                                            (@Transfer.Prog.models_empty q48) q50)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 2) Frame) q60 :)
                                                                          have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q70 := (fun (q4 : Reidx q1)
                                                                            (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q24 := (Transfer.Prog.models_push _
                                                                            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                                                            have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q62) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q5 q24 q6) :); have q68 := (fun
                                                                            (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage d q7) => have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _
                                                                            (@Transfer.Prog.models_push _ _ _ _ _ d _ q7 (@Transfer.Prog.models_push _ _ _ _ _ x _ q5 q24 q6) q8) :); have q46 := (@Transfer.Prog.models_push q4.stage
                                                                            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                            (fixed Frame) Transfer.Prog.empty z.f) (late x d) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Slab.late (q5 i) (q7 i)) q24 q45 :);
                                                                            have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q23) _ q46 :); have q64 := (Transfer.tr_eq _ _ (stage (late x d)) (stage x) _ _ q47 q63 :);
                                                                            have q66 := (fun (q65 : ShelfModel.Sample) => q0 (q2 (q4.run q65)) (q5 q65) (q7 q65) :); (Transfer.doneBase q4.stage _ (Transfer.finish _ _ q64 q66) :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q68 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q70 :) :);
                                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q72 :)
                                                                          exact Transfer.doneClose _ _ q74); clear x d; intro capture x d); rfl

theorem Ready.late (h : x.Ready) {d} (hd : z.G.Mod d) : (x.late d).Ready := by
  refine ⟨by rw [stage_late]; exact h.sound, fun i => ?_⟩
  obtain ⟨j,e⟩ : ∃ j, (x.late d).start i = x.start j + d := by (suffices q0 : ∀ (capture : Frame) {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {d : ℝ} (i : (Slab.late x d).c.I), ∃ j, (Slab.late x d).s i = x.s j + d from (by
                                                                   set_option backward.isDefEq.respectTransparency false in
                                                                   let q7 := beds z
                                                                   let q17 := Bed.late x d
                                                                   let q18 := contexts z
                                                                   have q27 := fun (q11 : ShelfModel.Stage) => have q25 := (fun (q12 : ShelfModel.Sample → Frame) (q13 : Rep q11 z.f q12) => have q23 := (fun (q14 : Reidx q11)
                                                                     (q15 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q12 (q14.run i)).C))) (q16 : Rep q14.stage q17 q15) => have q19 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q12 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q13 q14) :); have q20 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ q17 _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) _ _ q19 :); have q22 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx
                                                                     (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q17) q18 (fun i => ⟨⟨PUnit.unit, q12 (q14.run i)⟩, q15 i⟩) q20 q21 :);
                                                                     (Transfer.doneBase q14.stage _ q22 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q11 _ _ _ _ (@Transfer.Prog.models_push q11
                                                                     (PUnit.{1}) _ _ _ z.f _ q12 (@Transfer.Prog.models_empty q11) q13)) q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 2) Frame) q25 :)
                                                                   have q47 := fun (q28 : ShelfModel.Stage) => have q45 := (fun (q29 : ShelfModel.Sample → Frame) (q30 : Rep q28 z.f q29) => have q43 := (fun (q31 : Reidx q28)
                                                                     (q32 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q29 (q31.run i)).C))) (q33 : Rep q31.stage x q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Frame) (fixed Frame) _ z.f _ (fun i => q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ q32 q36 q33 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) _ _ q36 :); have q41 := (fun (q34 : ShelfModel.Sample → ℝ) (q35 : Rep q31.stage d q34) => have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                     (fixed ℝ) _ d _ q34 q37 q35 :); have q40 := (@Transfer.Prog.fits q31.stage ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) × ℝ) (fun ρ =>
                                                                     Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Slab.late ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) d) q7 (fun i => ⟨⟨⟨PUnit.unit, q29 (q31.run i)⟩, q32 i⟩, q34 i⟩) q38 q39 :);
                                                                     (Transfer.doneBase q31.stage _ q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type ℝ) q41 :) :); (Transfer.discharge _ _ q7 _ _
                                                                     (@Transfer.Prog.rep_readType q28 _ _ _ _ (@Transfer.Prog.models_push q28 (PUnit.{1}) _ _ _ z.f _ q29 (@Transfer.Prog.models_empty q28) q30)) q43 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 2) Frame) q45 :)
                                                                   let q56 := Stage.idx (stage q17)
                                                                   have q72 := fun (q58 : ShelfModel.Stage) => have q70 := (fun (q59 : ShelfModel.Sample → Frame) (q60 : Rep q58 z.f q59) => have q68 := (fun (q61 : Reidx q58)
                                                                     (q62 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q59 (q61.run i)).C))) (q63 : Rep q61.stage x q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Frame) (fixed Frame) _ z.f _ (fun i => q59 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q60 q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ q62 q64 q63 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) _ _ q64 :); have q67 := (@Transfer.Prog.fits q61.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx
                                                                     (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) x) q18 (fun i => ⟨⟨PUnit.unit, q59 (q61.run i)⟩, q62 i⟩) q65 q66 :);
                                                                     (Transfer.doneBase q61.stage _ q67 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q58 _ _ _ _ (@Transfer.Prog.models_push q58
                                                                     (PUnit.{1}) _ _ _ z.f _ q59 (@Transfer.Prog.models_empty q58) q60)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q58 (Type 2) Frame) q70 :)
                                                                   let q77 := Stage.idx (stage x)
                                                                   have q103 := fun (q81 : ShelfModel.Stage) => have q101 := (fun (q82 : ShelfModel.Sample → Frame) (q83 : Rep q81 z.f q82) => have q99 := (fun (q84 : Reidx q81)
                                                                     (q85 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q82 (q84.run i)).C))) (q86 : Rep q84.stage q17 q85) => have q87 := (Transfer.Prog.models_push _
                                                                     (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q82 (q84.run i)) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx q83 q84) :);
                                                                     have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ (@Transfer.Prog.models_push _ _ _ q7 _ q17 _ q85 q87 q86) :);
                                                                     have q89 := (@Transfer.Prog.models_push q84.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q18 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                     Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage q17) (fun i => ⟨PUnit.unit, q82 (q84.run i)⟩) (fun i => (q85 i).c) q87 q88 :);
                                                                     have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q89 :); have q98 := (fun (q91 : Reidx q84.stage) (q92 : (i : ShelfModel.Sample) → (q85 (q91.run i)).c.I)
                                                                     (q93 : Rep q91.stage i q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q82 (q84.run (q91.run i)))
                                                                     (@Transfer.Prog.models_empty q91.stage) (Rep.reidx (Rep.reidx q83 q84) q91) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) q7 _ q17 _ (fun i => q85 (q91.run i)) q94 (@Rep.reidx _ q7 _ q17 q85 q86 q91) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     ρ.2.c.I) q56 _ i _ q92 q95 q93 :); have q97 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q96 (@Transfer.tr_std q91.stage Type ℝ) :);
                                                                     (Transfer.doneBase q91.stage _ q97 :) :); (Transfer.discharge _ _ q56 _ _ q90 q98 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q81 _ _ _ _
                                                                     (@Transfer.Prog.models_push q81 (PUnit.{1}) _ _ _ z.f _ q82 (@Transfer.Prog.models_empty q81) q83)) q99 :) :);
                                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type 2) Frame) q101 :)
                                                                   have q152 := fun (q1 : ShelfModel.Stage) => have q150 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q148 := (fun (q4 : Reidx q1)
                                                                     (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                     Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q146 := (fun (q8 : ShelfModel.Sample → ℝ)
                                                                     (q9 : Rep q4.stage d q8) => have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q8
                                                                     (@Transfer.Prog.models_push _ _ _ q7 _ x _ q5 q10 q6) q9) :); have q49 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q17 (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i =>
                                                                     Slab.late (q5 i) (q8 i)) q10 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q27) _ q49 :); have q51 := (@Transfer.Prog.models_push q4.stage
                                                                     ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
                                                                     (stage q17) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => (Slab.late (q5 i) (q8 i)).c) q10 q50 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                     ρ.2.I) _ _ q51 :); have q145 := (fun (q53 : Reidx q4.stage) (q54 : (i : ShelfModel.Sample) → (Slab.late (q5 (q53.run i)) (q8 (q53.run i))).c.I)
                                                                     (q55 : Rep q53.stage i q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q53.run i)))
                                                                     (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q3 q4) q53) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _
                                                                     (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q57 (@Rep.reidx _ q7 _ x q5 q6 q53)) :); have q74 := (@Transfer.Prog.models_push q53.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                                                     Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q2
                                                                     (q4.run (q53.run i))⟩) (fun i => (q5 (q53.run i)).c) q57 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q74 :); have q139 := (fun
                                                                     (q76 : Obj.El q77) (q78 : Reidx q53.stage) (q79 : (i : ShelfModel.Sample) → (q5 (q53.run (q78.run i))).c.I) (q80 : Rep q78.stage q76 q79) =>
                                                                     have q104 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q53.run (q78.run i)))) (@Transfer.Prog.models_empty q78.stage)
                                                                     (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q53) q78) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q5
                                                                     (q53.run (q78.run i))) q104 (@Rep.reidx _ q7 _ x _ (@Rep.reidx _ q7 _ x q5 q6 q53) q78) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _
                                                                     (fun i => q8 (q53.run (q78.run i))) q105 (Rep.reidx (Rep.reidx q9 q53) q78) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q106 :);
                                                                     have q108 := (@Transfer.Prog.models_push q78.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q17 (fun i => ⟨PUnit.unit, q2 (q4.run (q53.run (q78.run i)))⟩) (fun i => Slab.late
                                                                     (q5 (q53.run (q78.run i))) (q8 (q53.run (q78.run i)))) q104 q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q56 _ i _ (fun i => q54 (q78.run i)) q108
                                                                     (@Rep.reidx _ q56 _ i q54 q55 q78) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q103) _ q109 :);
                                                                     have q111 := (@instAddHy._proof_1 ℝ Real.instAdd (start x q76) d :); have q134 := (fun (q112 : ShelfModel.Stage) => have q132 := (fun (q113 : ShelfModel.Sample → Frame)
                                                                     (q114 : Rep q112 z.f q113) => have q130 := (fun (q115 : Reidx q112) (q116 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q113 (q115.run i)).C)))
                                                                     (q117 : Rep q115.stage x q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q113 (q115.run i))
                                                                     (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q114 q115) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q72) _
                                                                     (@Transfer.Prog.models_push _ _ _ q7 _ x _ q116 q118 q117) :); have q120 := (@Transfer.Prog.models_push q115.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
                                                                     (Catalog.tokens ρ.2.C))) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage x) (fun i => ⟨PUnit.unit, q113 (q115.run i)⟩)
                                                                     (fun i => (q116 i).c) q118 q119 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q120 :); have q129 := (fun (q122 : Reidx q115.stage)
                                                                     (q123 : (i : ShelfModel.Sample) → (q116 (q122.run i)).c.I) (q124 : Rep q122.stage q76 q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                     (fixed Frame) _ z.f _ (fun i => q113 (q115.run (q122.run i))) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q114 q115) q122) :);
                                                                     have q126 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q116 (q122.run i)) q125
                                                                     (@Rep.reidx _ q7 _ x q116 q117 q122) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q77 _ q76 _ q123 q126 q124 :); have q128 := (Transfer.Prog.fits _
                                                                     (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q127 (@Transfer.tr_std q122.stage Type ℝ) :); (Transfer.doneBase q122.stage _ q128 :) :);
                                                                     (Transfer.discharge _ _ q77 _ _ q121 q129 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q112 _ _ _ _ (@Transfer.Prog.models_push q112
                                                                     (PUnit.{1}) _ _ _ z.f _ q113 (@Transfer.Prog.models_empty q112) q114)) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 2) Frame) q132 :) :);
                                                                     have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q134) _ (@Transfer.Prog.models_push _ _ _ q77 _ q76 _ q79 q105 q80) :);
                                                                     have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (start x q76) _ (fun i => (q5 (q53.run (q78.run i))).s (q79 i))
                                                                     (@Transfer.Prog.models_empty q78.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q8 (q53.run (q78.run i))) q136 (Rep.reidx
                                                                     (Rep.reidx q9 q53) q78) :); (Transfer.tr_eq _ _ (start q17 i) _ _ _ q110 (Transfer.Prog.rep_read _ _ _ _ _ q111 _ q137) :) :); have q140 := (@Transfer.tr_ex q53.stage q77
                                                                     (fun i => (q5 (q53.run i)).c.I) (fun j => start q17 i = start x j + d) (fun i j => (Slab.late (q5 (q53.run i)) (q8 (q53.run i))).s (q54 i) = (q5 (q53.run i)).s j + q8
                                                                     (q53.run i)) q75 q139 :); have q143 := (fun (q141 : ShelfModel.Sample) => @q0 (q2 (q4.run (q53.run q141))) (q5 (q53.run q141)) (q8 (q53.run q141)) (q54 q141) :);
                                                                     (Transfer.doneBase q53.stage _ (Transfer.finish _ _ q140 q143) :) :); (Transfer.discharge _ _ q56 _ _ q52 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                     (@Transfer.tr_std q4.stage Type ℝ) q146 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                     (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q150 :)
                                                                   exact Transfer.doneClose _ _ q152); clear x late h d hd i; intro capture x d i); exact ⟨_,rfl⟩
  rw [e]; exact (h.moderate _).add hd

variable {I : Obj.{0}} [hi : HFinite I]

def pi (x : I ⟶ᵢ beds z) : Bed z :=
  @Transfer.Prog.read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) × ((delta% (delta% ρ.1).2) → Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)))) (fun ρ => Slab (Catalog.Sym
    (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) × ((delta% (delta% ρ.1).2) → Slab (Catalog.Sym (Catalog.tokens
    (delta% (delta% (delta% ρ.1).1).2).C)))) => @Slab.pi (Catalog.Slot (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C)) (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))
    (delta% (delta% (delta% ρ.1).1).2) (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) × ((delta% (delta% ρ.1).2) → Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) (delta% ρ.2)) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) => (delta% (delta% ρ.1).2) → Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (Arr I (beds z)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => Finite (delta% ρ.2)) (HFinite I) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) I) hi) x) (beds z) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q26 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q24 := (fun (q7 : ShelfModel.Sample → Frame) (q8 : Rep q5.stage z.f q7) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
         (Catalog.tokens ρ.2.C))) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q7 i).C))) q9 q11 :);
         have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q22 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run i)) → Slab (Catalog.Sym (Catalog.tokens (q7 (q14.run i)).C)))
         (q16 : Rep q14.stage x q15) => have q18 := (fun (q17 : ShelfModel.Sample) => q6 (q14.run q17) :); have q19 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I) hi (fun i => ⟨⟨PUnit.unit, q7 (q14.run i)⟩, q2 (q5.run
         (q14.run i))⟩) q18 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q7 q8 q14)) (@Rep.reidx _ _ _ I _
         (Rep.reidx q3 q5) q14)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (Arr I (beds z)) _ x _ q15 q19 q16 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Slab
         (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) × (ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))) => @Slab.pi (Catalog.Slot
         (Catalog.tokens ρ.1.1.1.2.C)) (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) ρ.2) _ (beds z) _ q20 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q7 q8 q14))) :); (Transfer.doneBase q14.stage _ q21 :) :); (Transfer.discharge _ _ (Arr I (beds z)) _ _ q13 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q5.stage (Type 2) Frame) q24 :) :); (Transfer.dischargeProof _ _ _ hi _ q4 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
       exact Transfer.doneClose _ _ q29))
def stages (x : I ⟶ᵢ beds z) : I ⟶ᵢ contexts z :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × ((delta% (delta% ρ.1).2) → Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C)))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Ctx (Catalog.Sym (Catalog.tokens
    (delta% (delta% ρ.1).2).C))) (fun ρ i => ((delta% ρ.2) i).c) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => (delta% (delta% ρ.1).2) → Slab (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (Arr I (beds z))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame) (fixed Frame) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (delta% z.2)) x) (Arr I (contexts z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q22 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
         (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q4 i).C))) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q20 := (fun (q11 : Reidx q1)
         (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Slab (Catalog.Sym (Catalog.tokens (q4 (q11.run i)).C))) (q13 : Rep q11.stage x q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
         (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (Arr I (beds z)) _ x _ q12 q15 q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _
         (contexts z) _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 (q11.run i)).C))) q14 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q11.stage)
         (Rep.reidx q5 q11))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × (ρ.1.2 → Slab (Catalog.Sym
         (Catalog.tokens ρ.2.C)))) (fun ρ => ρ.1.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ i => (ρ.2 i).c) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Slab (Catalog.Sym
         (Catalog.tokens ρ.2.C))) (Arr I (beds z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame) (fixed Frame) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) z.f) x) (Arr I
         (contexts z)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q4 (q11.run i)⟩, q12 i⟩) q16 q18 :); (Transfer.doneBase q11.stage _ q19 :) :); (Transfer.discharge _ _ (Arr I (beds z)) _ _ q10 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 2) Frame) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
       exact Transfer.doneClose _ _ q26))

theorem stage_pi (x : I ⟶ᵢ beds z) :
    (pi x).stage = Stage.pi (stages x) := by (suffices q0 : ∀ (capture : Frame), ∀ {x6 : Type}, ∀ [x7 : Finite x6], ∀ (x8 : x6 → Slab (Catalog.Sym (Catalog.tokens capture.C))), @Eq (Ctx (Catalog.Sym (Catalog.tokens capture.C))) (@Slab.c
                                                (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) x6
                                                (@Fintype.ofFinite x6 (pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x6⟩, x7⟩, x8⟩)) x8)) (@Ctx.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) x6
                                                (@Fintype.ofFinite x6 (Stage.pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x6⟩, x7⟩, fun i => (x8 i).c⟩)) (fun i => (x8 i).c)) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 let q15 := Arr I (beds z)
                                                 have q30 := fun (q16 : ShelfModel.Stage) => have q28 := (fun (q17 : ShelfModel.Sample → Frame) (q18 : Rep q16 z.f q17) => have q26 := (fun (q19 : Reidx q16)
                                                   (q20 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q17 (q19.run i)).C))) (q21 : Rep q19.stage (pi x) q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                   (fixed Frame) _ z.f _ (fun i => q17 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                   (Catalog.tokens ρ.2.C))) (beds z) _ (pi x) _ q20 q22 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q22 :);
                                                   have q25 := (@Transfer.Prog.fits q19.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c)
                                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                   (fixed Frame) Transfer.Prog.empty z.f) (pi x)) (contexts z) (fun i => ⟨⟨PUnit.unit, q17 (q19.run i)⟩, q20 i⟩) q23 q24 :); (Transfer.doneBase q19.stage _ q25 :) :); (Transfer.discharge _ _
                                                   (beds z) _ _ (@Transfer.Prog.rep_readType q16 _ _ _ _ (@Transfer.Prog.models_push q16 (PUnit.{1}) _ _ _ z.f _ q17 (@Transfer.Prog.models_empty q16) q18)) q26 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 (Type 2) Frame) q28 :)
                                                 let q50 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I
                                                 have q60 := fun (q32 : ShelfModel.Stage) => have q58 := (fun (q33 : ShelfModel.Sample → Type) (q34 : Rep q32 I q33) => have q35 := (Transfer.tr_fact (IsHFinite I) _
                                                   (@Transfer.Prog.tr_readProp q32 _ _ _ _ (@Transfer.Prog.models_push q32 (PUnit.{1}) _ _ _ I _ q33 (@Transfer.Prog.models_empty q32) q34)) :); have q57 := (fun (q36 : Reidx q32)
                                                   (q37 : ∀ (i : ShelfModel.Sample), Finite (q33 (q36.run i))) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q33 (q36.run i))
                                                   (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q34 q36) :); have q55 := (fun (q38 : ShelfModel.Sample → Frame) (q39 : Rep q36.stage z.f q38) => have q41 := (Transfer.Prog.models_push _
                                                   (fun ρ => Frame) (fixed Frame) _ z.f _ q38 (@Transfer.Prog.models_empty q36.stage) q39 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym
                                                   (Catalog.tokens ρ.2.C))) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym (Catalog.tokens
                                                   (q38 i).C))) q40 q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q54 := (fun (q45 : Reidx q36.stage) (q46 : (i : ShelfModel.Sample) → q33 (q36.run
                                                   (q45.run i)) → Slab (Catalog.Sym (Catalog.tokens (q38 (q45.run i)).C))) (q47 : Rep q45.stage x q46) => have q49 := (fun (q48 : ShelfModel.Sample) => q37 (q45.run q48) :);
                                                   have q51 := (@Transfer.Prog.models_assumeProof q45.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q50 hi (fun i => ⟨⟨PUnit.unit, q38 (q45.run i)⟩, q33 (q36.run
                                                   (q45.run i))⟩) q49 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q38 q39 q45))
                                                   (@Rep.reidx _ _ _ I _ (Rep.reidx q34 q36) q45)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q15 _ x _ q46 q51 q47 :);
                                                   have q53 := (Transfer.Prog.fits _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) × (ρ.1.2 → Slab
                                                   (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))) => @Slab.pi (Catalog.Slot (Catalog.tokens ρ.1.1.1.2.C)) (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2
                                                   (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) ρ.2) _ (beds z) _ q52 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                   (@Rep.reidx _ _ _ z.f q38 q39 q45))) :); (Transfer.doneBase q45.stage _ q53 :) :); (Transfer.discharge _ _ q15 _ _ q44 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                   (@Transfer.tr_std q36.stage (Type 2) Frame) q55 :) :); (Transfer.dischargeProof _ _ _ hi _ q35 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) Type) q58 :)
                                                 have q92 := fun (q68 : ShelfModel.Stage) => have q90 := (fun (q69 : ShelfModel.Sample → Type) (q70 : Rep q68 I q69) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ I _ q69 (@Transfer.Prog.models_empty q68) q70 :); have q88 := (fun (q71 : ShelfModel.Sample → Frame) (q72 : Rep q68 z.f q71) =>
                                                   have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q71 (@Transfer.Prog.models_empty q68) q72 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Slab
                                                   (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _ (fun i => Slab (Catalog.Sym
                                                   (Catalog.tokens (q71 i).C))) q73 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q76 :); have q87 := (fun (q78 : Reidx q68) (q79 : (i : ShelfModel.Sample) → q69
                                                   (q78.run i) → Slab (Catalog.Sym (Catalog.tokens (q71 (q78.run i)).C))) (q80 : Rep q78.stage x q79) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                   (GermKit.U.standard Type) _ I _ (fun i => q69 (q78.run i)) (@Transfer.Prog.models_empty q78.stage) (Rep.reidx q70 q78) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                   (fixed Frame) _ z.f _ (fun i => q71 (q78.run i)) q81 (Rep.reidx q72 q78) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym
                                                   (Catalog.tokens ρ.2.C))) q15 _ x _ q79 q82 q80 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (contexts z) _ (fun i => Ctx (Catalog.Sym
                                                   (Catalog.tokens (q71 (q78.run i)).C))) q81 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q78.stage)
                                                   (Rep.reidx q72 q78))) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q78.stage
                                                   ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × (ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))) (fun ρ => ρ.1.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ i => (ρ.2 i).c)
                                                   (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame)
                                                   (fixed Frame) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) z.f) x) (Arr I (contexts z)) (fun i => ⟨⟨⟨PUnit.unit, q69 (q78.run i)⟩, q71
                                                   (q78.run i)⟩, q79 i⟩) q83 q85 :); (Transfer.doneBase q78.stage _ q86 :) :); (Transfer.discharge _ _ q15 _ _ q77 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68
                                                   (Type 2) Frame) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) Type) q90 :)
                                                 have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q106 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) =>
                                                   have q6 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) :);
                                                   have q105 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4 (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                   (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (beds z) _
                                                   (fun i => Slab (Catalog.Sym (Catalog.tokens (q2 (q7.run i)).C))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                   (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q7))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q104 := (fun
                                                   (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → q4 (q7.run (q12.run i)) → Slab (Catalog.Sym (Catalog.tokens (q2 (q7.run (q12.run i))).C))) (q14 : Rep q12.stage x q13) =>
                                                   have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q7.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                                   (Rep.reidx q3 q7) q12) :); have q62 := (fun (q61 : ShelfModel.Sample) => q8 (q12.run q61) :); have q63 := (@Transfer.Prog.models_assumeProof q12.stage ((_ : (_ : PUnit.{1}) × Frame) × Type)
                                                   (fun ρ => Finite ρ.2) _ q50 hi (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run i))⟩, q4 (q7.run (q12.run i))⟩) q62 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q31 (@Rep.reidx _ _ _ I _
                                                   (Rep.reidx q5 q7) q12)) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q15 _ x _ q13 q63 q14 :);
                                                   have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q60) _ q64 :); have q66 := (@Transfer.Prog.models_push q12.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
                                                   (Catalog.tokens ρ.2.C))) (beds z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (pi x) (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run i))⟩) (fun
                                                   (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run (q12.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q12.run i))).C)) (q4 (q7.run (q12.run i)))
                                                   (Fintype.ofFinite (q4 (q7.run (q12.run i)))) (q13 i)) q31 q65 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q30) _ q66 :);
                                                   have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q7.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                                   (Rep.reidx q5 q7) q12) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q7.run (q12.run i))) q93 (Rep.reidx (Rep.reidx q3 q7) q12) :);
                                                   have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q15 _ x _ q13 q94 q14 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (Transfer.doneClose _ _ q92) _ q95 :); have q97 := (@Transfer.Prog.models_push q12.stage ({ ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) (fun ρ => ρ.1.2 → Ctx (Catalog.Sym
                                                   (Catalog.tokens ρ.1.1.2.C))) (Arr I (contexts z)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) (HFinite I) q50 hi) (stages x) (fun i =>
                                                   ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run i))⟩, q4 (q7.run (q12.run i))⟩, q8 (q12.run i)⟩) (fun i i_1 => (q13 i i_1).c) q63 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
                                                   (@Stage.pi._proof_2 z _ hi (stages x)) _ q97 :); have q99 := (Transfer.tr_eq _ _ (stage (pi x)) (Stage.pi (stages x)) _ _ q67 q98 :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 (q2
                                                   (q7.run (q12.run q100))) _ (q8 (q12.run q100)) (q13 q100) :); (Transfer.doneBase q12.stage _ (Transfer.finish _ _ q99 q102) :) :); (Transfer.discharge _ _ q15 _ _ q11 q104 :) :);
                                                   (Transfer.dischargeProof _ _ _ hi _ q6 q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q106 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q108 :)
                                                 exact Transfer.doneClose _ _ q110); clear I hi stage_pi x; intro capture I hi x); rfl

omit hi in
theorem stages_apply (x : I ⟶ᵢ beds z) (i : I) :
    stages x i = stage (x i) := by (suffices q0 : ∀ (capture : Frame) {I : Type} (x : I → Slab (Catalog.Sym (Catalog.tokens capture.C))) (i : I), (fun i => (x i).c) i = (x i).c from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       let q7 := beds z
                                       let q18 := contexts z
                                       have q47 := fun (q23 : ShelfModel.Stage) => have q45 := (fun (q24 : ShelfModel.Sample → Type) (q25 : Rep q23 I q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ I _ q24 (@Transfer.Prog.models_empty q23) q25 :); have q43 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q23 z.f q26) => have q29 := (Transfer.Prog.models_push _
                                         (fun ρ => Frame) (fixed Frame) _ z.f _ q26 (@Transfer.Prog.models_empty q23) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q29 :);
                                         have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q26 i).C))) q28 q30 :);
                                         have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q42 := (fun (q33 : Reidx q23) (q34 : (i : ShelfModel.Sample) → q24 (q33.run i) → Slab (Catalog.Sym (Catalog.tokens
                                         (q26 (q33.run i)).C))) (q35 : Rep q33.stage x q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q24 (q33.run i))
                                         (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q25 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q33.run i)) q36 (Rep.reidx q27 q33) :);
                                         have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (Arr I q7) _ x _ q34 q37 q35 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                         (GermKit.U.standard (Type 1)) _ q18 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q26 (q33.run i)).C))) q36 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q27 q33))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :);
                                         have q41 := (@Transfer.Prog.fits q33.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × (ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))) (fun ρ => ρ.1.1.2 → Ctx (Catalog.Sym
                                         (Catalog.tokens ρ.1.2.C))) (fun ρ i => (ρ.2 i).c) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (Arr I q7)
                                         (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame) (fixed Frame) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) z.f) x) (Arr I q18)
                                         (fun i => ⟨⟨⟨PUnit.unit, q24 (q33.run i)⟩, q26 (q33.run i)⟩, q34 i⟩) q38 q40 :); (Transfer.doneBase q33.stage _ q41 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q32 q42 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Frame) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 1) Type) q45 :)
                                       have q66 := fun (q52 : ShelfModel.Stage) => have q64 := (fun (q53 : ShelfModel.Sample → Frame) (q54 : Rep q52 z.f q53) => have q62 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → Slab
                                         (Catalog.Sym (Catalog.tokens (q53 (q55.run i)).C))) (q57 : Rep q55.stage (ieval x i) q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q53 (q55.run i))
                                         (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q54 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (ieval x i) _ q56 q58 q57 :);
                                         have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q58 :); have q61 := (@Transfer.Prog.fits q55.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym
                                         (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval x i)) q18 (fun i => ⟨⟨PUnit.unit, q53 (q55.run i)⟩, q56 i⟩) q59 q60 :);
                                         (Transfer.doneBase q55.stage _ q61 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q52 _ _ _ _ (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ z.f _ q53
                                         (@Transfer.Prog.models_empty q52) q54)) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 2) Frame) q64 :)
                                       have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                                         (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q8 :); have q81 := (fun (q4 : ShelfModel.Sample → Type)
                                         (q5 : Rep q1 I q4) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q10 := (Transfer.Prog.models_push _
                                         (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q2 i).C))) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :);
                                         have q80 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → q4 (q12.run i) → Slab (Catalog.Sym (Catalog.tokens (q2 (q12.run i)).C))) (q14 : Rep q12.stage x q13) => have q78 := (fun
                                         (q15 : Reidx q12.stage) (q16 : (i : ShelfModel.Sample) → q4 (q12.run (q15.run i))) (q17 : Rep q15.stage i q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                         (GermKit.U.standard Type) _ I _ (fun i => q4 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q5 q12) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                         Frame) (fixed Frame) _ z.f _ (fun i => q2 (q12.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q12) q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx
                                         (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q18 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q2
                                         (q12.run (q15.run i))).C))) q19 q21 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
                                         (@Transfer.Prog.models_push _ _ _ _ _ z.f _ _ q19 (Rep.reidx (Rep.reidx q3 q12) q15)) (@Rep.reidx _ _ _ x q13 q14 q15)) :); have q49 := (@Transfer.Prog.models_push q15.stage
                                         ((_ : (_ : PUnit.{1}) × Type) × Type 1) (fun ρ => ρ.1.2 → ρ.2) (Arr I q18) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type 1) (GermKit.U.standard (Type 1))
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) q18) (stages x) (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q15.run i))⟩, Ctx (Catalog.Sym (Catalog.tokens (q2
                                         (q12.run (q15.run i))).C))⟩) (fun i i_1 => (q13 (q15.run i) i_1).c) q22 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q16 q49 q17 :);
                                         have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q18 (stages x) i) _ q50 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i =>
                                         Slab (Catalog.Sym (Catalog.tokens (q2 (q12.run (q15.run i))).C))) q19 (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q7) _ x _
                                         (fun i => q13 (q15.run i)) q67 (Rep.reidx q14 q15) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q16 q68 q17 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _
                                         (@ieval._proof_1 I q7 x i) _ q69 :); have q71 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval x i) (fun i => ⟨PUnit.unit, q2 (q12.run (q15.run i))⟩) (fun i => q13 (q15.run i) (q16 i)) q20 q70 :);
                                         have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q66) _ q71 :); have q73 := (Transfer.tr_eq _ _ (ieval (stages x) i) (stage (ieval x i)) _ _ q51 q72 :); have q76 := (fun
                                         (q74 : ShelfModel.Sample) => @q0 (q2 (q12.run (q15.run q74))) (q4 (q12.run (q15.run q74))) (q13 (q15.run q74)) (q16 q74) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q73 q76) :) :);
                                         (Transfer.discharge _ _ _ _ _ (Rep.reidx q5 q12) q78 :) :); (Transfer.discharge _ _ (Arr I q7) _ _ q11 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q81 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q83 :)
                                       exact Transfer.doneClose _ _ q85); clear I stages_apply x i; intro capture I x i); rfl

variable [z.G.Small I]

theorem Ready.pi {x : I ⟶ᵢ beds z} (h : ∀ i, Ready (x i)) :
    (pi x).Ready := by
  constructor
  · rw [stage_pi]; exact .pi (fun i => by rw [stages_apply]; exact (h i).sound)
  · intro j
    obtain ⟨i,k,e⟩ : ∃ i k, (Bed.pi x).start j = start (x i) k := by
      (suffices q0 : ∀ {x8 : Type}, ∀ (capture : Frame), ∀ {x10 : x8 → Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ [x11 : Finite x8], ∀ (x12 : @SlotList.I (Catalog.Slot (Catalog.tokens capture.C)) (@Ctx.toSlotList (Catalog.Slot
         (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.c (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym
         (Catalog.tokens capture.C)) x8 (@Fintype.ofFinite x8 (pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x11⟩, x10⟩)) x10)))), @Exists x8 (fun (i : x8) => @Exists ((x10 i).c.I) (fun (k : (x10 i).c.I) => @Eq ℝ (@Slab.s (Catalog.Slot
         (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Slab.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) x8 (@Fintype.ofFinite x8 (pi._proof_1
         ⟨⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x11⟩, x10⟩)) x10) x12) ((x10 i).s k))) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := beds z
          let q15 := Arr I q7
          let q26 := contexts z
          have q35 := fun (q20 : ShelfModel.Stage) => have q33 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q20 z.f q21) => have q31 := (fun (q23 : Reidx q20) (q24 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q21
            (q23.run i)).C))) (q25 : Rep q23.stage (Bed.pi x) q24) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q22 q23) :);
            have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (Bed.pi x) _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) _ _ q27 :); have q30 := (@Transfer.Prog.fits q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c)
            (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.pi x)) q26 (fun i =>
            ⟨⟨PUnit.unit, q21 (q23.run i)⟩, q24 i⟩) q28 q29 :); (Transfer.doneBase q23.stage _ q30 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _ (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ z.f _ q21
            (@Transfer.Prog.models_empty q20) q22)) q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Frame) q33 :)
          let q54 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I
          have q64 := fun (q36 : ShelfModel.Stage) => have q62 := (fun (q37 : ShelfModel.Sample → Type) (q38 : Rep q36 I q37) => have q39 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q36 _ _ _ _
            (@Transfer.Prog.models_push q36 (PUnit.{1}) _ _ _ I _ q37 (@Transfer.Prog.models_empty q36) q38)) :); have q61 := (fun (q40 : Reidx q36) (q41 : ∀ (i : ShelfModel.Sample), Finite (q37 (q40.run i))) =>
            have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q37 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q38 q40) :); have q59 := (fun
            (q42 : ShelfModel.Sample → Frame) (q43 : Rep q40.stage z.f q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q42 (@Transfer.Prog.models_empty q40.stage) q43 :);
            have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Slab
            (Catalog.Sym (Catalog.tokens (q42 i).C))) q44 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q47 :); have q58 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → q37 (q40.run
            (q49.run i)) → Slab (Catalog.Sym (Catalog.tokens (q42 (q49.run i)).C))) (q51 : Rep q49.stage x q50) => have q53 := (fun (q52 : ShelfModel.Sample) => q41 (q49.run q52) :); have q55 := (@Transfer.Prog.models_assumeProof q49.stage
            ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q54 hi (fun i => ⟨⟨PUnit.unit, q42 (q49.run i)⟩, q37 (q40.run (q49.run i))⟩) q53 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q42 q43 q49)) (@Rep.reidx _ _ _ I _ (Rep.reidx q38 q40) q49)) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym
            (Catalog.tokens ρ.1.1.2.C))) q15 _ x _ q50 q55 q51 :); have q57 := (Transfer.Prog.fits _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun
            (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) × (ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))) => @Slab.pi (Catalog.Slot (Catalog.tokens ρ.1.1.1.2.C)) (Catalog.Sym
            (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) ρ.2) _ q7 _ q56 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx _ _ _ z.f q42 q43 q49))) :); (Transfer.doneBase q49.stage _ q57 :) :); (Transfer.discharge _ _ q15 _ _ q48 q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40.stage (Type 2) Frame) q59 :) :);
            (Transfer.dischargeProof _ _ _ hi _ q39 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36 (Type 1) Type) q62 :)
          let q75 := Stage.idx (stage (Bed.pi x))
          have q136 := fun (q114 : ShelfModel.Stage) => have q134 := (fun (q115 : ShelfModel.Sample → Frame) (q116 : Rep q114 z.f q115) => have q132 := (fun (q117 : Reidx q114) (q118 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
            (Catalog.tokens (q115 (q117.run i)).C))) (q119 : Rep q117.stage (Bed.pi x) q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q115 (q117.run i))
            (@Transfer.Prog.models_empty q117.stage) (Rep.reidx q116 q117) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ q118 q120 q119) :);
            have q122 := (@Transfer.Prog.models_push q117.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage
            (Bed.pi x)) (fun i => ⟨PUnit.unit, q115 (q117.run i)⟩) (fun i => (q118 i).c) q120 q121 :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q122 :); have q131 := (fun (q124 : Reidx q117.stage)
            (q125 : (i : ShelfModel.Sample) → (q118 (q124.run i)).c.I) (q126 : Rep q124.stage j q125) => have q127 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q115 (q117.run (q124.run i)))
            (@Transfer.Prog.models_empty q124.stage) (Rep.reidx (Rep.reidx q116 q117) q124) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (Bed.pi x) _ (fun i => q118
            (q124.run i)) q127 (@Rep.reidx _ q7 _ _ q118 q119 q124) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q75 _ j _ q125 q128 q126 :); have q130 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _
            (fixed ℝ) _ q129 (@Transfer.tr_std q124.stage Type ℝ) :); (Transfer.doneBase q124.stage _ q130 :) :); (Transfer.discharge _ _ q75 _ _ q123 q131 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q114 _ _ _ _
            (@Transfer.Prog.models_push q114 (PUnit.{1}) _ _ _ z.f _ q115 (@Transfer.Prog.models_empty q114) q116)) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114 (Type 2) Frame) q134 :)
          have q195 := fun (q1 : ShelfModel.Stage) => have q193 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q191 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
            (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
            (Type 1)) _ q7 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q4 i).C))) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q190 := (fun (q12 : Reidx q1)
            (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Slab (Catalog.Sym (Catalog.tokens (q4 (q12.run i)).C))) (q14 : Rep q12.stage x q13) => have q16 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q12))) :); have q189 := (fun (q17 : Reidx q12.stage) (q18 : ∀ (i : ShelfModel.Sample), Finite (q2 (q12.run
            (q17.run i)))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q12) q17) :);
            have q65 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q54 hi (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q17.run i))⟩, q2 (q12.run (q17.run i))⟩) q18
            (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q19 (@Rep.reidx _ _ _ I _ (@Rep.reidx q1 _ _ I q2 q3 q12) q17)) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q15 _ x _
            (fun i => q13 (q17.run i)) q65 (@Rep.reidx _ q15 _ x q13 q14 q17) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q66 :); have q68 := (@Transfer.Prog.models_push q17.stage
            ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.pi x) (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run i))⟩)
            (fun (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run i))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run i))).C)) (q2 (q12.run (q17.run i))) (Fintype.ofFinite (q2 (q12.run
            (q17.run i)))) (q13 (q17.run i))) q19 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q35) _ q68 :); have q70 := (@Transfer.Prog.models_push q17.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage (Bed.pi x)) (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run i))⟩) (fun (i : ShelfModel.Sample) =>
            @Slab.c (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run i))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run i))).C)) (@Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run i))).C)) (Catalog.Sym (Catalog.tokens
            (q4 (q12.run (q17.run i))).C)) (q2 (q12.run (q17.run i))) (Fintype.ofFinite (q2 (q12.run (q17.run i)))) (q13 (q17.run i)))) q19 q69 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q70 :); have q188 := (fun
            (q72 : Reidx q17.stage) (q73 : ∀ (i : ShelfModel.Sample), @SlotList.I (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C))
            (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (@Slab.c (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C))
            (@Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (q2 (q12.run (q17.run (q72.run i)))) (Fintype.ofFinite (q2 (q12.run (q17.run
            (q72.run i))))) (q13 (q17.run (q72.run i))))))) (q74 : Rep q72.stage j q73) => have q182 : (∀ (q76 : Obj.El I), ∀ (q77 : Reidx q72.stage), ∀ (q78 : (i : ShelfModel.Sample) → q2 (q12.run (q17.run (q72.run
                                                                                             (q77.run i))))), (Rep q77.stage q76 q78) → @Transfer.Tr q77.stage (∃ x_1, start (Bed.pi x) j = start (ieval x q76) x_1) (fun
                                                                                             (i : ShelfModel.Sample) => @Exists ((q13 (q17.run (q72.run (q77.run i))) (q78 i)).c.I) (fun (y : (q13 (q17.run (q72.run (q77.run i)))
                                                                                             (q78 i)).c.I) => @Eq ℝ (@Slab.s (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run i))))).C)) (Catalog.Sym (Catalog.tokens (q4
                                                                                             (q12.run (q17.run (q72.run (q77.run i))))).C)) (@Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run i))))).C))
                                                                                             (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run i))))).C)) (q2 (q12.run (q17.run (q72.run (q77.run i))))) (Fintype.ofFinite
                                                                                             (q2 (q12.run (q17.run (q72.run (q77.run i)))))) (q13 (q17.run (q72.run (q77.run i))))) (q73 (q77.run i))) ((q13 (q17.run (q72.run (q77.run i)))
                                                                                             (q78 i)).s y)))) := (fun (q76 : Obj.El I) (q77 : Reidx q72.stage) (q78 : (i : ShelfModel.Sample) → q2 (q12.run (q17.run (q72.run (q77.run i)))))
            (q79 : Rep q77.stage q76 q78) => let q86 := (ieval x q76 :); have q95 := (fun (q80 : ShelfModel.Stage) => have q93 := (fun (q81 : ShelfModel.Sample → Frame) (q82 : Rep q80 z.f q81) => have q91 := (fun (q83 : Reidx q80)
            (q84 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q81 (q83.run i)).C))) (q85 : Rep q83.stage q86 q84) => have q87 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q81
            (q83.run i)) (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q82 q83) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ q86 _ q84 q87 q85 :);
            have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q87 :); have q90 := (@Transfer.Prog.fits q83.stage ((ρ : (_ : PUnit.{1}) × Frame) × Slab (Catalog.Sym (Catalog.tokens ρ.2.C)))
            (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ρ.2.c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) q86) q26 (fun i => ⟨⟨PUnit.unit, q81 (q83.run i)⟩, q84 i⟩) q88 q89 :); (Transfer.doneBase q83.stage _ q90 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q80 _ _ _ _
            (@Transfer.Prog.models_push q80 (PUnit.{1}) _ _ _ z.f _ q81 (@Transfer.Prog.models_empty q80) q82)) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80 (Type 2) Frame) q93 :) :); have q96 := (Rep.reidx (Rep.reidx
            (Rep.reidx (Rep.reidx q5 q12) q17) q72) q77 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q17.run (q72.run (q77.run i)))))
            (@Transfer.Prog.models_empty q77.stage) q96 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q97 :); have q99 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q12) q17) q72) q77 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q17.run (q72.run (q77.run i)))))
            (@Transfer.Prog.models_empty q77.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run
            (q77.run i))))).C))) q100 q98 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q15 _ x _ (fun i => q13 (q17.run (q72.run (q77.run i)))) q101 (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x _
            (@Rep.reidx _ q15 _ x q13 q14 q17) q72) q77) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q76 _ q78 q102 q79 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 x q76) _ q103 :);
            have q105 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q86
            (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q72.run (q77.run i))))⟩) (fun i => q13 (q17.run (q72.run (q77.run i))) (q78 i)) q97 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q105 :);
            have q107 := (@Transfer.Prog.models_push q77.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
            (stage q86) (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q72.run (q77.run i))))⟩) (fun i => (q13 (q17.run (q72.run (q77.run i))) (q78 i)).c) q97 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q107 :);
            let q110 := (Stage.idx (stage q86) :); have q180 := (fun (q109 : Obj.El q110) (q111 : Reidx q77.stage) (q112 : (i : ShelfModel.Sample) → (q13 (q17.run (q72.run (q77.run (q111.run i)))) (q78 (q111.run i))).c.I)
            (q113 : Rep q111.stage q109 q112) => have q138 := (fun (q137 : ShelfModel.Sample) => q18 (q72.run (q77.run (q111.run q137))) :); have q139 := (@Transfer.Prog.models_assumeProof q111.stage ((_ : (_ : PUnit.{1}) × Frame) × Type)
            (fun ρ => Finite ρ.2) _ q54 hi (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))⟩, q2 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))⟩) q138 (@Transfer.Prog.models_push _ _ _ _ _ I _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q96 q111)) (@Rep.reidx _ _ _ I _ q99 q111)) :); have q140 := (Rep.reidx (@Rep.reidx _ q15 _ x _
            (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x q13 q14 q17) q72) q77) q111 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q15 _ x _ (fun i => q13 (q17.run (q72.run
            (q77.run (q111.run i))))) q139 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4
            (q12.run (q17.run (q72.run (q77.run (q111.run i)))))) (@Transfer.Prog.models_empty q111.stage) (@Rep.reidx _ _ _ z.f _ q96 q111) :); have q144 := (@Transfer.Prog.models_push q111.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.pi x) (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))⟩) (fun
            (i : ShelfModel.Sample) => @Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))).C)) (q2
            (q12.run (q17.run (q72.run (q77.run (q111.run i)))))) (Fintype.ofFinite (q2 (q12.run (q17.run (q72.run (q77.run (q111.run i))))))) (q13 (q17.run (q72.run (q77.run (q111.run i)))))) q143 q142 :);
            have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q75 _ j _ (fun i => q73 (q77.run (q111.run i))) q144 (@Rep.reidx _ q75 _ j _ (@Rep.reidx _ q75 _ j q73 q74 q77) q111) :);
            have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q136) _ q145 :); have q169 := (fun (q147 : ShelfModel.Stage) => have q167 := (fun (q148 : ShelfModel.Sample → Frame) (q149 : Rep q147 z.f q148) =>
            have q165 := (fun (q150 : Reidx q147) (q151 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q148 (q150.run i)).C))) (q152 : Rep q150.stage q86 q151) => have q153 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q148 (q150.run i)) (@Transfer.Prog.models_empty q150.stage) (Rep.reidx q149 q150) :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _
            (@Transfer.Prog.models_push _ _ _ q7 _ q86 _ q151 q153 q152) :); have q155 := (@Transfer.Prog.models_push q150.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q26
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (stage q86) (fun i => ⟨PUnit.unit, q148 (q150.run i)⟩) (fun i => (q151 i).c) q153 q154 :); have q156 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.2.I) _ _ q155 :); have q164 := (fun (q157 : Reidx q150.stage) (q158 : (i : ShelfModel.Sample) → (q151 (q157.run i)).c.I) (q159 : Rep q157.stage q109 q158) => have q160 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q148 (q150.run (q157.run i))) (@Transfer.Prog.models_empty q157.stage) (Rep.reidx (Rep.reidx q149 q150) q157) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 _ q86 _ (fun i => q151 (q157.run i)) q160 (@Rep.reidx _ q7 _ q86 q151 q152 q157) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q110 _ q109 _ q158 q161 q159 :);
            have q163 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.1.2.s ρ.2) _ (fixed ℝ) _ q162 (@Transfer.tr_std q157.stage Type ℝ) :); (Transfer.doneBase q157.stage _ q163 :) :); (Transfer.discharge _ _ q110 _ _ q156 q164 :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q147 _ _ _ _ (@Transfer.Prog.models_push q147 (PUnit.{1}) _ _ _ z.f _ q148 (@Transfer.Prog.models_empty q147) q149)) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _
            (@Transfer.tr_std q147 (Type 2) Frame) q167 :) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q17.run (q72.run (q77.run (q111.run i))))))
            (@Transfer.Prog.models_empty q111.stage) (@Rep.reidx _ _ _ I _ q99 q111) :); have q171 := (Transfer.Prog.rep_readType _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q143 :); have q172 := (Transfer.Prog.models_push _
            (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Slab (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))).C))) q170 q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2 → ρ.2) q15 _ x _ (fun i => q13 (q17.run (q72.run (q77.run (q111.run i))))) q172 q140 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q76 _ (fun i => q78 (q111.run i)) q173
            (@Rep.reidx _ I _ q76 q78 q79 q111) :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 x q76) _ q174 :); have q176 := (@Transfer.Prog.models_push q111.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab
            (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q86 (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q72.run (q77.run (q111.run i)))))⟩) (fun i => q13
            (q17.run (q72.run (q77.run (q111.run i)))) (q78 (q111.run i))) q143 q175 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.c.I) q110 _ q109 _ q112 q176 q113 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q169) _ q177 :); (Transfer.tr_eq _ _ (start (Bed.pi x) j) (start q86 q109) _ _ q146 q178 :) :); (@Transfer.tr_ex q77.stage q110 (fun i => (q13 (q17.run (q72.run (q77.run i))) (q78 i)).c.I) (fun k => start
            (Bed.pi x) j = start q86 k) (fun (i : ShelfModel.Sample) => fun (k : (q13 (q17.run (q72.run (q77.run i))) (q78 i)).c.I) => @Eq ℝ (@Slab.s (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run i))))).C))
            (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run i))))).C)) (@Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run (q77.run i))))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run
            (q72.run (q77.run i))))).C)) (q2 (q12.run (q17.run (q72.run (q77.run i))))) (Fintype.ofFinite (q2 (q12.run (q17.run (q72.run (q77.run i)))))) (q13 (q17.run (q72.run (q77.run i))))) (q73 (q77.run i))) ((q13 (q17.run (q72.run
            (q77.run i))) (q78 i)).s k)) q108 q180 :) :); have q183 := (Transfer.tr_ex _ _ (fun i => ∃ k, start (Bed.pi x) j = start (ieval x i) k) (fun (i : ShelfModel.Sample) => fun (x46 : q2 (q12.run (q17.run (q72.run i)))) => @Exists
            ((q13 (q17.run (q72.run i)) x46).c.I) (fun (k : (q13 (q17.run (q72.run i)) x46).c.I) => @Eq ℝ (@Slab.s (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run
            (q72.run i)))).C)) (@Slab.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q72.run i)))).C)) (q2 (q12.run (q17.run (q72.run i)))) (Fintype.ofFinite (q2
            (q12.run (q17.run (q72.run i))))) (q13 (q17.run (q72.run i)))) (q73 i)) ((q13 (q17.run (q72.run i)) x46).s k))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q17) q72) q182 :); have q186 := (fun (q184 : ShelfModel.Sample) => @q0 _
            (q4 (q12.run (q17.run (q72.run q184)))) (q13 (q17.run (q72.run q184))) (q18 (q72.run q184)) (q73 q184) :); (Transfer.doneBase q72.stage _ (Transfer.finish _ _ q183 q186) :) :); (Transfer.discharge _ _ q75 _ _ q71 q188 :) :);
            (Transfer.dischargeProof _ _ _ hi _ q16 q189 :) :); (Transfer.discharge _ _ q15 _ _ q11 q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q191 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q193 :)
          exact Transfer.doneClose _ _ q195); rename_i qc0; clear I hi qc0 pi x h j; intro I capture x hi j); exact ⟨j.1,j.2,rfl⟩
    rw [e]; exact (h i).moderate _

variable (ω : Oracle.Eye)

abbrev rate (x : Bed z) := x.stage.rate ω

theorem rate_late (x : Bed z) (d) : (x.late d).rate ω = x.rate ω := by
  rw [rate,stage_late]

theorem rate_prod (hx : x.Ready) (hy : y.Ready) :
    (x.prod y).rate ω = x.rate ω + y.rate ω := by
  rw [rate,stage_prod]; exact hx.sound.rate_prod _ hy.sound

theorem rate_pi {x : I ⟶ᵢ beds z} (h : ∀ i, Ready (x i)) :
    (pi x).rate ω = Scale.sum (fun i => rate ω (x i)) := by
  rw [rate,stage_pi,Stage.Sound.rate_pi ω (fun i => by rw [stages_apply]; exact (h i).sound)]
  simp [rate,stages_apply]
