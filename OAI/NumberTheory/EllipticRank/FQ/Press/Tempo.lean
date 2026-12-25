-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Song

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

namespace Song
variable {z : Input} (ω : Oracle.Eye) {x : Bed z} {v : Mode z} {t u : Song x v}

/-- Shift depths including starts. -/
def late (t : Song x v) (d) : Song (x.late d) v := Transfer.Prog.read ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × ℝ) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2))
  (delta% (delta% (delta% ρ.1).1).2).A) (fun ρ => Test.shift (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens
  (delta% (delta% ρ.1).2).C))) × Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option
  (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (songs x v) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t) d) (songs (Bed.late x d) v) (by
                                                       (set_option backward.isDefEq.respectTransparency false in
                                                        have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q33 := (fun (q4 : Reidx q1)
                                                          (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q31 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                                          (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                                                          (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i =>
                                                          q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :);
                                                          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q30 := (fun (q14 : Reidx q7.stage)
                                                          (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run i)))).K (q5 (q7.run (q14.run i)))) (q8 (q14.run i)).A) (q16 : Rep q14.stage t q15) =>
                                                          have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
                                                          (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run i))) q19
                                                          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i =>
                                                          q8 (q14.run i)) q20 (Rep.reidx q9 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q15 q21 q16 :);
                                                          have q28 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14.stage d q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q17 q22 q18 :);
                                                          have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q17 (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q19
                                                          (Rep.reidx q9 q14)) q18) :); have q25 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                          (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v)
                                                          (Bed.late x d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run i)))⟩, q5 (q7.run (q14.run i))⟩) (fun i => Slab.late (q8 (q14.run i)) (q17 i)) q20 q24 :);
                                                          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q25 :); have q27 := (@Transfer.Prog.fits q14.stage
                                                          ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × ℝ) (fun ρ => Test
                                                          (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
                                                          (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab
                                                          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ =>
                                                          Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                          (fixed Frame) Transfer.Prog.empty z.f) v) x) t) d) (songs (Bed.late x d) v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run i)))⟩, q5 (q7.run (q14.run i))⟩, q8
                                                          (q14.run i)⟩, q15 i⟩, q17 i⟩) q23 q26 :); (Transfer.doneBase q14.stage _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℝ) q28 :) :);
                                                          (Transfer.discharge _ _ (songs x v) _ _ q13 q30 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q31 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q33 :) :);
                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q35 :)
                                                        exact Transfer.doneClose _ _ q37))

theorem Good.late (h : t.Good) {d} (hd : z.G.Mod d) : (t.late d).Good := by
  obtain ⟨a,m,l⟩ := h.bounded
  refine ⟨h.ready.late hd, ?_, a+d,m.add hd,?_⟩
  · (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A}, Test.Additive t ∧ Qualified (admits capture.book v) t → ∀ {d : ℝ}, Test.Additive
       (Test.shift t d) ∧ Qualified (admits capture.book v) (Test.shift t d) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := beds z
        have q70 := fun (q33 : ShelfModel.Stage) => have q68 := (fun (q34 : ShelfModel.Sample → Frame) (q35 : Rep q33 z.f q34) => have q66 := (fun (q36 : Reidx q33) (q37 : (i : ShelfModel.Sample) → Option (q34 (q36.run i)).K.V)
          (q38 : Rep q36.stage v q37) => have q64 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q34 (q36.run (q39.run i))).C))) (q41 : Rep q39.stage x q40) =>
          have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q34 (q36.run (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q35 q36) q39) :);
          have q43 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q37 (q39.run i)) q42 (@Rep.reidx _ _ _ v q37 q38 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ x _ q40 q43 q41 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q44 :); have q63 := (fun (q46 : Reidx q39.stage)
          (q47 : (i : ShelfModel.Sample) → Test (Clock.ports (q34 (q36.run (q39.run (q46.run i)))).K (q37 (q39.run (q46.run i)))) (q40 (q46.run i)).A) (q48 : Rep q46.stage t q47) => have q51 := (Rep.reidx (Rep.reidx
          (Rep.reidx q35 q36) q39) q46 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q34 (q36.run (q39.run (q46.run i)))) (@Transfer.Prog.models_empty q46.stage) q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q37 (q39.run (q46.run i))) q52 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q37 q38 q39) q46) :); have q54 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q40 (q46.run i)) q53 (Rep.reidx q41 q46) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (songs x v) _ t _ q47 q54 q48 :); have q61 := (fun (q49 : ShelfModel.Sample → ℝ) (q50 : Rep q46.stage d q49) => have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q49 q55 q50 :);
          have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q49 (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ q52 (Rep.reidx q41 q46)) q50) :);
          have q58 := (@Transfer.Prog.models_push q46.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
          (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d) (fun i => ⟨⟨PUnit.unit, q34 (q36.run (q39.run (q46.run i)))⟩, q37 (q39.run (q46.run i))⟩) (fun i => Slab.late (q40
          (q46.run i)) (q49 i)) q53 q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q58 :); have q60 := (@Transfer.Prog.fits q46.stage
          ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × ℝ) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A)
          (fun ρ => Test.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => ℝ) (fixed ℝ)
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) d) (songs (Bed.late x d) v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q34 (q36.run (q39.run (q46.run i)))⟩, q37 (q39.run (q46.run i))⟩, q40 (q46.run i)⟩, q47 i⟩, q49 i⟩) q56 q59 :);
          (Transfer.doneBase q46.stage _ q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46.stage Type ℝ) q61 :) :); (Transfer.discharge _ _ (songs x v) _ _ q45 q63 :) :); (Transfer.discharge _ _ q10 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q33 _ _ z.f q34 q35 q36))) q64 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType q33 _ _ _ _ (@Transfer.Prog.models_push q33 (PUnit.{1}) _ _ _ z.f _ q34 (@Transfer.Prog.models_empty q33) q35)) q66 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 2) Frame) q68 :)
        have q91 := fun (q1 : ShelfModel.Stage) => have q89 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q87 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q85 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q13 :); have q84 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run
          (q15.run i)))).K (q5 (q7.run (q15.run i)))) (q8 (q15.run i)).A) (q17 : Rep q15.stage t q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q18
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q21 :); have q82 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Test.Additive (q16 (q23.run i)) ∧ Qualified (admits (q2 (q4.run (q7.run (q15.run (q23.run i))))).book (q5
          (q7.run (q15.run (q23.run i))))) (q16 (q23.run i))) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q7.run (q15.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run (q23.run i)))) q28 q29 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run
          (q23.run i))) q30 (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q23) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ (fun i => q16 (q23.run i)) q71
          (Rep.reidx q17 q23) :); have q80 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q23.stage d q25) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q25
          (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ q28 (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q23)) q26) :); have q32 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q23.run i))))⟩, q5 (q7.run (q15.run (q23.run i)))⟩) (fun i => Slab.late (q8 (q15.run (q23.run i))) (q25 i)) q30 q31 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ d _ q25 q72 q26 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q73 :); have q75 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs (Bed.late x d) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d))
          (Song.late t d) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q23.run i))))⟩, q5 (q7.run (q15.run (q23.run i)))⟩, Slab.late (q8 (q15.run (q23.run i))) (q25 i)⟩) (fun i => Test.shift (q16 (q23.run i)) (q25 i)) q32 q74 :);
          have q76 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q75 :); have q78 := (fun (q77 : ShelfModel.Sample) => @q0 _ _ _ _ (q24 q77) (q25 q77) :);
          have q79 := (Transfer.finish (Clear (Song.late t d)) _ q76 q78 :); (Transfer.doneBase q23.stage _ q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q80 :) :); (Transfer.dischargeProof _ _ _
          (clear h) _ q22 q82 :) :); (Transfer.discharge _ _ (songs x v) _ _ q14 q84 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q85 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q89 :)
        exact Transfer.doneClose _ _ q91); clear x v t late h d hd l; intro capture v x t c d); exact ⟨c.1.shift _,c.2.shift⟩
  · (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A} (a : ℝ), Test.Bounded t a → ∀ {d : ℝ}, Test.Bounded (Test.shift t d) (a + d) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := beds z
        let q20 := fixed ℝ
        have q74 := fun (q37 : ShelfModel.Stage) => have q72 := (fun (q38 : ShelfModel.Sample → Frame) (q39 : Rep q37 z.f q38) => have q70 := (fun (q40 : Reidx q37) (q41 : (i : ShelfModel.Sample) → Option (q38 (q40.run i)).K.V)
          (q42 : Rep q40.stage v q41) => have q68 := (fun (q43 : Reidx q40.stage) (q44 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q38 (q40.run (q43.run i))).C))) (q45 : Rep q43.stage x q44) =>
          have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run (q43.run i))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx q39 q40) q43) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q43.run i)) q46 (@Rep.reidx _ _ _ v q41 q42 q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ x _ q44 q47 q45 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q48 :); have q67 := (fun (q50 : Reidx q43.stage)
          (q51 : (i : ShelfModel.Sample) → Test (Clock.ports (q38 (q40.run (q43.run (q50.run i)))).K (q41 (q43.run (q50.run i)))) (q44 (q50.run i)).A) (q52 : Rep q50.stage t q51) => have q55 := (Rep.reidx (Rep.reidx
          (Rep.reidx q39 q40) q43) q50 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q38 (q40.run (q43.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q41 (q43.run (q50.run i))) q56 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q41 q42 q43) q50) :); have q58 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q44 (q50.run i)) q57 (Rep.reidx q45 q50) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (songs x v) _ t _ q51 q58 q52 :); have q65 := (fun (q53 : ShelfModel.Sample → ℝ) (q54 : Rep q50.stage d q53) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ d _ q53 q59 q54 :);
          have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ q20 _ d _ q53 (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ q56 (Rep.reidx q45 q50)) q54) :);
          have q62 := (@Transfer.Prog.models_push q50.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
          (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d) (fun i => ⟨⟨PUnit.unit, q38 (q40.run (q43.run (q50.run i)))⟩, q41 (q43.run (q50.run i))⟩) (fun i => Slab.late (q44
          (q50.run i)) (q53 i)) q57 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q62 :); have q64 := (@Transfer.Prog.fits q50.stage
          ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × ℝ) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A)
          (fun ρ => Test.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => ℝ) q20
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) d) (songs (Bed.late x d) v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q38 (q40.run (q43.run (q50.run i)))⟩, q41 (q43.run (q50.run i))⟩, q44 (q50.run i)⟩, q51 i⟩, q53 i⟩) q60 q63 :);
          (Transfer.doneBase q50.stage _ q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50.stage Type ℝ) q65 :) :); (Transfer.discharge _ _ (songs x v) _ _ q49 q67 :) :); (Transfer.discharge _ _ q10 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q37 _ _ z.f q38 q39 q40))) q68 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType q37 _ _ _ _ (@Transfer.Prog.models_push q37 (PUnit.{1}) _ _ _ z.f _ q38 (@Transfer.Prog.models_empty q37) q39)) q70 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q37 (Type 2) Frame) q72 :)
        have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q96 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q94 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q13 :); have q93 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run
          (q15.run i)))).K (q5 (q7.run (q15.run i)))) (q8 (q15.run i)).A) (q17 : Rep q15.stage t q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q21
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q16 q23 q17 :); have q91 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage a q18) =>
          have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ a _ q18 q24 q19 :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ q25 :); have q90 := (fun (q27 : Reidx q15.stage)
          (q28 : ∀ (i : ShelfModel.Sample), Test.Bounded (q16 (q27.run i)) (q18 (q27.run i))) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q27 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q27.run i))))) (@Transfer.Prog.models_empty q27.stage) q31 :); have q33 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) q27 :);
          have q34 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run (q27.run i)))) q32 q33 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run (q27.run i))) q34 (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q27) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (songs x v) _ t _ (fun i => q16 (q27.run i)) q75 (Rep.reidx q17 q27) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ a _ (fun i => q18 (q27.run i)) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q19 q27) :);
          have q88 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : Rep q27.stage d q29) => have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ q20 _ d _ q29
          (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ q32 (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q27)) q30) :); have q36 := (@Transfer.Prog.models_push q27.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q27.run i))))⟩, q5 (q7.run (q15.run (q27.run i)))⟩) (fun i => Slab.late (q8 (q15.run (q27.run i))) (q29 i)) q34 q35 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q20 _ d _ q29 q76 q30 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q77 :); have q79 := (@Transfer.Prog.models_push q27.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab
          (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs (Bed.late x d) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d))
          (Song.late t d) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q27.run i))))⟩, q5 (q7.run (q15.run (q27.run i)))⟩, Slab.late (q8 (q15.run (q27.run i))) (q29 i)⟩) (fun i => Test.shift (q16 (q27.run i)) (q29 i)) q36 q78 :);
          have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q20 _ d _ q29 q80 q30 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd a d) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q20 _ (a + d) _ (fun i => q18 (q27.run i) + q29 i) q79 q82 :); have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ q83 :); have q86 := (fun (q85 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q28 q85)
          (q29 q85) :); have q87 := (Transfer.finish (Bound (Song.late t d) (a + d)) _ q84 q86 :); (Transfer.doneBase q27.stage _ q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℝ) q88 :) :);
          (Transfer.dischargeProof _ _ _ l _ q26 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q91 :) :); (Transfer.discharge _ _ (songs x v) _ _ q14 q93 :) :); (Transfer.discharge _ _ q10 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q94 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q98 :)
        exact Transfer.doneClose _ _ q100); clear x v t late h d hd a m l; intro capture v x t a l d); exact l.shift d

private theorem give {W : Type} {α : W → Type} {c : Ctx α} {P : Ports}
    (t : Test P c.Ω) (d) : t.Stitch (Tape.step c d (P:=Clock.dry)).scene (t.shift d) := by
  simpa using Test.Stitch.carry t id 0 d (by simp : (t.pull id).shift 0 ≤ t)
    (Tape.step_read c d id (P:=Clock.dry))

theorem gross_late (h : t.Good) {d} (hd : z.G.Mod d) :
    (t.late d).gross ω = t.gross ω + z.G.res d * x.rate ω := by
  let r := h.record ω
  let s := (h.late hd).record ω
  apply le_antisymm
  · refine s.stitch r (h.ready.sound.step ω (cold z) hd) ?_
    (suffices q0 : ∀ (capture : Frame), ∀ {x12 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ {x13 : ℝ}, ∀ {x14 : Option capture.K.V}, ∀ {x15 : Test (Clock.ports capture.K x14) x12.A}, ∀ (w : Oracle.World), (Window capture
       (Slab.late x12 x13).c w) → @LE.le ℝ _ ((fun (w : Oracle.World) => @Db.fare (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (@Slab.c
       (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (@Slab.late (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
       (@Catalog.tokens capture.g capture.C)) x12 x13)) capture.K (@Reader.table capture.toPalette capture.extra capture.book capture.reader w) x14 (@Slab.play (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C))
       (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (Clock.ports capture.K x14) (@Slab.late (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
       (@Catalog.tokens capture.g capture.C)) x12 x13) (@Test.shift (Clock.ports capture.K x14) (@Slab.A (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
       (@Catalog.tokens capture.g capture.C)) x12) x15 x13))) w) ((fun w => Db.fare (capture.reader.table w) x14 (Slab.play x12 x15)) w + (fun w => Db.fare (capture.reader.table w) none (Tape.step x12.c x13)) w) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := beds z
        let q10 := fixed ℝ
        let q14 := modes z
        let q26 := Bed.late x d
        let q35 := Bed.stage q26
        let q39 := Reel.reader (play (late t d))
        have q79 := fun (q42 : ShelfModel.Stage) => have q77 := (fun (q43 : ShelfModel.Sample → Frame) (q44 : Rep q42 z.f q43) => have q75 := (fun (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → Option (q43 (q45.run i)).K.V)
          (q47 : Rep q45.stage v q46) => have q73 := (fun (q48 : Reidx q45.stage) (q49 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q43 (q45.run (q48.run i))).C))) (q50 : Rep q48.stage x q49) =>
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q44 q45) q48) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q14 _ v _ (fun i => q46 (q48.run i)) q51 (@Rep.reidx _ q14 _ v q46 q47 q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q7 _ x _ q49 q52 q50 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q53 :); have q72 := (fun (q55 : Reidx q48.stage)
          (q56 : (i : ShelfModel.Sample) → Test (Clock.ports (q43 (q45.run (q48.run (q55.run i)))).K (q46 (q48.run (q55.run i)))) (q49 (q55.run i)).A) (q57 : Rep q55.stage t q56) => have q60 := (Rep.reidx (Rep.reidx
          (Rep.reidx q44 q45) q48) q55 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q48.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q60 :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q14 _ v _ (fun i => q46 (q48.run (q55.run i))) q61 (@Rep.reidx _ q14 _ v _ (@Rep.reidx _ q14 _ v q46 q47 q48) q55) :); have q63 := (Transfer.Prog.models_push _
          (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ x _ (fun i => q49 (q55.run i)) q62 (Rep.reidx q50 q55) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (songs x v) _ t _ q56 q63 q57 :); have q70 := (fun (q58 : ShelfModel.Sample → ℝ) (q59 : Rep q55.stage d q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ d _ q58 q64 q59 :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ q10 _ d _ q58 (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q61 (Rep.reidx q50 q55)) q59) :);
          have q67 := (@Transfer.Prog.models_push q55.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q26 (fun i => ⟨⟨PUnit.unit, q43 (q45.run (q48.run (q55.run i)))⟩, q46 (q48.run (q55.run i))⟩) (fun i => Slab.late (q49
          (q55.run i)) (q58 i)) q62 q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q67 :); have q69 := (@Transfer.Prog.fits q55.stage
          ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × ℝ) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A)
          (fun ρ => Test.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => ℝ) q10
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) v) x) t) d) (songs q26 v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q43 (q45.run (q48.run (q55.run i)))⟩, q46 (q48.run (q55.run i))⟩, q49 (q55.run i)⟩, q56 i⟩, q58 i⟩) q65 q68 :);
          (Transfer.doneBase q55.stage _ q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type ℝ) q70 :) :); (Transfer.discharge _ _ (songs x v) _ _ q54 q72 :) :); (Transfer.discharge _ _ q7 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q42 _ _ z.f q43 q44 q45))) q73 :) :); (Transfer.discharge _ _ q14 _ _
          (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ z.f _ q43 (@Transfer.Prog.models_empty q42) q44)) q75 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Frame) q77 :)
        let q93 := Reel.step (Bed.stage x) (cold z) d
        let q94 := Reel.reader q93
        have q106 := @Reel.reader._proof_1 z (Bed.stage x) (cold z) q93
        have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q130 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q128 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage d q8) => have q126 := (fun (q11 : Reidx q4.stage) (q12 : (i : ShelfModel.Sample) → Option (q2 (q4.run
          (q11.run i))).K.V) (q13 : Rep q11.stage v q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx
          (Rep.reidx q3 q4) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q14 _ v _ q12 q15 q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ x _
          (fun i => q5 (q11.run i)) q16 (@Rep.reidx _ q7 _ x q5 q6 q11) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q17 :); have q125 := (fun (q19 : Reidx q11.stage)
          (q20 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q11.run (q19.run i)))).K (q12 (q19.run i))) (q5 (q11.run (q19.run i))).A) (q21 : Rep q19.stage t q20) =>
          have q119 : (∀ (q22 : Obj.El Oracle.Worlds), ∀ (q23 : Reidx q19.stage), ∀ (q24 : ShelfModel.Sample → Oracle.World), (Rep q23.stage q22 q24) → @Transfer.Tr q23.stage (window q35 q22 → Transfer.Prog.readProp
            ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q10 (Transfer.Prog.push Unit (fun ρ => ℝ) q10 Transfer.Prog.empty (ieval q39 q22)) (ieval (Reel.reader
            (play t)) q22 + ieval q94 q22))) (fun (i : ShelfModel.Sample) => (@Window (@Sigma.snd (PUnit.{1}) (fun x => Frame) (@Sigma.fst ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst
            ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run
            (q19.run (q23.run i))))).c⟩, q24 i⟩)))) (@Sigma.snd ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C)))
            (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))).c⟩, q24 i⟩))) (@Sigma.snd
            ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run
            (q19.run (q23.run i))))).c⟩, q24 i⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) (q12 (q19.run
            (q23.run i))) (Slab.play (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))) (Test.shift (q20 (q23.run i)) (q8 (q11.run (q19.run (q23.run i))))))⟩, Db.fare ((q2 (q4.run (q11.run (q19.run
            (q23.run i))))).reader.table (q24 i)) (q12 (q19.run (q23.run i))) (Slab.play (q5 (q11.run (q19.run (q23.run i)))) (q20 (q23.run i))) + Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) none (Tape.step
            (q5 (q11.run (q19.run (q23.run i)))).c (q8 (q11.run (q19.run (q23.run i)))))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) (q12 (q19.run
            (q23.run i))) (Slab.play (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))) (Test.shift (q20 (q23.run i)) (q8 (q11.run (q19.run (q23.run i))))))⟩, Db.fare ((q2 (q4.run (q11.run (q19.run
            (q23.run i))))).reader.table (q24 i)) (q12 (q19.run (q23.run i))) (Slab.play (q5 (q11.run (q19.run (q23.run i)))) (q20 (q23.run i))) + Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) none (Tape.step
            (q5 (q11.run (q19.run (q23.run i)))).c (q8 (q11.run (q19.run (q23.run i)))))⟩)))) := (fun (q22 : Obj.El Oracle.Worlds) (q23 : Reidx q19.stage) (q24 : ShelfModel.Sample → Oracle.World) (q25 : Rep q23.stage q22 q24) =>
          have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q19) q23 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q19.run (q23.run i)))))
          (@Transfer.Prog.models_empty q23.stage) q27 :); have q29 := (Rep.reidx (@Rep.reidx _ q7 _ x _ (@Rep.reidx _ q7 _ x q5 q6 q11) q19) q23 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q5 (q11.run (q19.run (q23.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ d _ (fun i => q8 (q11.run (q19.run (q23.run i)))) q30 (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q11) q19) q23) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ q31 :); have q33 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q26 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩) (fun i => Slab.late (q5 (q11.run (q19.run
          (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))) q28 q32 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z q26) _ q33 :); have q36 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35 (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩)
          (fun i => (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))).c) q28 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q22 _ q24 q36 q25 :);
          have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q14 _ v _ (fun i => q12 (q19.run (q23.run i))) q28 (@Rep.reidx _ q14 _ v _
          (@Rep.reidx _ q14 _ v q12 q13 q19) q23) :); have q41 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q26 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, q12
          (q19.run (q23.run i))⟩) (fun i => Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))) q40 q32 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _
          (@Transfer.Prog.models_push _ _ _ q10 _ d _ _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q40 q29) (@Rep.reidx _ _ _ t q20 q21 q23)) (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q11) q19) q23)) :); have q81 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs q26 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q26) (late t d) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, q12 (q19.run
          (q23.run i))⟩, Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))⟩) (fun i => Test.shift (q20 (q23.run i)) (q8 (q11.run (q19.run (q23.run i))))) q41 q80 :);
          have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@play._proof_1 z q26 v (late t d)) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q14 _ v _ (fun i => q12 (q19.run (q23.run i))) q36
          (@Rep.reidx _ q14 _ v _ (@Rep.reidx _ q14 _ v q12 q13 q19) q23) :); have q84 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ =>
          Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q35 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q35) v) (play (late t d)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run
          (q23.run i))))⟩, (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))).c⟩, q12 (q19.run (q23.run i))⟩) (fun i => Slab.play (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run
          (q23.run i))))) (Test.shift (q20 (q23.run i)) (q8 (q11.run (q19.run (q23.run i)))))) q83 q82 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q35 v (play (late t d))) _ q84 :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q23.stage) (@Transfer.tr_std q23.stage Type Oracle.World) :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q86 (@Transfer.tr_std q23.stage Type ℝ) :); have q88 := (@Transfer.Prog.models_push q23.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q10) q39 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table w) (q12 (q19.run (q23.run i)))
          (Slab.play (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))) (Test.shift (q20 (q23.run i)) (q8 (q11.run (q19.run (q23.run i))))))) q87 q85 :); have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q88 q25 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q10 q39 q22) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (ieval q39 q22) _
          (fun i => Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) (q12 (q19.run (q23.run i))) (Slab.play (Slab.late (q5 (q11.run (q19.run (q23.run i)))) (q8 (q11.run (q19.run (q23.run i))))) (Test.shift (q20
          (q23.run i)) (q8 (q11.run (q19.run (q23.run i))))))) (@Transfer.Prog.models_empty q23.stage) q90 :); let q92 := (ieval (Reel.reader (play t)) q22 :); let q95 := (ieval q94 q22 :); have q96 := (@ieval._proof_1 Oracle.Worlds q10
          (Reel.reader (play t)) q22 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ q30 :); have q98 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩) (fun i => (q5 (q11.run
          (q19.run (q23.run i)))).c) q28 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q14 _ v _ (fun i => q12 (q19.run (q23.run i))) q98 (@Rep.reidx _ q14 _ v _ (@Rep.reidx _ q14 _ v q12 q13 q19) q23) :);
          have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@play._proof_1 z x v t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q40 q29) (@Rep.reidx _ _ _ t q20 q21 q23)) :);
          have q101 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x) v)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
          (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) v) (play t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, (q5 (q11.run (q19.run
          (q23.run i)))).c⟩, q12 (q19.run (q23.run i))⟩) (fun i => Slab.play (q5 (q11.run (q19.run (q23.run i)))) (q20 (q23.run i))) q99 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z (Bed.stage x) v
          (play t)) _ q101 :); have q103 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q10) (Reel.reader (play t)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2
          (q4.run (q11.run (q19.run (q23.run i))))).reader.table w) (q12 (q19.run (q23.run i))) (Slab.play (q5 (q11.run (q19.run (q23.run i)))) (q20 (q23.run i)))) q87 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q103 q25 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q92 _ (fun i => Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) (q12 (q19.run (q23.run i)))
          (Slab.play (q5 (q11.run (q19.run (q23.run i)))) (q20 (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q96 _ q104) :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
          (cold._proof_1 z) _ q28 :); have q108 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q14 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) (cold z) (fun i => ⟨⟨PUnit.unit, q2
          (q4.run (q11.run (q19.run (q23.run i))))⟩, (q5 (q11.run (q19.run (q23.run i)))).c⟩) (fun i => none) q98 q107 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z (Bed.stage x) (cold z) d) _
          (@Transfer.Prog.models_push _ _ _ q10 _ d _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q14 _ _ _ _ q28 q107) q97) (Rep.reidx (Rep.reidx (Rep.reidx q9 q11) q19) q23)) :);
          have q110 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x)
          (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) (cold z)) q93 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q19.run (q23.run i))))⟩, (q5
          (q11.run (q19.run (q23.run i)))).c⟩, none⟩) (fun i => Tape.step (q5 (q11.run (q19.run (q23.run i)))).c (q8 (q11.run (q19.run (q23.run i))))) q108 q109 :); have q111 := (@Transfer.Prog.models_push q23.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q10) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q10) q94 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table w) none (Tape.step (q5 (q11.run
          (q19.run (q23.run i)))).c (q8 (q11.run (q19.run (q23.run i)))))) q87 (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q110) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q111 q25 :);
          have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q10 q94 q22) _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q95 _ (fun i => Db.fare ((q2 (q4.run (q11.run (q19.run
          (q23.run i))))).reader.table (q24 i)) none (Tape.step (q5 (q11.run (q19.run (q23.run i)))).c (q8 (q11.run (q19.run (q23.run i)))))) q105 q113 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q92 q95) _ q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q92 + q95) _ (fun i => Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) (q12
          (q19.run (q23.run i))) (Slab.play (q5 (q11.run (q19.run (q23.run i)))) (q20 (q23.run i))) + Db.fare ((q2 (q4.run (q11.run (q19.run (q23.run i))))).reader.table (q24 i)) none (Tape.step (q5 (q11.run (q19.run (q23.run i)))).c (q8
          (q11.run (q19.run (q23.run i)))))) q91 q115 :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q116 :); (Transfer.tr_arrow (window q35 q22) _ _ _ q38 q117 :) :); have q120 := (Transfer.tr_all _ _ (fun w =>
          window q35 w → ieval q39 w ≤ ieval (Reel.reader (play t)) w + ieval q94 w) (fun i w => Window (q2 (q4.run (q11.run (q19.run i)))) (Slab.late (q5 (q11.run (q19.run i))) (q8 (q11.run (q19.run i)))).c w → Db.fare ((q2 (q4.run
          (q11.run (q19.run i)))).reader.table w) (q12 (q19.run i)) (Slab.play (Slab.late (q5 (q11.run (q19.run i))) (q8 (q11.run (q19.run i)))) (Test.shift (q20 i) (q8 (q11.run (q19.run i))))) ≤ Db.fare ((q2 (q4.run (q11.run
          (q19.run i)))).reader.table w) (q12 (q19.run i)) (Slab.play (q5 (q11.run (q19.run i))) (q20 i)) + Db.fare ((q2 (q4.run (q11.run (q19.run i)))).reader.table w) none (Tape.step (q5 (q11.run (q19.run i))).c (q8 (q11.run
          (q19.run i))))) (@Transfer.tr_std q19.stage Type Oracle.World) q119 :); have q123 := (fun (q121 : ShelfModel.Sample) => @q0 (q2 (q4.run (q11.run (q19.run q121)))) (q5 (q11.run (q19.run q121))) (q8 (q11.run (q19.run q121))) (q12
          (q19.run q121)) (q20 q121) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q120 q123) :) :); (Transfer.discharge _ _ (songs x v) _ _ q18 q125 :) :); (Transfer.discharge _ _ q14 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q128 :) :);
          (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q130 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q132 :)
        exact Transfer.doneClose _ _ q134); clear x v t gross_late h d hd r s; intro capture x d v t)
    intro w hw
    apply hw.db.merge
    rw [Slab.scene_late]
    exact give _ d
  · have a : t.gross ω ≤ (t.late d).gross ω + z.G.res (-d) * x.rate ω := by
      refine r.stitch s (h.ready.sound.step ω (cold z) hd.neg) ?_
      (suffices q0 : ∀ (capture : Frame), ∀ {x12 : Slab (Catalog.Sym
         (Catalog.tokens capture.C))}, ∀ {x13 : Option capture.K.V}, ∀ {x14 : Test (Clock.ports capture.K x13) x12.A}, ∀ {x15 : ℝ}, ∀ (w : Oracle.World), (Window capture x12.c w) → @LE.le ℝ _ ((fun w => Db.fare (capture.reader.table w) x13
         (Slab.play x12 x14)) w) (@HAdd.hAdd ℝ ℝ ℝ _ ((fun (w : Oracle.World) => @Db.fare (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (@Slab.c
         (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (@Slab.late (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
         (@Catalog.tokens capture.g capture.C)) x12 x15)) capture.K (@Reader.table capture.toPalette capture.extra capture.book capture.reader w) x13 (@Slab.play (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C))
         (@Catalog.Sym capture.g (@Catalog.tokens capture.g capture.C)) (Clock.ports capture.K x13) (@Slab.late (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
         (@Catalog.tokens capture.g capture.C)) x12 x15) (@Test.shift (Clock.ports capture.K x13) (@Slab.A (@Catalog.Slot capture.g (@Catalog.tokens capture.g capture.C)) (@Catalog.Sym capture.g
         (@Catalog.tokens capture.g capture.C)) x12) x14 x15))) w) ((fun w => Db.fare (capture.reader.table w) none (Tape.step x12.c (-x15))) w)) from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := beds z
          let q11 := modes z
          let q21 := fixed ℝ
          let q47 := Bed.late x d
          let q48 := Reel.reader (play (late t d))
          let q50 := Reel.step (Bed.stage x) (cold z) (-d)
          let q51 := Reel.reader q50
          have q53 := @Reel.reader._proof_1 z (Bed.stage q47) v (play (late t d))
          have q96 := fun (q59 : ShelfModel.Stage) => have q94 := (fun (q60 : ShelfModel.Sample → Frame) (q61 : Rep q59 z.f q60) => have q92 := (fun (q62 : Reidx q59) (q63 : (i : ShelfModel.Sample) → Option (q60 (q62.run i)).K.V)
            (q64 : Rep q62.stage v q63) => have q90 := (fun (q65 : Reidx q62.stage) (q66 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q60 (q62.run (q65.run i))).C))) (q67 : Rep q65.stage x q66) =>
            have q68 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q60 (q62.run (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q61 q62) q65) :);
            have q69 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q11 _ v _ (fun i => q63 (q65.run i)) q68 (@Rep.reidx _ q11 _ v q63 q64 q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) q7 _ x _ q66 q69 q67 :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q70 :); have q89 := (fun (q72 : Reidx q65.stage)
            (q73 : (i : ShelfModel.Sample) → Test (Clock.ports (q60 (q62.run (q65.run (q72.run i)))).K (q63 (q65.run (q72.run i)))) (q66 (q72.run i)).A) (q74 : Rep q72.stage t q73) => have q77 := (Rep.reidx (Rep.reidx
            (Rep.reidx q61 q62) q65) q72 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q60 (q62.run (q65.run (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q77 :);
            have q79 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q11 _ v _ (fun i => q63 (q65.run (q72.run i))) q78 (@Rep.reidx _ q11 _ v _ (@Rep.reidx _ q11 _ v q63 q64 q65) q72) :); have q80 := (Transfer.Prog.models_push _
            (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ x _ (fun i => q66 (q72.run i)) q79 (Rep.reidx q67 q72) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
            (songs x v) _ t _ q73 q80 q74 :); have q87 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q72.stage d q75) => have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ d _ q75 q81 q76 :);
            have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ q21 _ d _ q75 (@Transfer.Prog.models_push _ _ _ q7 _ x _ _ q78 (Rep.reidx q67 q72)) q76) :);
            have q84 := (@Transfer.Prog.models_push q72.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
            Option ρ.2.K.V) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q47 (fun i => ⟨⟨PUnit.unit, q60 (q62.run (q65.run (q72.run i)))⟩, q63 (q65.run (q72.run i))⟩) (fun i => Slab.late (q66
            (q72.run i)) (q75 i)) q79 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q84 :); have q86 := (@Transfer.Prog.fits q72.stage
            ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × ℝ) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A)
            (fun ρ => Test.shift ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => ℝ) q21
            (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) d) (songs q47 v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q60 (q62.run (q65.run (q72.run i)))⟩, q63 (q65.run (q72.run i))⟩, q66 (q72.run i)⟩, q73 i⟩, q75 i⟩) q82 q85 :);
            (Transfer.doneBase q72.stage _ q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage Type ℝ) q87 :) :); (Transfer.discharge _ _ (songs x v) _ _ q71 q89 :) :); (Transfer.discharge _ _ q7 _ _
            (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q59 _ _ z.f q60 q61 q62))) q90 :) :); (Transfer.discharge _ _ q11 _ _
            (@Transfer.Prog.rep_readType q59 _ _ _ _ (@Transfer.Prog.models_push q59 (PUnit.{1}) _ _ _ z.f _ q60 (@Transfer.Prog.models_empty q59) q61)) q92 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Frame) q94 :)
          have q106 := @Reel.reader._proof_1 z (Bed.stage x) (cold z) q50
          have q109 := @Reel.step._proof_1 z (Bed.stage x) (cold z) (-d)
          have q139 := fun (q1 : ShelfModel.Stage) => have q137 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q135 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
            (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q133 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q8.run i))).K.V) (q10 : Rep q8.stage v q9) => have q12 := (Transfer.Prog.models_push _
            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
            Option ρ.2.K.V) q11 _ v _ q9 q12 q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ x _ (fun i => q5 (q8.run i)) q13 (@Rep.reidx _ q7 _ x q5 q6 q8) :);
            have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q14 :); have q132 := (fun (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q8.run
            (q16.run i)))).K (q9 (q16.run i))) (q5 (q8.run (q16.run i))).A) (q18 : Rep q16.stage t q17) => have q130 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q16.stage d q19) =>
            have q124 : (∀ (q22 : Obj.El Oracle.Worlds), ∀ (q23 : Reidx q16.stage), ∀ (q24 : ShelfModel.Sample → Oracle.World), (Rep q23.stage q22 q24) → @Transfer.Tr q23.stage (window (Bed.stage x) q22 → Transfer.Prog.readProp
              ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q21 (Transfer.Prog.push Unit (fun ρ => ℝ) q21 Transfer.Prog.empty (ieval (Reel.reader (play t)) q22))
              (ieval q48 q22 + ieval q51 q22))) (fun (i : ShelfModel.Sample) => (@Window (@Sigma.snd (PUnit.{1}) (fun x => Frame) (@Sigma.fst ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst
              ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩, (q5 (q8.run (q16.run (q23.run i)))).c⟩, q24 i⟩)))) (@Sigma.snd
              ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, q2 (q4.run
              (q8.run (q16.run (q23.run i))))⟩, (q5 (q8.run (q16.run (q23.run i)))).c⟩, q24 i⟩))) (@Sigma.snd ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, q2 (q4.run
              (q8.run (q16.run (q23.run i))))⟩, (q5 (q8.run (q16.run (q23.run i)))).c⟩, q24 i⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q8.run (q16.run
              (q23.run i))))).reader.table (q24 i)) (q9 (q16.run (q23.run i))) (Slab.play (q5 (q8.run (q16.run (q23.run i)))) (q17 (q23.run i)))⟩, Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) (q9 (q16.run
              (q23.run i))) (Slab.play (Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))) (Test.shift (q17 (q23.run i)) (q19 (q23.run i)))) + Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) none
              (Tape.step (q5 (q8.run (q16.run (q23.run i)))).c (-q19 (q23.run i)))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) (q9 (q16.run (q23.run i)))
              (Slab.play (q5 (q8.run (q16.run (q23.run i)))) (q17 (q23.run i)))⟩, Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) (q9 (q16.run (q23.run i))) (Slab.play (Slab.late (q5 (q8.run (q16.run
              (q23.run i)))) (q19 (q23.run i))) (Test.shift (q17 (q23.run i)) (q19 (q23.run i)))) + Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) none (Tape.step (q5 (q8.run (q16.run (q23.run i)))).c (-q19
              (q23.run i)))⟩)))) := (fun (q22 : Obj.El Oracle.Worlds) (q23 : Reidx q16.stage) (q24 : ShelfModel.Sample → Oracle.World) (q25 : Rep q23.stage q22 q24) => have q26 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q4) q8) q16) q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q26 :);
            have q28 := (Rep.reidx (@Rep.reidx _ q7 _ x _ (@Rep.reidx _ q7 _ x q5 q6 q8) q16) q23 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ x _ (fun i => q5 (q8.run (q16.run
            (q23.run i)))) q27 q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ q29 :); have q31 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩) (fun i => (q5 (q8.run
            (q16.run (q23.run i)))).c) q27 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q22 _ q24 q31 q25 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q32 :); have q34 := (@ieval._proof_1 Oracle.Worlds q21 (Reel.reader (play t)) q22 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q11 _ v _ (fun i => q9 (q16.run
            (q23.run i))) q27 (@Rep.reidx _ q11 _ v _ (@Rep.reidx _ q11 _ v q9 q10 q16) q23) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ x _ (fun i => q5 (q8.run (q16.run
            (q23.run i)))) q35 q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ (fun i => q17 (q23.run i)) q36 (@Rep.reidx _ _ _ t q17 q18 q23) :);
            have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@play._proof_1 z x v t) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q11 _ v _ (fun i => q9 (q16.run (q23.run i))) q31 (@Rep.reidx _ q11 _ v _
            (@Rep.reidx _ q11 _ v q9 q10 q16) q23) :); have q40 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
            (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
            (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) v) (play t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run
            (q16.run (q23.run i))))⟩, (q5 (q8.run (q16.run (q23.run i)))).c⟩, q9 (q16.run (q23.run i))⟩) (fun i => Slab.play (q5 (q8.run (q16.run (q23.run i)))) (q17 (q23.run i))) q39 q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _
            (@Reel.reader._proof_1 z (Bed.stage x) v (play t)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q23.stage)
            (@Transfer.tr_std q23.stage Type Oracle.World) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q21 _ (fun i => ℝ) q42 (@Transfer.tr_std q23.stage Type ℝ) :);
            have q44 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q21) (Reel.reader (play t)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q8.run (q16.run
            (q23.run i))))).reader.table w) (q9 (q16.run (q23.run i))) (Slab.play (q5 (q8.run (q16.run (q23.run i)))) (q17 (q23.run i)))) q43 q41 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q44 q25 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (ieval (Reel.reader (play t)) q22) _ (fun i => Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table
            (q24 i)) (q9 (q16.run (q23.run i))) (Slab.play (q5 (q8.run (q16.run (q23.run i)))) (q17 (q23.run i)))) (@Transfer.Prog.models_empty q23.stage) (Transfer.Prog.rep_read _ _ _ _ _ q34 _ q45) :); let q49 := (ieval q48 q22 :);
            let q52 := (ieval q51 q22 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ q21 _ d _ _ q29 (@Rep.reidx _ q21 _ d q19 q20 q23)) :);
            have q55 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q47
            (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩) (fun i => Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))) q27 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
            (@Bed.stage._proof_1 z q47) _ q55 :); have q57 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage q47) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩) (fun i => (Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))).c) q27 q56 :);
            have q58 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q11 _ v _ (fun i => q9 (q16.run (q23.run i))) q57 (@Rep.reidx _ q11 _ v _ (@Rep.reidx _ q11 _ v q9 q10 q16) q23) :);
            have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q96) _ (@Transfer.Prog.models_push _ _ _ q21 _ d _ _ q37 (@Rep.reidx _ q21 _ d q19 q20 q23)) :); have q98 := (@Transfer.Prog.models_push q23.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q11 (Transfer.Prog.push PUnit.{1} (fun ρ =>
            Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q47 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩, q9 (q16.run (q23.run i))⟩) (fun i => Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19
            (q23.run i))) q35 q54 :); have q99 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
            (songs q47 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q11
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) q47) (late t d) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩, q9 (q16.run (q23.run i))⟩, Slab.late (q5 (q8.run
            (q16.run (q23.run i)))) (q19 (q23.run i))⟩) (fun i => Test.shift (q17 (q23.run i)) (q19 (q23.run i))) q98 q97 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@play._proof_1 z q47 v (late t d)) _ q99 :);
            have q101 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage q47) v)
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
            (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage q47)) v) (play (late t d)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩, (Slab.late (q5
            (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))).c⟩, q9 (q16.run (q23.run i))⟩) (fun i => Slab.play (Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))) (Test.shift (q17 (q23.run i)) (q19
            (q23.run i)))) q58 q100 :); have q102 := (@Transfer.Prog.models_push q23.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q21) q48 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q8.run
            (q16.run (q23.run i))))).reader.table w) (q9 (q16.run (q23.run i))) (Slab.play (Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))) (Test.shift (q17 (q23.run i)) (q19 (q23.run i))))) q43
            (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q101) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q102 q25 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 Oracle.Worlds q21 q48 q22) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ q49 _ (fun i => Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) (q9 (q16.run
            (q23.run i))) (Slab.play (Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))) (Test.shift (q17 (q23.run i)) (q19 (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q104 :);
            have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q27 :); have q108 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ =>
            Option ρ.1.2.K.V) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
            (Bed.stage x)) (cold z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩, (q5 (q8.run (q16.run (q23.run i)))).c⟩) (fun i => none) q31 q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ d _
            (fun i => q19 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q20 q23) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg d) _ q110 :);
            have q112 := (@Transfer.Prog.models_push q23.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z) (fun i => ⟨PUnit.unit, q2
            (q4.run (q8.run (q16.run (q23.run i))))⟩) (fun i => none) q27 q107 :); have q113 := (@Transfer.Prog.models_push q23.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
            (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (cold z)) (Bed.stage x) (fun i => ⟨⟨PUnit.unit, q2
            (q4.run (q8.run (q16.run (q23.run i))))⟩, none⟩) (fun i => (q5 (q8.run (q16.run (q23.run i)))).c) q112 q30 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (-d) _ (fun i => -q19 (q23.run i)) q113 q111 :);
            have q115 := (@Transfer.Prog.models_push q23.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x)
            (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) (cold z)) q50 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q23.run i))))⟩, (q5
            (q8.run (q16.run (q23.run i)))).c⟩, none⟩) (fun i => Tape.step (q5 (q8.run (q16.run (q23.run i)))).c (-q19 (q23.run i))) q108 (Transfer.Prog.rep_read _ _ _ _ _ q109 _ q114) :); have q116 := (@Transfer.Prog.models_push q23.stage
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q21) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q21) q51 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table w) none (Tape.step (q5 (q8.run
            (q16.run (q23.run i)))).c (-q19 (q23.run i)))) q43 (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q115) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q22 _ q24 q116 q25 :);
            have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds q21 q51 q22) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ q52 _ (fun i => Db.fare ((q2 (q4.run (q8.run (q16.run
            (q23.run i))))).reader.table (q24 i)) none (Tape.step (q5 (q8.run (q16.run (q23.run i)))).c (-q19 (q23.run i)))) q105 q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _
            (@instAddHy._proof_1 ℝ Real.instAdd q49 q52) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (q49 + q52) _ (fun i => Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table (q24 i)) (q9
            (q16.run (q23.run i))) (Slab.play (Slab.late (q5 (q8.run (q16.run (q23.run i)))) (q19 (q23.run i))) (Test.shift (q17 (q23.run i)) (q19 (q23.run i)))) + Db.fare ((q2 (q4.run (q8.run (q16.run (q23.run i))))).reader.table
            (q24 i)) none (Tape.step (q5 (q8.run (q16.run (q23.run i)))).c (-q19 (q23.run i)))) q46 q120 :); have q122 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q121 :); (Transfer.tr_arrow (window
            (Bed.stage x) q22) _ _ _ q33 q122 :) :); have q125 := (Transfer.tr_all _ _ (fun w => window (Bed.stage x) w → ieval (Reel.reader (play t)) w ≤ ieval q48 w + ieval q51 w) (fun i w => Window (q2 (q4.run (q8.run (q16.run i)))) (q5
            (q8.run (q16.run i))).c w → Db.fare ((q2 (q4.run (q8.run (q16.run i)))).reader.table w) (q9 (q16.run i)) (Slab.play (q5 (q8.run (q16.run i))) (q17 i)) ≤ Db.fare ((q2 (q4.run (q8.run (q16.run i)))).reader.table w) (q9
            (q16.run i)) (Slab.play (Slab.late (q5 (q8.run (q16.run i))) (q19 i)) (Test.shift (q17 i) (q19 i))) + Db.fare ((q2 (q4.run (q8.run (q16.run i)))).reader.table w) none (Tape.step (q5 (q8.run (q16.run i))).c (-q19 i)))
            (@Transfer.tr_std q16.stage Type Oracle.World) q124 :); have q128 := (fun (q126 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run (q16.run q126)))) (q5 (q8.run (q16.run q126))) (q9 (q16.run q126)) (q17 q126) (q19 q126) :);
            (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q125 q128) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q130 :) :); (Transfer.discharge _ _ (songs x v) _ _ q15 q132 :) :);
            (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q133 :) :);
            (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q135 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q137 :)
          exact Transfer.doneClose _ _ q139); clear x v t gross_late h d hd r s; intro capture x v t d); intro w hw
      apply hw.db.merge
      rw [Slab.scene_late]
      simpa using! give ((x.play t).scene.shift d) (-d)
    rw [Scale.res_neg d] at a
    linarith

/-- Net price shift invariant: gross changes by shift times rate
(stitch with cold step). -/
theorem price_late (h : t.Good) {d} (hd : z.G.Mod d) : (t.late d).price ω = t.price ω := by
  rw [price, price, show (0 : Song (x.late d) v) = late 0 d from by (suffices q0 : ∀ (capture : Frame), ∀ {x10 : Option capture.K.V}, ∀ {x11 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ {x12 : ℝ}, @Eq (Test
                                                                       (Clock.ports capture.K x10) (Slab.late x11 x12).A) 0 (Test.shift 0 x12) from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        have q54 := fun (q17 : ShelfModel.Stage) => have q52 := (fun (q18 : ShelfModel.Sample → Frame) (q19 : Rep q17 z.f q18) => have q50 := (fun (q20 : Reidx q17)
                                                                          (q21 : (i : ShelfModel.Sample) → Option (q18 (q20.run i)).K.V) (q22 : Rep q20.stage v q21) => have q48 := (fun (q23 : Reidx q20.stage)
                                                                          (q24 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q18 (q20.run (q23.run i))).C))) (q25 : Rep q23.stage x q24) =>
                                                                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
                                                                          (Rep.reidx (Rep.reidx q19 q20) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q21 (q23.run i)) q26
                                                                          (@Rep.reidx _ _ _ v q21 q22 q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q24 q27 q25 :);
                                                                          have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q28 :); have q47 := (fun (q30 : Reidx q23.stage)
                                                                          (q31 : (i : ShelfModel.Sample) → Test (Clock.ports (q18 (q20.run (q23.run (q30.run i)))).K (q21 (q23.run (q30.run i)))) (q24 (q30.run i)).A) (q32 : @Rep q30.stage
                                                                          (songs x v) (fun i => Test (Clock.ports (q18 (q20.run (q23.run (q30.run i)))).K (q21 (q23.run (q30.run i)))) (q24 (q30.run i)).A) 0 q31) => have q35 := (Rep.reidx
                                                                          (Rep.reidx (Rep.reidx q19 q20) q23) q30 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q18 (q20.run (q23.run
                                                                          (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q21
                                                                          (q23.run (q30.run i))) q36 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q21 q22 q23) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                                          (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q24 (q30.run i)) q37 (Rep.reidx q25 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Test
                                                                          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ 0 _ q31 q38 q32 :); have q45 := (fun (q33 : ShelfModel.Sample → ℝ) (q34 : Rep q30.stage d q33) =>
                                                                          have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q33 q39 q34 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.late._proof_1 z x d) _
                                                                          (@Transfer.Prog.models_push _ _ _ _ _ d _ q33 (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q36 (Rep.reidx q25 q30)) q34) :);
                                                                          have q42 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z)
                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                          (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d) (fun i => ⟨⟨PUnit.unit, q18 (q20.run (q23.run (q30.run i)))⟩, q21 (q23.run (q30.run i))⟩) (fun i => Slab.late
                                                                          (q24 (q30.run i)) (q33 i)) q37 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q42 :);
                                                                          have q44 := (@Transfer.Prog.fits q30.stage ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
                                                                          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × ℝ) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.shift ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => ℝ)
                                                                          (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
                                                                          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym
                                                                          (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                          (fixed Frame) Transfer.Prog.empty z.f) v) x) 0) d) (songs (Bed.late x d) v) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q18 (q20.run (q23.run (q30.run i)))⟩, q21 (q23.run
                                                                          (q30.run i))⟩, q24 (q30.run i)⟩, q31 i⟩, q33 i⟩) q40 q43 :); (Transfer.doneBase q30.stage _ q44 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                          (@Transfer.tr_std q30.stage Type ℝ) q45 :) :); (Transfer.discharge _ _ (songs x v) _ _ q29 q47 :) :); (Transfer.discharge _ _ (beds z) _ _
                                                                          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                          (@Rep.reidx q17 _ _ z.f q18 q19 q20))) q48 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q17 _ _ _ _ (@Transfer.Prog.models_push q17
                                                                          (PUnit.{1}) _ _ _ z.f _ q18 (@Transfer.Prog.models_empty q17) q19)) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 2) Frame) q52 :)
                                                                        have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q68 := (fun (q4 : Reidx q1)
                                                                          (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q66 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab
                                                                          (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                                          (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q12 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (@instZero._proof_1 z x v) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ q8 q13 q9) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                                          (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q13 q9 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ 0 _
                                                                          (fun i => 0) q56 q55 :); have q64 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q7.stage d q10) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                          (@Bed.late._proof_1 z x d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q10 (@Transfer.Prog.models_push _ _ _ _ _ x _ q8 q12 q9) q11) :);
                                                                          have q15 := (@Transfer.Prog.models_push q7.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z)
                                                                          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                                          (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.late x d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩) (fun i => Slab.late (q8 i)
                                                                          (q10 i)) q13 q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@instZero._proof_1 z (Bed.late x d) v) _ q15 :); have q58 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ℝ) (fixed ℝ) _ d _ q10 q57 q11 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q58 :); have q62 := (fun
                                                                          (q60 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q60))) (q5 (q7.run q60)) (q8 q60) (q10 q60) :); have q63 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _
                                                                          (late 0 d) _ _ q16 q59) q62 :); (Transfer.doneBase q7.stage _ q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7.stage Type ℝ) q64 :) :);
                                                                          (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q66 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                          (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q70 :)
                                                                        exact Transfer.doneClose _ _ q72); clear x v t price_late h d hd; intro capture v x d); simp,
    gross_late ω h hd,gross_late ω (good_zero h.ready v) hd]
  ring

set_option maxHeartbeats 4000000 in
theorem tiny (h : t.Good) (k : u.Good) {d} (hd : z.G.Tiny d) (l : 0 ≤ d)
    (q : (Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
      (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) × ℝ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) ≤ Test.shift
      (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
      (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (fun ρ => ℝ) (fixed ℝ)
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))
      (delta% ρ.2).A) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option
      (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (songs x v) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t) u) d))) : t.price ω ≤ u.price ω := by
  have a := (h.record ω).stitch (k.record ω)
    (h.ready.sound.step ω (cold z) hd.mod) (by
      (suffices qqq0 : ∀ {d : ℝ}, 0 ≤ d → ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym
         (Catalog.tokens capture.C))} {t u : Test (Clock.ports capture.K v) x.A}, t ≤ Test.shift u d → ∀ (w : Oracle.World), Window capture x.c w → (fun w => Db.fare (capture.reader.table w) v (Slab.play x t)) w ≤ (fun w => Db.fare
         (capture.reader.table w) v (Slab.play x u)) w + (fun w => Db.fare (capture.reader.table w) none (Tape.step x.c d)) w from (by
          set_option backward.isDefEq.respectTransparency false in
          let qq4 := fixed ℝ
          let qq69 := Reel.step (Bed.stage x) (cold z) d
          let qq70 := Reel.reader qq69
          have qq79 := @Reel.reader._proof_1 z (Bed.stage x) (cold z) qq69
          have qq111 := fun (qq1 : ShelfModel.Stage) => have qq5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 ℝ 0) :); have qq109 := (fun
            (qq2 : ShelfModel.Sample → ℝ) (qq3 : Rep qq1 d qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ d _ qq2 qq5 qq3 :); have qq7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq6 :);
            have qq108 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), 0 ≤ qq2 (qq8.run i)) => have qq106 := (fun (qq10 : ShelfModel.Sample → Frame) (qq11 : Rep qq8.stage z.f qq10) => have qq104 := (fun (qq12 : Reidx qq8.stage)
            (qq13 : (i : ShelfModel.Sample) → Option (qq10 (qq12.run i)).K.V) (qq14 : Rep qq12.stage v qq13) => have qq102 := (fun (qq15 : Reidx qq12.stage) (qq16 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq10 (qq12.run
            (qq15.run i))).C))) (qq17 : Rep qq15.stage x qq16) => have qq18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq10 (qq12.run (qq15.run i))) (@Transfer.Prog.models_empty qq15.stage) (Rep.reidx
            (Rep.reidx qq11 qq12) qq15) :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq13 (qq15.run i)) qq18 (@Rep.reidx _ _ _ v qq13 qq14 qq15) :);
            have qq20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ qq16 qq19 qq17 :); have qq21 := (Transfer.Prog.rep_readType _ (fun ρ => Test
            (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq20 :); have qq39 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq8) qq12) qq15 :); have qq100 := (fun (qq22 : Reidx qq15.stage) (qq23 : (i : ShelfModel.Sample) → Test (Clock.ports (qq10
            (qq12.run (qq15.run (qq22.run i)))).K (qq13 (qq15.run (qq22.run i)))) (qq16 (qq22.run i)).A) (qq24 : Rep qq22.stage t qq23) => have qq25 := (Rep.reidx (Rep.reidx (Rep.reidx qq11 qq12) qq15) qq22 :);
            have qq26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq10 (qq12.run (qq15.run (qq22.run i)))) (@Transfer.Prog.models_empty qq22.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _
            (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq13 (qq15.run (qq22.run i))) qq26 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v qq13 qq14 qq15) qq22) :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
            (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => qq16 (qq22.run i)) qq27 (Rep.reidx qq17 qq22) :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq28 :); have qq99 := (fun
            (qq30 : Reidx qq22.stage) (qq31 : (i : ShelfModel.Sample) → Test (Clock.ports (qq10 (qq12.run (qq15.run (qq22.run (qq30.run i))))).K (qq13 (qq15.run (qq22.run (qq30.run i))))) (qq16 (qq22.run (qq30.run i))).A)
            (qq32 : Rep qq30.stage u qq31) => have qq33 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq10 (qq12.run (qq15.run (qq22.run (qq30.run i))))) (@Transfer.Prog.models_empty qq30.stage)
            (Rep.reidx qq25 qq30) :); have qq34 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v qq13 qq14 qq15) qq22) qq30 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq13
            (qq15.run (qq22.run (qq30.run i)))) qq33 qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => qq16 (qq22.run (qq30.run i))) qq35 (@Rep.reidx _ _ _ x _
            (Rep.reidx qq17 qq22) qq30) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ (fun i => qq23 (qq30.run i)) qq36 (@Rep.reidx _ _ _ t qq23 qq24 qq30) :);
            have qq38 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ u _ qq31 qq37 qq32 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ d _ (fun i => qq2 (qq8.run
            (qq12.run (qq15.run (qq22.run (qq30.run i)))))) qq38 (Rep.reidx (Rep.reidx qq39 qq22) qq30) :); have qq41 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.1.2 ≤ Test.shift ρ.1.2 ρ.2) _ _ qq40 :); have qq98 := (fun
            (qq42 : Reidx qq30.stage) (qq43 : ∀ (i : ShelfModel.Sample), qq23 (qq30.run (qq42.run i)) ≤ Test.shift (qq31 (qq42.run i)) (qq2 (qq8.run (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run i)))))))) =>
            have qq92 : (∀ (qq44 : Obj.El Oracle.Worlds), ∀ (qq45 : Reidx qq42.stage), ∀ (qq46 : ShelfModel.Sample → Oracle.World), (Rep qq45.stage qq44 qq46) → @Transfer.Tr qq45.stage (window (Bed.stage x) qq44 → Transfer.Prog.readProp
              ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) qq4 (Transfer.Prog.push Unit (fun ρ => ℝ) qq4 Transfer.Prog.empty (ieval (Reel.reader (play t)) qq44)) (ieval
              (Reel.reader (play u)) qq44 + ieval qq70 qq44))) (fun (i : ShelfModel.Sample) => (@Window (@Sigma.snd (PUnit.{1}) (fun x => Frame) (@Sigma.fst ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C)))
              (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run
              (qq30.run (qq42.run (qq45.run i))))).c⟩, qq46 i⟩)))) (@Sigma.snd ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
              (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c⟩, qq46 i⟩))) (@Sigma.snd
              ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run (qq30.run
              (qq42.run (qq45.run i))))).c⟩, qq46 i⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run
              (qq45.run i))))))).reader.table (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq23 (qq30.run (qq42.run (qq45.run i)))))⟩, Db.fare
              ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i)))))
              (qq31 (qq42.run (qq45.run i)))) + Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) none (Tape.step (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c (qq2 (qq8.run
              (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))))))⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table
              (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq23 (qq30.run (qq42.run (qq45.run i)))))⟩, Db.fare ((qq10 (qq12.run (qq15.run
              (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq31 (qq42.run
              (qq45.run i)))) + Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) none (Tape.step (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c (qq2 (qq8.run (qq12.run
              (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))))))⟩)))) := (fun (qq44 : Obj.El Oracle.Worlds) (qq45 : Reidx qq42.stage) (qq46 : ShelfModel.Sample → Oracle.World) (qq47 : Rep qq45.stage qq44 qq46) =>
            have qq48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))) (@Transfer.Prog.models_empty qq45.stage)
            (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq25 qq30) qq42) qq45) :); have qq49 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (Rep.reidx qq17 qq22) qq30) qq42) qq45 :);
            have qq50 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ (fun i => qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) qq48 qq49 :);
            have qq51 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ qq50 :); have qq52 := (@Transfer.Prog.models_push qq45.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))⟩) (fun i => (qq16 (qq22.run
            (qq30.run (qq42.run (qq45.run i))))).c) qq48 qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ qq44 _ qq46 qq52 qq47 :); have qq54 := (Transfer.Prog.tr_readProp _ (fun ρ =>
            Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ qq53 :); have qq55 := (@ieval._proof_1 Oracle.Worlds qq4 (Reel.reader (play t)) qq44 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => qq13 (qq15.run
            (qq22.run (qq30.run (qq42.run (qq45.run i)))))) qq48 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ qq34 qq42) qq45) :); have qq57 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
            (beds z) _ x _ (fun i => qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) qq56 qq49 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ (fun i => qq23 (qq30.run
            (qq42.run (qq45.run i)))) qq57 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t qq23 qq24 qq30) qq42) qq45) :); have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@play._proof_1 z x v t) _ qq58 :);
            have qq60 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) qq52 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ qq34 qq42) qq45) :);
            have qq61 := (@Transfer.Prog.models_push qq45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x) v)
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) v) (play t) (fun i => ⟨⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run
            (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c⟩, qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))⟩) (fun i => Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i)))))
            (qq23 (qq30.run (qq42.run (qq45.run i))))) qq60 qq59 :); have qq62 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z (Bed.stage x) v (play t)) _ qq61 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty qq45.stage) (@Transfer.tr_std qq45.stage Type Oracle.World) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ qq4 _ (fun i => ℝ) qq63 (@Transfer.tr_std qq45.stage Type ℝ) :); have qq65 := (@Transfer.Prog.models_push qq45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
            (Arr Oracle.Worlds qq4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) qq4)
            (Reel.reader (play t)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table w) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run
            (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq23 (qq30.run (qq42.run (qq45.run i)))))) qq64 qq62 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.1.2) Oracle.Worlds _ qq44 _ qq46 qq65 qq47 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (ieval (Reel.reader (play t)) qq44) _ (fun i => Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run
            (qq45.run i))))))).reader.table (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq23 (qq30.run (qq42.run (qq45.run i))))))
            (@Transfer.Prog.models_empty qq45.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq55 _ qq66) :); let qq68 := (ieval (Reel.reader (play u)) qq44 :); let qq71 := (ieval qq70 qq44 :); have qq72 := (@ieval._proof_1 Oracle.Worlds qq4
            (Reel.reader (play u)) qq44 :); have qq73 := (Transfer.Prog.rep_read _ _ _ _ _ (@play._proof_1 z x v u) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ _ qq57 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u qq31 qq32 qq42) qq45)) :);
            have qq74 := (@Transfer.Prog.models_push qq45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x) v)
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) v) (play u) (fun i => ⟨⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run
            (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c⟩, qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))⟩) (fun i => Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i)))))
            (qq31 (qq42.run (qq45.run i)))) qq60 qq73 :); have qq75 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z (Bed.stage x) v (play u)) _ qq74 :); have qq76 := (@Transfer.Prog.models_push qq45.stage
            ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds qq4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
            (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) qq4) (Reel.reader (play u)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run
            (qq45.run i))))))).reader.table w) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq31 (qq42.run (qq45.run i))))) qq64 qq75 :);
            have qq77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ qq44 _ qq46 qq76 qq47 :); have qq78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq68 _ (fun i => Db.fare ((qq10 (qq12.run (qq15.run (qq22.run
            (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq31 (qq42.run (qq45.run i)))))
            (@Transfer.Prog.models_empty qq45.stage) (Transfer.Prog.rep_read _ _ _ _ _ qq72 _ qq77) :); have qq80 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ qq48 :); have qq81 := (@Transfer.Prog.models_push qq45.stage
            ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) (cold z) (fun i => ⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run
            (qq30.run (qq42.run (qq45.run i))))).c⟩) (fun i => none) qq52 qq80 :); have qq82 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z (Bed.stage x) (cold z) d) _ (@Transfer.Prog.models_push _ _ _ qq4 _ d _ _
            (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq48 qq80) qq51) (@Rep.reidx _ qq4 _ d _ (@Rep.reidx _ qq4 _ d _ (Rep.reidx (Rep.reidx qq39 qq22) qq30) qq42) qq45)) :);
            have qq83 := (@Transfer.Prog.models_push qq45.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes (Bed.stage x)
            (cold z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Bed.stage x)) (cold z)) qq69 (fun i => ⟨⟨⟨PUnit.unit, qq10 (qq12.run (qq15.run (qq22.run (qq30.run
            (qq42.run (qq45.run i))))))⟩, (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c⟩, none⟩) (fun i => Tape.step (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c (qq2 (qq8.run (qq12.run (qq15.run (qq22.run (qq30.run
            (qq42.run (qq45.run i))))))))) qq81 qq82 :); have qq84 := (@Transfer.Prog.models_push qq45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds qq4) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
            (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) qq4) qq70 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((qq10
            (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table w) none (Tape.step (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c (qq2 (qq8.run (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run
            (qq45.run i)))))))))) qq64 (Transfer.Prog.rep_read _ _ _ _ _ qq79 _ qq83) :); have qq85 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ qq44 _ qq46 qq84 qq47 :); have qq86 := (Transfer.Prog.rep_read _ _ _ _ _
            (@ieval._proof_1 Oracle.Worlds qq4 qq70 qq44) _ qq85 :); have qq87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ qq71 _ (fun i => Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run
            (qq45.run i))))))).reader.table (qq46 i)) none (Tape.step (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c (qq2 (qq8.run (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))))))) qq78 qq86 :);
            have qq88 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd qq68 qq71) _ qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) qq4 _ (qq68 + qq71) _ (fun i => Db.fare ((qq10 (qq12.run (qq15.run
            (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) (qq13 (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))) (qq31 (qq42.run
            (qq45.run i)))) + Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i))))))).reader.table (qq46 i)) none (Tape.step (qq16 (qq22.run (qq30.run (qq42.run (qq45.run i))))).c (qq2 (qq8.run (qq12.run
            (qq15.run (qq22.run (qq30.run (qq42.run (qq45.run i)))))))))) qq67 qq88 :); have qq90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq89 :); (Transfer.tr_arrow (window (Bed.stage x) qq44) _ _ _ qq54 qq90 :) :);
            have qq93 := (@Transfer.tr_all qq42.stage Oracle.Worlds (fun i => Oracle.World) (fun w => window (Bed.stage x) w → ieval (Reel.reader (play t)) w ≤ ieval (Reel.reader (play u)) w + ieval qq70 w) (fun i w => Window (qq10
            (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run i)))))) (qq16 (qq22.run (qq30.run (qq42.run i)))).c w → Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run i)))))).reader.table w) (qq13 (qq15.run (qq22.run
            (qq30.run (qq42.run i))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run i)))) (qq23 (qq30.run (qq42.run i)))) ≤ Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run i)))))).reader.table w) (qq13 (qq15.run (qq22.run
            (qq30.run (qq42.run i))))) (Slab.play (qq16 (qq22.run (qq30.run (qq42.run i)))) (qq31 (qq42.run i))) + Db.fare ((qq10 (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run i)))))).reader.table w) none (Tape.step (qq16 (qq22.run
            (qq30.run (qq42.run i)))).c (qq2 (qq8.run (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run i))))))))) (@Transfer.tr_std qq42.stage Type Oracle.World) qq92 :); have qq96 := (fun (qq94 : ShelfModel.Sample) => have qq95 := (qq9
            (qq12.run (qq15.run (qq22.run (qq30.run (qq42.run qq94))))) :); (qqq0 qq95 _ (qq43 qq94) :) :); (Transfer.doneBase qq42.stage _ (Transfer.finish _ _ qq93 qq96) :) :); (Transfer.dischargeProof _ _ _ q _ qq41 qq98 :) :);
            (Transfer.discharge _ _ (songs x v) _ _ qq29 qq99 :) :); (Transfer.discharge _ _ (songs x v) _ _ qq21 qq100 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f qq10 qq11 qq12))) qq102 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ qq10 (@Transfer.Prog.models_empty _) qq11)) qq104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq8.stage (Type 2) Frame) qq106 :) :); (Transfer.dischargeProof _ _ _ l _ qq7 qq108 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℝ) qq109 :)
          exact Transfer.doneClose _ _ qq111); clear x v t u tiny h k d hd l q; intro d l capture v x t u q)
      intro w hw
      apply hw.db.merge
      apply (give _ d).down
      rw [Slab.scene_play, Slab.scene_play,Test.add_shift,Test.pull_shift]
      exact add_le_add (Test.le_shift _ l) (Test.pull_mono q _))
  rw [show z.G.res d = 0 from by (set_option backward.isDefEq.respectTransparency false in
                                  have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
                                  let qq5 := Scale.v z.G
                                  let qq6 := Tropic.Step.one qq4
                                  have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 qq6 d) (Iff.refl (¬Grow qq5 1 d)) hd
                                  let qq8 := Scale.R.val (Scale.res z.G d)
                                  let qq9 := @HSub.hSub (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) (Obj.El (fixed ℝ)) _ qq8 (@Scale.R.val z.G 0)
                                  let qq10 : (Tropic.Basis qq4) := { base := 9, env := Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => d - qq8) (Tropic.fork qq4 1 (fun h => qq6) fun h => qq9)) (Tropic.fork qq4 3 (fun h => qq8)
                                    (Tropic.fork qq4 4 (fun h => d) fun h => Tropic.Step.zero qq4)) }
                                  have qq13 := fun (qq2 : ¬Tropic.Cmp qq4 qq5 d qq6) => have qq11 := (Tropic.Mag.strong _ _ qq5 _ _ _ (Tropic.spot_intro qq4 qq10 1 qq6 9 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) qq2
                                    (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq12 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 4 d 9 rfl rfl) _ _ (@Tropic.spot_intro qq4 _ 1 qq6 9 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) hd)
                                    (Tropic.Step.cmp_z _ _ _ _ qq2) _ qq11 (@Tropic.checked qq4 qq10 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ qq12 :)
                                  have qq14 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G d) (Classical.byContradiction qq13)
                                  have qq15 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 qq6 (d - qq8)) (@Iff.refl _) qq14
                                  let qq17 := Tropic.Step.two qq4
                                  have qq32 := Tropic.Lin.ofZero _ _ false qq9 _ (@Tropic.Lin.rzNeg qq4 qq10 _ (@Tropic.Lin.radd qq4 qq10 qq9 _ (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) _ _
                                    (@Tropic.spot_intro qq4 qq10 5 _ 9 rfl rfl) qq8 _ (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) (@Tropic.Op.subRow qq4 qq8 _)))
                                  have qq33 := Tropic.spot_intro qq4 qq10 5 (Tropic.Step.zero qq4) 9 rfl rfl
                                  have qq34 := Tropic.Lin.ofGood _ _ false qq9 false _ _ qq33 rfl
                                  have qq50 := fun (qq1 : ¬Scale.res z.G d = 0) => have qq21 := (fun (qq20 : Tropic.Good qq4 false false qq8) => qq1 (@Iff.mpr _ _ (@RTrop.eq _ _ _) qq20) :); have qq24 := (fun
                                    (qq22 : ¬Tropic.Cmp qq4 qq5 qq6 qq9) => @Iff.mp _ (¬¬Grow qq5 1 qq9) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) (@Iff.mpr _ _ (@Iff.refl _) qq21)) (@Iff.mpr _ _ (@Iff.refl _) qq22) :);
                                    have qq25 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 1 qq6 9 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) (Classical.byContradiction qq24) (Tropic.Step.cmp_z _ _ _ _ qq7)
                                    (Tropic.Mag.rootMark qq4 qq5) :); have qq26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq24) (Tropic.Step.cmp_z _ _ _ _ qq7) :); have qq38 := (fun (qq31 : ¬Tropic.Cmp qq4 qq17 qq9 qq8) =>
                                    have qq35 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) qq31 :); have qq36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 5)) qq34 (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 9 3))) qq35 :); (Tropic.Lin.finish qq4 qq10 false qq9 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))))) (Tropic.Lin.plus _ _ _ _ _ qq32 _ qq36) 0 (@Tropic.checked qq4 qq10 _ 9 rfl rfl) qq26 :) :); have qq39 := (Tropic.Mag.weak _ _ _ _ _ _
                                    (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) (Classical.byContradiction qq38) qq26 (Tropic.Mag.rootMark qq4 qq17) :); have qq41 := (fun
                                    (qq18 : Tropic.Cmp qq4 qq17 qq8 d) => have qq29 := (fun (qq19 : Tropic.Cmp qq4 qq17 qq9 d) => have qq27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) _ _
                                    (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) qq19 qq26 (Tropic.Mag.twoMark qq4 qq5) :); have qq28 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) _ _
                                    (Tropic.spot_intro qq4 qq10 1 qq6 9 rfl rfl) qq7 (Tropic.Step.cmp_link _ _ _ _ qq18 qq21) _ (Tropic.Mag.plus _ _ _ _ qq25 _ qq27) (@Tropic.checked qq4 qq10 _ 9 rfl rfl) :);
                                    (Tropic.Mag.finish _ _ qq28 :) :); have qq30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) qq18 qq21
                                    (Tropic.Mag.rootMark qq4 qq17) :); have qq40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) qq29
                                    (Tropic.Step.cmp_link _ _ _ _ qq18 qq21) _ (Tropic.Mag.plus _ _ _ _ qq30 _ qq39) (@Tropic.checked qq4 qq10 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ qq40 :) :);
                                    have qq42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) qq41 :); have qq47 := (fun (qq16 : ¬Tropic.Cmp qq4 qq17 qq8 (d - qq8)) =>
                                    have qq43 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro qq4 qq10 0 (d - qq8) 9 rfl rfl) qq16 :); have qq44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) qq42
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) qq43 :); have qq45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq4 qq10 _ qq8 _ (@Tropic.Lin.radd qq4 qq10 _ _
                                    (@Tropic.spot_intro qq4 qq10 0 _ 9 rfl rfl) qq8 _ (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) d _ (Tropic.spot_intro qq4 qq10 4 d 9 rfl rfl) (@Tropic.Op.subRow qq4 d qq8))) _ qq44 :);
                                    (Tropic.Lin.finish qq4 qq10 false qq8 false (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 9 0))))) qq45 0 (@Tropic.checked qq4 qq10 _ 9 rfl rfl) qq21 :) :); have qq48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction qq47) qq21 :);
                                    have qq49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9 rfl rfl) qq15 qq48 _ (@Tropic.Mag.plus qq4 qq10 qq5 _ qq25 _
                                    (@Tropic.Mag.plus qq4 qq10 qq5 _ (@Tropic.Mag.weak qq4 qq10 qq5 qq17 qq8 _ (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) _ _ (Tropic.spot_intro qq4 qq10 0 (d - qq8) 9 rfl rfl)
                                    (Classical.byContradiction qq47) qq21 (Tropic.Mag.twoMark qq4 qq5)) _ (@Tropic.Mag.weak qq4 qq10 qq5 qq17 qq9 _ (Tropic.spot_intro qq4 qq10 2 qq9 9 rfl rfl) qq8 _
                                    (Tropic.spot_intro qq4 qq10 3 qq8 9 rfl rfl) (Classical.byContradiction qq38) qq26 (Tropic.Mag.twoMark qq4 qq5)))) (@Tropic.checked qq4 qq10 _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ qq49 :)
                                  exact Classical.byContradiction qq50),zero_mul,add_zero] at a
  exact sub_le_sub a le_rfl
