-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Fare
public import OAI.NumberTheory.EllipticRank.FQ.Qualified
public import OAI.NumberTheory.EllipticRank.Inv.API.Clamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} {c d : Stage z} {v : Mode z} (ω : Oracle.Eye)

theorem Stage.Sound.pure_all (h : c.Sound) :
    (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => SlotList.All (delta% ρ.2).toSlotList (Catalog.Slot.All (Inv.Palette.Good (delta% (delta% ρ.1).2).toPalette)))
       (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c)) := by
  (suffices q0 : ∀ (capture : Frame) {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, (∀ (i : c.I), ∃ t, Inv.Palette.Good capture.toPalette t ∧ c.slot i = Catalog.Slot.key t) → SlotList.All c.toSlotList (Catalog.Slot.All
     (Inv.Palette.Good capture.toPalette)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
        (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∀ (i : ρ.2.I), ∃ t, Inv.Palette.Good ρ.1.2.toPalette t ∧ ρ.2.slot i = Catalog.Slot.key t) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample) (i_1 : (q5 (q10.run i)).I), ∃ t, Inv.Palette.Good (q2
        (q4.run (q10.run i))).toPalette t ∧ (q5 (q10.run i)).slot i_1 = Catalog.Slot.key t) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q5 (q10.run i)) q12
        (@Rep.reidx _ _ _ c q5 q6 q10) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.toSlotList (Catalog.Slot.All (Inv.Palette.Good ρ.1.2.toPalette))) _ _ q13 :); have q16 := (Transfer.finish _ _ q14 (fun
        (q15 : ShelfModel.Sample) => q0 _ (q11 q15)) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.dischargeProof _ _ _ (pure h) _ q9 q17 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
      exact Transfer.doneClose _ _ q22); clear c pure_all h; intro capture c p)
  intro i; obtain ⟨t,g,e⟩ := p i; rw [e]; exact g

namespace Reel
variable {x : Reel c v} {y : Reel d v}

set_option maxHeartbeats 4000000 in
def prod (x : Reel c v) (y : Reel d v) : Reel (c.prod d) v := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Ctx
  (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) × Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) × Tape (delta% (delta% ρ.1).2)
  (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Tape (Ctx.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))
  (Clock.ports (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Tape.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) × Tape
  (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (tapes d v) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Ctx (Catalog.Sym
  (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (tapes c v) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (contexts z)
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) d) x) y) (tapes (Stage.prod c d) v) (by
                                                                  (set_option backward.isDefEq.respectTransparency false in
                                                                   let q7 := contexts z
                                                                   let q38 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                                                                   have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q49 := (fun (q4 : Reidx q1)
                                                                     (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q47 := (fun (q8 : Reidx q4.stage)
                                                                     (q9 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q8.run i))).K.V) (q10 : Rep q8.stage v q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                                     (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                                                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ c q5 q6 q8) :);
                                                                     have q13 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2
                                                                     (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q13 :); have q46 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Tape (q5 (q8.run (q15.run i))) (Clock.ports (q2 (q4.run
                                                                     (q8.run (q15.run i)))).K (q9 (q15.run i)))) (q17 : Rep q15.stage x q16) => have q44 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym
                                                                     (Catalog.tokens (q2 (q4.run (q8.run (q15.run (q18.run i))))).C))) (q20 : Rep q18.stage d q19) => have q21 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                     (Rep.reidx q3 q4) q8) q15) q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q18.run i)))))
                                                                     (@Transfer.Prog.models_empty q18.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ q19 q22 q20 :);
                                                                     have q24 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q9 (q15.run (q18.run i))) q23 (@Rep.reidx _ _ _ v _
                                                                     (@Rep.reidx _ _ _ v q9 q10 q15) q18) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q24 :); have q43 := (fun
                                                                     (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Tape (q19 (q26.run i)) (Clock.ports (q2 (q4.run (q8.run (q15.run (q18.run (q26.run i)))))).K (q9 (q15.run (q18.run
                                                                     (q26.run i)))))) (q28 : Rep q26.stage y q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run
                                                                     (q18.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ q21 q26) :); have q30 := (Rep.reidx (@Rep.reidx _ _ _ v _
                                                                     (@Rep.reidx _ _ _ v q9 q10 q15) q18) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q9 (q15.run (q18.run
                                                                     (q26.run i)))) q29 q30 :); have q32 := (Rep.reidx (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q15) q18) q26 :);
                                                                     have q33 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ c _ (fun i => q5 (q8.run (q15.run (q18.run (q26.run i))))) q31 q32 :);
                                                                     have q34 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q7 _ d _ (fun i => q19 (q26.run i)) q33
                                                                     (@Rep.reidx _ q7 _ d q19 q20 q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) _ x _ (fun i => q16
                                                                     (q18.run (q26.run i))) q34 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q16 q17 q18) q26) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2
                                                                     (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) _ y _ q27 q35 q28 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _
                                                                     (@Transfer.Prog.models_push _ _ _ q7 _ d _ _ (@Transfer.Prog.models_push _ _ _ q7 _ c _ _ q29 q32) (@Rep.reidx _ q7 _ d q19 q20 q26)) :);
                                                                     have q39 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 q38 (Stage.prod c d) (fun i =>
                                                                     ⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q18.run (q26.run i)))))⟩) (fun i => Ctx.prod (q5 (q8.run (q15.run (q18.run (q26.run i))))) (q19 (q26.run i))) q29 q37 :);
                                                                     have q40 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q9 (q15.run (q18.run (q26.run i)))) q39 q30 :);
                                                                     have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q40 :); have q42 := (@Transfer.Prog.fits q26.stage
                                                                     ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym
                                                                     (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape
                                                                     (Ctx.prod ρ.1.1.1.2 ρ.1.1.2) (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2)) (fun ρ => Tape.prod ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                     ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2
                                                                     (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) (Transfer.Prog.push
                                                                     ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
                                                                     Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
                                                                     (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx
                                                                     (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q38 v) c) d) x) y) (tapes (Stage.prod c d) v)
                                                                     (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q8.run (q15.run (q18.run (q26.run i)))))⟩, q9 (q15.run (q18.run (q26.run i)))⟩, q5 (q8.run (q15.run (q18.run (q26.run i))))⟩, q19
                                                                     (q26.run i)⟩, q16 (q18.run (q26.run i))⟩, q27 i⟩) q36 q41 :); (Transfer.doneBase q26.stage _ q42 :) :); (Transfer.discharge _ _ (tapes d v) _ _ q25 q43 :) :);
                                                                     (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                     (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q8) q15))) q44 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q14 q46 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                                     (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q47 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                                                     (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q51 :)
                                                                   exact Transfer.doneClose _ _ q53))

theorem Clamp.mono {a b} (h : x.Clamp a) (l : a ≤ b) : x.Clamp b := by
  (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))} {x : Tape c (Clock.ports capture.K v)} {a : ℝ}, Block.Clamp (Tape.block x) a → ∀ {b : ℝ}, a ≤ b → Block.Clamp
     (Tape.block x) b from (by
      set_option backward.isDefEq.respectTransparency false in
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
        (q6 : Rep q4.stage v q5) => have q51 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage c q8) => have q10 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q8 q10 q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q12 :); have q50 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Tape (q8 (q14.run i)) (Clock.ports (q2 (q4.run (q7.run
        (q14.run i)))).K (q5 (q7.run (q14.run i))))) (q16 : Rep q14.stage x q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run i))) q19
        (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q8 (q14.run i)) q20 (Rep.reidx q9 q14) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) _ x _ q15 q21 q16 :); have q48 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q14.stage a q17) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q17 q22 q18 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q23 :); have q47 := (fun (q25 : Reidx q14.stage)
        (q26 : ∀ (i : ShelfModel.Sample), Block.Clamp (Tape.block (q15 (q25.run i))) (q17 (q25.run i))) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q17 (q25.run i))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q18 q25) :); have q45 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q25.stage b q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ q27 q29 q28 :);
        have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q44 := (fun (q32 : Reidx q25.stage) (q33 : ∀ (i : ShelfModel.Sample), q17 (q25.run (q32.run i)) ≤ q27 (q32.run i)) => have q34 := (Rep.reidx
        (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) q25) q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run (q25.run
        (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q25) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q25.run (q32.run i))))) q35 q34 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q8
        (q14.run (q25.run (q32.run i)))) q36 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (Rep.reidx q9 q14) q25) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) _ x _ (fun i =>
        q15 (q25.run (q32.run i))) q37 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q15 q16 q25) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ (fun i => q27 (q32.run i)) q38 (Rep.reidx q28 q32) :);
        have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q39 :); have q42 := (fun (q41 : ShelfModel.Sample) => q0 _ (q26 (q32.run q41)) (q33 q41) :); (Transfer.doneBase q32.stage _ (Transfer.finish
        (Clamp x b) _ q40 q42) :) :); (Transfer.dischargeProof _ _ _ l _ q31 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q45 :) :); (Transfer.dischargeProof _ _ _ h _ q24 q47 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℝ) q48 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q13 q50 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q51 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q55 :)
      exact Transfer.doneClose _ _ q57); clear c v x mono a b h l; intro capture v c x a h b l)
  exact ⟨fun i => (h.1 i).trans l,h.bounded.mono l⟩

theorem Good.clamp_M (h : x.Good) : x.Clamp z.M :=
  let ⟨_,_,e⟩ := h.clamp
  e.mono (by (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1 qi2
              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
              let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
              let q4 := Input.Gbig z
              let q5 := Tropic.Step.one q3
              have q6 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.G) q4 q5) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
              have q9 := fun (q7 : Tropic.Good q3 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q7)
              have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 3 (Tropic.Op.sub q3 qi1 (Input.M z)) 11 rfl rfl
              have q12 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 4 (Input.M z) 11 rfl rfl
              have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 2 qi1 11 rfl rfl
              have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow q3 qi1 (Input.M z))
              have q15 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 5 _ 11 rfl rfl) _ _ q12 _ _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Op.subRow q3 q4 (Input.M z))
              have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
              have q22 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Input.M z))) (Tropic.Op.leSub q3 q4 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
              have q23 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 5 (Tropic.Op.sub q3 q4 (Input.M z)) 11 rfl rfl
              have q27 := fun (q25 : Tropic.Good q3 true true q4) => have q26 := (Tropic.Step.sign_zero q3 q4 (@And.left _ _ (@Input.g_size z)) q25 :); (Tropic.Step.cmp_z _ _ _ _ q6 q26 :)
              have q32 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 0 q5 11 rfl rfl
              have q35 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) 1 q4 11 rfl rfl
              have q36 := Tropic.checked q3 ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z))
                (Tropic.fork q3 4 (fun h => Input.M z) fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 1)))))) 11 rfl rfl
              have q38 := fun (q1 : ¬qi1 ≤ Input.M z) => have q20 := (fun (q18 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 qi1 (Input.M z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 qi1 _) (@Tropic.Step.sign_cover q3 _ q18)) :);
                have q21 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q11 (Classical.byContradiction q20) :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 3)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
                (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q23 q22) :); have q29 := (fun (q10 : ¬Tropic.Promo q3 true q4 qi1) => have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q3 _ q4 _ qi1 _ q13 q10) :); (Tropic.Lin.finish q3
                ({ base := 11, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q5) (Tropic.fork q3 1 (fun h => q4) fun h => qi1)) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 qi1 (Input.M z)) (Tropic.fork q3 4 (fun h => Input.M z)
                fun h => Tropic.Op.sub q3 q4 (Input.M z))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
                (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q24) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) q27 :) :); have q30 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29) :);
                have q31 := (Tropic.Step.cmp_link _ (Tropic.Step.two q3) _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q6) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q32 qi2 q31 (Tropic.Mag.rootMark q3 (Scale.v z.G)) :);
                have q34 := (Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q3 _ _ _ q4 _ (@Tropic.spot_intro q3 _ 1 q4 11 rfl rfl) qi1 _ q13 q30 (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.twoMark q3 _)) :);
                have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q35 q6 q9 _ q34 q36 :); (Tropic.Mag.finish _ _ q37 :)
              exact Classical.byContradiction q38))

set_option maxHeartbeats 4000000 in
theorem Good.prod (h : x.Good) (k : y.Good) : (x.prod y).Good := by
  refine ⟨h.sound.prod k.sound, ?_, ?_⟩
  · (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))} {x : Tape c (Clock.ports capture.K v)}, Qualified (admits capture.book v) x.t → ∀ {d : Ctx (Catalog.Sym
       (Catalog.tokens capture.C))} {y : Tape d (Clock.ports capture.K v)}, Qualified (admits capture.book v) y.t → Qualified (admits capture.book v) (Tape.prod x y).t from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := modes z
        let q11 := contexts z
        have q102 := fun (q52 : ShelfModel.Stage) => have q100 := (fun (q53 : ShelfModel.Sample → Frame) (q54 : Rep q52 z.f q53) => have q98 := (fun (q55 : Reidx q52) (q56 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q53
          (q55.run i)).C))) (q57 : Rep q55.stage c q56) => have q96 := (fun (q58 : Reidx q55.stage) (q59 : (i : ShelfModel.Sample) → Option (q53 (q55.run (q58.run i))).K.V) (q60 : Rep q58.stage v q59) =>
          have q61 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q53 (q55.run (q58.run i))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx (Rep.reidx q54 q55) q58) :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ c _ (fun i => q56 (q58.run i)) q61 (@Rep.reidx _ q11 _ c q56 q57 q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.1.2.K.V) q7 _ v _ q59 q62 q60 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q63 :); have q95 := (fun (q65 : Reidx q58.stage) (q66 : (i : ShelfModel.Sample) → Tape (q56
          (q58.run (q65.run i))) (Clock.ports (q53 (q55.run (q58.run (q65.run i)))).K (q59 (q65.run i)))) (q67 : Rep q65.stage x q66) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q54 q55) q58) q65 :); have q93 := (fun
          (q68 : Reidx q65.stage) (q69 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q53 (q55.run (q58.run (q65.run (q68.run i))))).C))) (q70 : Rep q68.stage d q69) => have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) (fixed Frame) _ z.f _ (fun i => q53 (q55.run (q58.run (q65.run (q68.run i))))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q71 q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q11 _ d _ q69 q72 q70 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q59 (q65.run (q68.run i))) q73 (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v q59 q60 q65) q68) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q74 :); have q92 := (fun (q76 : Reidx q68.stage) (q77 : (i : ShelfModel.Sample) → Tape (q69
          (q76.run i)) (Clock.ports (q53 (q55.run (q58.run (q65.run (q68.run (q76.run i)))))).K (q59 (q65.run (q68.run (q76.run i)))))) (q78 : Rep q76.stage y q77) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q53 (q55.run (q58.run (q65.run (q68.run (q76.run i)))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q71 q68) q76) :); have q80 := (Rep.reidx (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v q59 q60 q65) q68) q76 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q59 (q65.run (q68.run (q76.run i)))) q79 q80 :); have q82 := (Rep.reidx (@Rep.reidx _ q11 _ c _
          (@Rep.reidx _ q11 _ c _ (@Rep.reidx _ q11 _ c q56 q57 q58) q65) q68) q76 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ c _ (fun i => q56 (q58.run (q65.run (q68.run
          (q76.run i))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q11 _ d _ (fun i => q69 (q76.run i)) q83 (@Rep.reidx _ q11 _ d q69 q70 q76) :);
          have q85 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) _ x _ (fun i => q66 (q68.run (q76.run i))) q84 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q66 q67 q68) q76) :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) _ y _ q77 q85 q78 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _
          (@Transfer.Prog.models_push _ _ _ q11 _ d _ _ (@Transfer.Prog.models_push _ _ _ q11 _ c _ _ q79 q82) (@Rep.reidx _ q11 _ d q69 q70 q76)) :); have q88 := (@Transfer.Prog.models_push q76.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.prod c d) (fun i => ⟨PUnit.unit, q53 (q55.run (q58.run (q65.run (q68.run (q76.run i)))))⟩)
          (fun i => Ctx.prod (q56 (q58.run (q65.run (q68.run (q76.run i))))) (q69 (q76.run i))) q79 q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q59 (q65.run (q68.run
          (q76.run i)))) q88 q80 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q89 :); have q91 := (@Transfer.Prog.fits q76.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) × Tape ρ.1.2
          (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape (Ctx.prod ρ.1.1.1.2 ρ.1.1.2) (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2)) (fun ρ => Tape.prod ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape ρ.1.2
          (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))
          (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.1.2.C))) q11 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) d) x) y) (tapes (Stage.prod c d) v) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q53 (q55.run (q58.run (q65.run (q68.run
          (q76.run i)))))⟩, q59 (q65.run (q68.run (q76.run i)))⟩, q56 (q58.run (q65.run (q68.run (q76.run i))))⟩, q69 (q76.run i)⟩, q66 (q68.run (q76.run i))⟩, q77 i⟩) q86 q90 :); (Transfer.doneBase q76.stage _ q91 :) :);
          (Transfer.discharge _ _ (tapes d v) _ _ q75 q92 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q54 q55) q58) q65))) q93 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q64 q95 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q52 _ _ z.f q53 q54 q55))) q96 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q52 _ _ _ _
          (@Transfer.Prog.models_push q52 (PUnit.{1}) _ _ _ z.f _ q53 (@Transfer.Prog.models_empty q52) q54)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 2) Frame) q100 :)
        have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q125 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q123 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage c q9) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q13 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ c _ q9 q12 q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q5 (q8.run i)) q13 (@Rep.reidx _ q7 _ v q5 q6 q8) :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q14 :); have q122 := (fun (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Tape (q9 (q16.run i)) (Clock.ports (q2 (q4.run
          (q8.run (q16.run i)))).K (q5 (q8.run (q16.run i))))) (q18 : Rep q16.stage x q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run i))))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run i))) q19 (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v q5 q6 q8) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ c _ (fun i => q9 (q16.run i)) q20 (Rep.reidx q10 q16) :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) _ x _ q17 q21 q18 :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q22 :); have q120 := (fun (q24 : Reidx q16.stage) (q25 : ∀ (i : ShelfModel.Sample), Qualified (admits (q2 (q4.run (q8.run (q16.run (q24.run i))))).book (q5 (q8.run (q16.run
          (q24.run i))))) (q17 (q24.run i)).t) => have q118 := (fun (q26 : Reidx q24.stage) (q27 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q16.run (q24.run (q26.run i)))))).C)))
          (q28 : Rep q26.stage d q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q24.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q24) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ d _ q27 q29 q28 :);
          have q31 := (Rep.reidx (@Rep.reidx _ q7 _ v _ (@Rep.reidx _ q7 _ v _ (@Rep.reidx _ q7 _ v q5 q6 q8) q16) q24) q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run
          (q24.run (q26.run i))))) q30 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q32 :); have q117 := (fun (q34 : Reidx q26.stage) (q35 : (i : ShelfModel.Sample) → Tape (q27
          (q34.run i)) (Clock.ports (q2 (q4.run (q8.run (q16.run (q24.run (q26.run (q34.run i))))))).K (q5 (q8.run (q16.run (q24.run (q26.run (q34.run i)))))))) (q36 : Rep q34.stage y q35) => have q37 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q24.run (q26.run (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q24) q26) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run (q24.run (q26.run (q34.run i)))))) q37
          (@Rep.reidx _ q7 _ v _ q31 q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ d _ (fun i => q27 (q34.run i)) q38 (@Rep.reidx _ q11 _ d q27 q28 q34) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes d v) _ y _ q35 q39 q36 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q40 :); have q115 := (fun (q42 : Reidx q34.stage) (q43 : ∀ (i : ShelfModel.Sample), Qualified (admits (q2 (q4.run (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i)))))))).book (q5
          (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i)))))))) (q35 (q42.run i)).t) => have q44 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q8) q16) q24) q26) q34) q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i))))))))
          (@Transfer.Prog.models_empty q42.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i))))))) q45 (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v _ q31 q34) q42) :); have q47 := (Rep.reidx (@Rep.reidx _ q11 _ c _ (@Rep.reidx _ q11 _ c _ (@Rep.reidx _ q11 _ c _ (Rep.reidx q10 q16) q24) q26) q34) q42 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ c _ (fun i => q9 (q16.run (q24.run (q26.run (q34.run (q42.run i)))))) q45 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q11 _ d _ (fun i => q27 (q34.run (q42.run i))) q48 (@Rep.reidx _ q11 _ d _ (@Rep.reidx _ q11 _ d q27 q28 q34) q42) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _ q49 :);
          have q51 := (@Transfer.Prog.models_push q42.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Stage.prod c d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i)))))))⟩, q5
          (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i))))))⟩) (fun i => Ctx.prod (q9 (q16.run (q24.run (q26.run (q34.run (q42.run i)))))) (q27 (q34.run (q42.run i)))) q46 q50 :); have q103 := (Rep.reidx (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q17 q18 q24) q26) q34) q42 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ c _ (fun i => q9 (q16.run (q24.run (q26.run (q34.run
          (q42.run i)))))) q46 q47 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q11 _ d _ (fun i => q27 (q34.run (q42.run i))) q104 (Rep.reidx
          (@Rep.reidx _ q11 _ d q27 q28 q34) q42) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) _ x _ (fun i => q17 (q24.run (q26.run (q34.run (q42.run i))))) q105 q103 :);
          have q107 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) _ y _ (fun i => q35 (q42.run i)) q106 (@Rep.reidx _ _ _ y q35 q36 q42) :);
          have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ q107 :); have q109 := (@Transfer.Prog.models_push q42.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes (Stage.prod c d) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Stage.prod c d)) (Reel.prod x y) (fun i => ⟨⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i)))))))⟩, q5 (q8.run (q16.run (q24.run (q26.run (q34.run (q42.run i))))))⟩, Ctx.prod (q9 (q16.run (q24.run (q26.run (q34.run (q42.run i)))))) (q27 (q34.run
          (q42.run i)))⟩) (fun i => Tape.prod (q17 (q24.run (q26.run (q34.run (q42.run i))))) (q35 (q42.run i))) q51 q108 :); have q110 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q109 :);
          have q113 := (fun (q111 : ShelfModel.Sample) => q0 _ (q25 (q26.run (q34.run (q42.run q111)))) (q43 q111) :); have q114 := (Transfer.finish (Clean (Reel.prod x y)) _ q110 q113 :); (Transfer.doneBase q42.stage _ q114 :) :);
          (Transfer.dischargeProof _ _ _ (clean k) _ q41 q115 :) :); (Transfer.discharge _ _ (tapes d v) _ _ q33 q117 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q24))) q118 :) :); (Transfer.dischargeProof _ _ _ (clean h) _ q23 q120 :) :);
          (Transfer.discharge _ _ (tapes c v) _ _ q15 q122 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q123 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q125 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q127 :)
        exact Transfer.doneClose _ _ q129); clear c d v x y prod h k; intro capture v c x a d y b); exact a.pull.add b.pull
  · obtain ⟨a,u,l⟩ := h.clamp; obtain ⟨b,t,m⟩ := k.clamp
    refine ⟨max a b, u.max t, ?_⟩
    (suffices q0 : ∀ (capture : Frame), ∀ {x16 : Option capture.K.V}, ∀ {x17 : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, ∀ {x18 : Tape x17 (Clock.ports capture.K x16)}, ∀ (x19 : ℝ), ∀ (x20 : ℝ), (@Block.Clamp (Catalog.Slot
       (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (Clock.ports capture.K x16) (Tape.block x18) (@max ℝ
       (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) x19 x20)) → ∀ {x22 : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, ∀ {x23 : Tape x22 (Clock.ports capture.K x16)}, (@Block.Clamp (Catalog.Slot
       (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (Clock.ports capture.K x16) (Tape.block x23) (@max ℝ (@SemilatticeSup.toMax ℝ instDistribLatticeOfLinearOrder.toSemilatticeSup) x19 x20)) → Block.Clamp (Tape.block
       (Tape.prod x18 x23)) (max x19 x20) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := modes z
        let q11 := contexts z
        let q21 := fixed ℝ
        have q24 := Clamp.mono l (@le_max_left (Obj.El q21) instLinearOrderHy a b)
        have q47 := Clamp.mono m (@le_max_right (Obj.El q21) instLinearOrderHy a b)
        have q119 := fun (q69 : ShelfModel.Stage) => have q117 := (fun (q70 : ShelfModel.Sample → Frame) (q71 : Rep q69 z.f q70) => have q115 := (fun (q72 : Reidx q69) (q73 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q70
          (q72.run i)).C))) (q74 : Rep q72.stage c q73) => have q113 := (fun (q75 : Reidx q72.stage) (q76 : (i : ShelfModel.Sample) → Option (q70 (q72.run (q75.run i))).K.V) (q77 : Rep q75.stage v q76) =>
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q70 (q72.run (q75.run i))) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q71 q72) q75) :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ c _ (fun i => q73 (q75.run i)) q78 (@Rep.reidx _ q11 _ c q73 q74 q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.1.2.K.V) q7 _ v _ q76 q79 q77 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q80 :); have q112 := (fun (q82 : Reidx q75.stage) (q83 : (i : ShelfModel.Sample) → Tape
          (q73 (q75.run (q82.run i))) (Clock.ports (q70 (q72.run (q75.run (q82.run i)))).K (q76 (q82.run i)))) (q84 : Rep q82.stage x q83) => have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q71 q72) q75) q82 :); have q110 := (fun
          (q85 : Reidx q82.stage) (q86 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q70 (q72.run (q75.run (q82.run (q85.run i))))).C))) (q87 : Rep q85.stage d q86) => have q89 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) (fixed Frame) _ z.f _ (fun i => q70 (q72.run (q75.run (q82.run (q85.run i))))) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q88 q85) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q11 _ d _ q86 q89 q87 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q76 (q82.run (q85.run i))) q90 (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v q76 q77 q82) q85) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q91 :); have q109 := (fun (q93 : Reidx q85.stage) (q94 : (i : ShelfModel.Sample) → Tape
          (q86 (q93.run i)) (Clock.ports (q70 (q72.run (q75.run (q82.run (q85.run (q93.run i)))))).K (q76 (q82.run (q85.run (q93.run i)))))) (q95 : Rep q93.stage y q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q70 (q72.run (q75.run (q82.run (q85.run (q93.run i)))))) (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q88 q85) q93) :); have q97 := (Rep.reidx (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v q76 q77 q82) q85) q93 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q76 (q82.run (q85.run (q93.run i)))) q96 q97 :); have q99 := (Rep.reidx (@Rep.reidx _ q11 _ c _
          (@Rep.reidx _ q11 _ c _ (@Rep.reidx _ q11 _ c q73 q74 q75) q82) q85) q93 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ c _ (fun i => q73 (q75.run (q82.run (q85.run
          (q93.run i))))) q98 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q11 _ d _ (fun i => q86 (q93.run i)) q100 (@Rep.reidx _ q11 _ d q86 q87 q93) :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) _ x _ (fun i => q83 (q85.run (q93.run i))) q101 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q83 q84 q85) q93) :);
          have q103 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) _ y _ q94 q102 q95 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _
          (@Transfer.Prog.models_push _ _ _ q11 _ d _ _ (@Transfer.Prog.models_push _ _ _ q11 _ c _ _ q96 q99) (@Rep.reidx _ q11 _ d q86 q87 q93)) :); have q105 := (@Transfer.Prog.models_push q93.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.prod c d) (fun i => ⟨PUnit.unit, q70 (q72.run (q75.run (q82.run (q85.run (q93.run i)))))⟩)
          (fun i => Ctx.prod (q73 (q75.run (q82.run (q85.run (q93.run i))))) (q86 (q93.run i))) q96 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q76 (q82.run (q85.run
          (q93.run i)))) q105 q97 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q106 :); have q108 := (@Transfer.Prog.fits q93.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) × Tape ρ.1.2
          (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape (Ctx.prod ρ.1.1.1.2 ρ.1.1.2) (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2)) (fun ρ => Tape.prod ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape ρ.1.2
          (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))
          (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.1.2.C))) q11 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) c) d) x) y) (tapes (Stage.prod c d) v) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q70 (q72.run (q75.run (q82.run (q85.run
          (q93.run i)))))⟩, q76 (q82.run (q85.run (q93.run i)))⟩, q73 (q75.run (q82.run (q85.run (q93.run i))))⟩, q86 (q93.run i)⟩, q83 (q85.run (q93.run i))⟩, q94 i⟩) q103 q107 :); (Transfer.doneBase q93.stage _ q108 :) :);
          (Transfer.discharge _ _ (tapes d v) _ _ q92 q109 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q71 q72) q75) q82))) q110 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q81 q112 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q69 _ _ z.f q70 q71 q72))) q113 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType q69 _ _ _ _
          (@Transfer.Prog.models_push q69 (PUnit.{1}) _ _ _ z.f _ q70 (@Transfer.Prog.models_empty q69) q71)) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q69 (Type 2) Frame) q117 :)
        have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q146 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q144 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage c q9) =>
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q13 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ c _ q9 q12 q10 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q5 (q8.run i)) q13 (@Rep.reidx _ q7 _ v q5 q6 q8) :);
          have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q14 :); have q143 := (fun (q16 : Reidx q8.stage) (q17 : (i : ShelfModel.Sample) → Tape (q9 (q16.run i)) (Clock.ports (q2 (q4.run
          (q8.run (q16.run i)))).K (q5 (q8.run (q16.run i))))) (q18 : Rep q16.stage x q17) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run i))))
          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run i))) q25 (@Rep.reidx _ q7 _ v _
          (@Rep.reidx _ q7 _ v q5 q6 q8) q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ c _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :);
          have q28 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) _ x _ q17 q27 q18 :); have q141 := (fun (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q16.stage a q19) =>
          have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ a _ q19 (@Transfer.Prog.models_empty q16.stage) q20 :); have q139 := (fun (q22 : ShelfModel.Sample → ℝ) (q23 : Rep q16.stage b q22) =>
          have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ b _ q22 q29 q23 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ SemilatticeSup.toMax a b) _ q30 :); have q32 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q21 _ (max a b) _ (fun i => max (q19 i) (q22 i)) q28 q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q32 :); have q138 := (fun (q34 : Reidx q16.stage)
          (q35 : ∀ (i : ShelfModel.Sample), Block.Clamp (Tape.block (q17 (q34.run i))) (max (q19 (q34.run i)) (q22 (q34.run i)))) => have q136 := (fun (q36 : Reidx q34.stage) (q37 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens
          (q2 (q4.run (q8.run (q16.run (q34.run (q36.run i)))))).C))) (q38 : Rep q36.stage d q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q34.run
          (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q34) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q11 _ d _ q37 q39 q38 :); have q41 := (Rep.reidx (@Rep.reidx _ q7 _ v _ (@Rep.reidx _ q7 _ v _ (@Rep.reidx _ q7 _ v q5 q6 q8) q16) q34) q36 :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.1.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run (q34.run (q36.run i))))) q40 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q42 :); have q135 := (fun
          (q44 : Reidx q36.stage) (q45 : (i : ShelfModel.Sample) → Tape (q37 (q44.run i)) (Clock.ports (q2 (q4.run (q8.run (q16.run (q34.run (q36.run (q44.run i))))))).K (q5 (q8.run (q16.run (q34.run (q36.run (q44.run i))))))))
          (q46 : Rep q44.stage y q45) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q34.run (q36.run (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q34) q36) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q5
          (q8.run (q16.run (q34.run (q36.run (q44.run i)))))) q48 (@Rep.reidx _ q7 _ v _ q41 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ d _ (fun i => q37 (q44.run i)) q49
          (@Rep.reidx _ q11 _ d q37 q38 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes d v) _ y _ q45 q50 q46 :); have q52 := (Rep.reidx (Rep.reidx (Rep.reidx q20 q34) q36) q44 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ a _ (fun i => q19 (q34.run (q36.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) q52 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx q23 q34) q36) q44 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ b _ (fun i => q22 (q34.run (q36.run (q44.run i)))) q53 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ SemilatticeSup.toMax a b) _ q55 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (max a b) _ (fun i => max (q19 (q34.run (q36.run (q44.run i)))) (q22 (q34.run (q36.run (q44.run i))))) q51 q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q57 :); have q134 := (fun (q59 : Reidx q44.stage) (q60 : ∀ (i : ShelfModel.Sample), Block.Clamp (Tape.block (q45 (q59.run i))) (max (q19 (q34.run (q36.run (q44.run (q59.run i))))) (q22
          (q34.run (q36.run (q44.run (q59.run i))))))) => have q61 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q16) q34) q36) q44) q59 :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q16.run (q34.run (q36.run (q44.run (q59.run i)))))))) (@Transfer.Prog.models_empty q59.stage) q61 :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q7 _ v _ (fun i => q5 (q8.run (q16.run (q34.run (q36.run (q44.run (q59.run i))))))) q62 (@Rep.reidx _ q7 _ v _ (@Rep.reidx _ q7 _ v _ q41 q44) q59) :);
          have q64 := (Rep.reidx (@Rep.reidx _ q11 _ c _ (@Rep.reidx _ q11 _ c _ (@Rep.reidx _ q11 _ c _ (Rep.reidx q10 q16) q34) q36) q44) q59 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q11 _ c _ (fun i => q9 (q16.run (q34.run (q36.run (q44.run (q59.run i)))))) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ d _ (fun i =>
          q37 (q44.run (q59.run i))) q65 (@Rep.reidx _ q11 _ d _ (@Rep.reidx _ q11 _ d q37 q38 q44) q59) :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _ q66 :);
          have q68 := (@Transfer.Prog.models_push q59.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Stage.prod c d) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q16.run (q34.run (q36.run (q44.run (q59.run i)))))))⟩, q5
          (q8.run (q16.run (q34.run (q36.run (q44.run (q59.run i))))))⟩) (fun i => Ctx.prod (q9 (q16.run (q34.run (q36.run (q44.run (q59.run i)))))) (q37 (q44.run (q59.run i)))) q63 q67 :); have q120 := (Rep.reidx (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q17 q18 q34) q36) q44) q59 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11 _ c _ (fun i => q9 (q16.run (q34.run (q36.run (q44.run
          (q59.run i)))))) q63 q64 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q11 _ d _ (fun i => q37 (q44.run (q59.run i))) q121 (Rep.reidx
          (@Rep.reidx _ q11 _ d q37 q38 q44) q59) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes c v) _ x _ (fun i => q17 (q34.run (q36.run (q44.run (q59.run i))))) q122 q120 :);
          have q124 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) _ y _ (fun i => q45 (q59.run i)) q123 (@Rep.reidx _ _ _ y q45 q46 q59) :);
          have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q119) _ q124 :); have q126 := (@Transfer.Prog.models_push q59.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes (Stage.prod c d) v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q11
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Stage.prod c d)) (Reel.prod x y) (fun i => ⟨⟨⟨PUnit.unit, q2
          (q4.run (q8.run (q16.run (q34.run (q36.run (q44.run (q59.run i)))))))⟩, q5 (q8.run (q16.run (q34.run (q36.run (q44.run (q59.run i))))))⟩, Ctx.prod (q9 (q16.run (q34.run (q36.run (q44.run (q59.run i)))))) (q37 (q44.run
          (q59.run i)))⟩) (fun i => Tape.prod (q17 (q34.run (q36.run (q44.run (q59.run i))))) (q45 (q59.run i))) q68 q125 :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a b) _
          (@Transfer.Prog.models_push _ _ _ q21 _ b _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q21 _ a _ _ (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q21 _ a _ q52 q59)) (@Rep.reidx _ q21 _ b _ q54 q59)) :);
          have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q21 _ (max a b) _ (fun i => max (q19 (q34.run (q36.run (q44.run (q59.run i))))) (q22 (q34.run (q36.run (q44.run (q59.run i)))))) q126 q127 :);
          have q129 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q128 :); have q132 := (fun (q130 : ShelfModel.Sample) => q0 _ _ _ (q35 (q36.run (q44.run (q59.run q130)))) (q60 q130) :);
          have q133 := (Transfer.finish (Clamp (Reel.prod x y) (max a b)) _ q129 q132 :); (Transfer.doneBase q59.stage _ q133 :) :); (Transfer.dischargeProof _ _ _ q47 _ q58 q134 :) :); (Transfer.discharge _ _
          (tapes d v) _ _ q43 q135 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q8) q16) q34))) q136 :) :); (Transfer.dischargeProof _ _ _ q24 _ q33 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q16.stage Type ℝ) q141 :) :); (Transfer.discharge _ _ (tapes c v) _ _ q15 q143 :) :); (Transfer.discharge _ _ q11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q144 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q148 :)
        exact Transfer.doneClose _ _ q150); clear c d v x y prod h k a u l b t m; intro capture v c x a b l' d y m')
    exact l'.prod m'

set_option maxHeartbeats 4000000 in
/-- Ticket for additivity (thus `Record.prod`). -/
theorem Good.prod_on (h : x.Good) (k : y.Good) :
    On z fun w => |(x.prod y).reader w - (x.reader w + y.reader w)| ≤ z.M⁻¹ := by
  have a : 2 ≤ z.M := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                          let q5 := Input.Gbig z
                          let q6 := Tropic.Step.one q4
                          have q7 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                          have q10 := fun (q8 : Tropic.Good q4 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
                          have q12 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) 3 (Tropic.Op.sub q4 2 (Input.M z)) 15 rfl rfl
                          have q13 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) 4 (Input.M z) 15 rfl rfl
                          have q14 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) 2 2 15 rfl rfl
                          have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (Tropic.Op.subRow q4 2 (Input.M z))
                          have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) (Tropic.Op.subRow q4 q5 (Input.M z))
                          have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                          have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.rscale q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) q6 _ (@Tropic.spot_intro q4 _ 0 q6 15 rfl rfl) 1 2
                            (@Tropic.Op.castRow q4 2))) _ q17
                          have q19 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) 0 q6 15 rfl rfl
                          have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q5 (Input.M z))) (Tropic.Op.leSub q4 q5 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                          have q27 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) 5 (Tropic.Op.sub q4 q5 (Input.M z)) 15 rfl rfl
                          have q31 := fun (q29 : Tropic.Good q4 true true q5) => have q30 := (Tropic.Step.sign_zero q4 q5 (@And.left _ _ (@Input.g_size z)) q29 :); (Tropic.Step.cmp_z _ _ _ _ q7 q30 :)
                          have q34 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) 1 q5 15 rfl rfl
                          have q36 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z))
                            (Tropic.fork q4 4 (fun h => Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl
                          have q38 := fun (q1 : ¬2 ≤ Input.M z) => have q24 := (fun (q22 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 2 (Input.M z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q22)) :);
                            have q25 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q12 (Classical.byContradiction q24) :); have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 3)) q25 (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q27 q26) :); have q33 := (fun (q11 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) q5 q6) => have q20 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 15 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q11) 2 :); have q21 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q18) _ q20 :); (Tropic.Lin.finish q4
                            ({ base := 15, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => 2)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 2 (Input.M z)) (Tropic.fork q4 4 (fun h =>
                            Input.M z) fun h => Tropic.Op.sub q4 q5 (Input.M z))) }) true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q4 _ 1 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) 2))
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q28) 0 (@Tropic.checked q4 _ _ 15 rfl rfl) q31 :) :);
                            have q35 := (Tropic.Mag.weak _ _ _ _ _ _ q34 _ _ q19 (Classical.byContradiction q33) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q4 (Scale.v z.G)) :);
                            have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q19 _ _ q34 q7 q10 _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :)
                          exact Classical.byContradiction q38)
  unfold On
  (suffices q0 : ∀ (F : Frame), ∀ {x11 : Option F.K.V}, ∀ {x12 : Ctx (Catalog.Sym (Catalog.tokens F.C))}, ∀ {x13 : Tape x12 (Clock.ports F.K x11)}, (Qualified (admits F.book x11) x13.t) → ∀ {x15 : Ctx (Catalog.Sym
     (Catalog.tokens F.C))}, ∀ {x16 : Tape x15 (Clock.ports F.K x11)}, (Qualified (admits F.book x11) x16.t) → (Block.Clamp (Tape.block x13) (Nat.cast F.s.M)) → (Block.Clamp (Tape.block x16) (Nat.cast F.s.M)) → (Fintype.card
     (Ctx.prod x12 x15).I ≤ F.s.M ∧ SlotList.size (Ctx.prod x12 x15).toSlotList ≤ F.s.M ^ 5) → (SlotList.All x12.toSlotList (Catalog.Slot.All (Inv.Palette.Good F.toPalette))) → (SlotList.All x15.toSlotList (Catalog.Slot.All
     (Inv.Palette.Good F.toPalette))) → (@LE.le ℝ _ (Nat.cast (nat_lit 2)) (Nat.cast F.s.M)) → @Exists (Inv.Palette.Ticket F.toPalette) (fun (t : Inv.Palette.Ticket F.toPalette) => @And (Requested F.book t)
     (∀ (w : Oracle.World), (Inv.Palette.Holds F.extra (F.reader.table w) (F.reader.fee w) t) → @LE.le ℝ _ (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ ((fun w => Db.fare (F.reader.table w) x11 (Tape.prod x13 x16)) w - ((fun w =>
     Db.fare (F.reader.table w) x11 x13) w + (fun w => Db.fare (F.reader.table w) x11 x16) w))) ((Nat.cast F.s.M)⁻¹))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q10 := modes z
      let q16 := contexts z
      let q24 := tapes c v
      let q43 := tapes d v
      let q60 := fixed ℝ
      have q74 := Stage.Sound.size (Stage.Sound.prod (sound h) (sound k))
      let q79 := Stage.prod c d
      have q95 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q191 := fun (q141 : ShelfModel.Stage) => have q189 := (fun (q142 : ShelfModel.Sample → Frame) (q143 : Rep q141 z.f q142) => have q187 := (fun (q144 : Reidx q141) (q145 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens
        (q142 (q144.run i)).C))) (q146 : Rep q144.stage c q145) => have q185 := (fun (q147 : Reidx q144.stage) (q148 : (i : ShelfModel.Sample) → Option (q142 (q144.run (q147.run i))).K.V) (q149 : Rep q147.stage v q148) =>
        have q150 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q142 (q144.run (q147.run i))) (@Transfer.Prog.models_empty q147.stage) (Rep.reidx (Rep.reidx q143 q144) q147) :);
        have q151 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q145 (q147.run i)) q150 (@Rep.reidx _ q16 _ c q145 q146 q147) :); have q152 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.1.2.K.V) q10 _ v _ q148 q151 q149 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q152 :); have q184 := (fun (q154 : Reidx q147.stage)
        (q155 : (i : ShelfModel.Sample) → Tape (q145 (q147.run (q154.run i))) (Clock.ports (q142 (q144.run (q147.run (q154.run i)))).K (q148 (q154.run i)))) (q156 : Rep q154.stage x q155) => have q160 := (Rep.reidx (Rep.reidx
        (Rep.reidx q143 q144) q147) q154 :); have q182 := (fun (q157 : Reidx q154.stage) (q158 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q142 (q144.run (q147.run (q154.run (q157.run i))))).C)))
        (q159 : Rep q157.stage d q158) => have q161 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q142 (q144.run (q147.run (q154.run (q157.run i))))) (@Transfer.Prog.models_empty q157.stage) (Rep.reidx q160 q157) :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ d _ q158 q161 q159 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q148 (q154.run
        (q157.run i))) q162 (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v q148 q149 q154) q157) :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q163 :); have q181 := (fun
        (q165 : Reidx q157.stage) (q166 : (i : ShelfModel.Sample) → Tape (q158 (q165.run i)) (Clock.ports (q142 (q144.run (q147.run (q154.run (q157.run (q165.run i)))))).K (q148 (q154.run (q157.run (q165.run i))))))
        (q167 : Rep q165.stage y q166) => have q168 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q142 (q144.run (q147.run (q154.run (q157.run (q165.run i)))))) (@Transfer.Prog.models_empty q165.stage)
        (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q160 q157) q165) :); have q169 := (Rep.reidx (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v q148 q149 q154) q157) q165 :); have q170 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) q10 _ v _ (fun i => q148 (q154.run (q157.run (q165.run i)))) q168 q169 :); have q171 := (Rep.reidx (@Rep.reidx _ q16 _ c _ (@Rep.reidx _ q16 _ c _ (@Rep.reidx _ q16 _ c q145 q146 q147) q154) q157) q165 :);
        have q172 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q145 (q147.run (q154.run (q157.run (q165.run i))))) q170 q171 :); have q173 := (Transfer.Prog.models_push _
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q16 _ d _ (fun i => q158 (q165.run i)) q172 (@Rep.reidx _ q16 _ d q158 q159 q165) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) q24 _ x _ (fun i => q155 (q157.run (q165.run i))) q173 (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x q155 q156 q157) q165) :); have q175 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) q43 _ y _ q166 q174 q167 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _ (@Transfer.Prog.models_push _ _ _ q16 _ d _ _
        (@Transfer.Prog.models_push _ _ _ q16 _ c _ _ q168 q171) (@Rep.reidx _ q16 _ d q158 q159 q165)) :); have q177 := (@Transfer.Prog.models_push q165.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q79 (fun i => ⟨PUnit.unit, q142 (q144.run (q147.run (q154.run (q157.run (q165.run i)))))⟩) (fun i => Ctx.prod (q145 (q147.run
        (q154.run (q157.run (q165.run i))))) (q158 (q165.run i))) q168 q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q148 (q154.run (q157.run (q165.run i)))) q177 q169 :);
        have q179 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q178 :); have q180 := (@Transfer.Prog.fits q165.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ => Tape (Ctx.prod ρ.1.1.1.2 ρ.1.1.2)
        (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2)) (fun ρ => Tape.prod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) q43 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q16 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) c) d) x) y) (tapes q79 v) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q142 (q144.run (q147.run
        (q154.run (q157.run (q165.run i)))))⟩, q148 (q154.run (q157.run (q165.run i)))⟩, q145 (q147.run (q154.run (q157.run (q165.run i))))⟩, q158 (q165.run i)⟩, q155 (q157.run (q165.run i))⟩, q166 i⟩) q175 q179 :);
        (Transfer.doneBase q165.stage _ q180 :) :); (Transfer.discharge _ _ q43 _ _ q164 q181 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q143 q144) q147) q154))) q182 :) :); (Transfer.discharge _ _ q24 _ _ q153 q184 :) :); (Transfer.discharge _ _ q10 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q141 q4 _ z.f q142 q143 q144))) q185 :) :); (Transfer.discharge _ _ q16 _ _
        (@Transfer.Prog.rep_readType q141 _ _ _ _ (@Transfer.Prog.models_push q141 (PUnit.{1}) _ q4 _ z.f _ q142 (@Transfer.Prog.models_empty q141) q143)) q187 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 (Type 2) Frame) q189 :)
      have q267 := fun (q1 : ShelfModel.Stage) => have q265 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q263 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q261 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Option (q2 (q5.run (q7.run i))).K.V) (q9 : Rep q7.stage v q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run
        (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q11 :); have q260 := (fun
        (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q13.run i)))).C))) (q15 : Rep q13.stage c q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
        (fun i => q2 (q5.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q16 _ c _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q8 (q13.run i)) q18 (Rep.reidx q9 q13) :); have q20 := (Transfer.Prog.rep_readType _
        (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q19 :); have q259 := (fun (q21 : Reidx q13.stage) (q22 : (i : ShelfModel.Sample) → Tape (q14 (q21.run i)) (Clock.ports (q2 (q5.run (q7.run (q13.run (q21.run i))))).K (q8 (q13.run
        (q21.run i))))) (q23 : Rep q21.stage x q22) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q21 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run
        (q13.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run i))) q26 (Rep.reidx (Rep.reidx q9 q13) q21) :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q14 (q21.run i)) q27 (Rep.reidx q15 q21) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2
        (Clock.ports ρ.1.1.2.K ρ.1.2)) q24 _ x _ q22 q28 q23 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q29 :); have q257 := (fun (q31 : Reidx q21.stage)
        (q32 : ∀ (i : ShelfModel.Sample), Qualified (admits (q2 (q5.run (q7.run (q13.run (q21.run (q31.run i)))))).book (q8 (q13.run (q21.run (q31.run i))))) (q22 (q31.run i)).t) => have q255 := (fun (q33 : Reidx q31.stage)
        (q34 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run i))))))).C))) (q35 : Rep q33.stage d q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q31) q33) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ d _ q34 q36 q35 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run
        (q31.run (q33.run i))))) q37 (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (Rep.reidx (Rep.reidx q9 q13) q21) q31) q33) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q38 :);
        have q254 := (fun (q40 : Reidx q33.stage) (q41 : (i : ShelfModel.Sample) → Tape (q34 (q40.run i)) (Clock.ports (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run i)))))))).K (q8 (q13.run (q21.run (q31.run (q33.run
        (q40.run i)))))))) (q42 : Rep q40.stage y q41) => have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run i))))))))
        (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q31) q33) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ (fun i => q8
        (q13.run (q21.run (q31.run (q33.run (q40.run i)))))) q44 (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (Rep.reidx (Rep.reidx q9 q13) q21) q31) q33) q40) :); have q46 := (Transfer.Prog.models_push _
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ d _ (fun i => q34 (q40.run i)) q45 (@Rep.reidx _ q16 _ d q34 q35 q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2
        (Clock.ports ρ.1.1.2.K ρ.1.2)) q43 _ y _ q41 q46 q42 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q47 :); have q252 := (fun (q49 : Reidx q40.stage)
        (q50 : ∀ (i : ShelfModel.Sample), Qualified (admits (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run i))))))))).book (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run i)))))))) (q41
        (q49.run i)).t) => have q51 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q31) q33) q40) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2
        (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run i))))))))) (@Transfer.Prog.models_empty q49.stage) q51 :); have q53 := (Rep.reidx (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _
        (Rep.reidx (Rep.reidx q9 q13) q21) q31) q33) q40) q49 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run i))))))) q52 q53 :);
        have q55 := (Rep.reidx (@Rep.reidx _ q16 _ c _ (@Rep.reidx _ q16 _ c _ (@Rep.reidx _ q16 _ c _ (Rep.reidx q15 q21) q31) q33) q40) q49 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q14 (q21.run (q31.run (q33.run (q40.run (q49.run i)))))) q54 q55 :); have q57 := (Rep.reidx (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x _
        (@Rep.reidx _ q24 _ x q22 q23 q31) q33) q40) q49 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) q24 _ x _ (fun i => q22 (q31.run (q33.run (q40.run (q49.run i))))) q56 q57 :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.M._proof_1 z) _ q52 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run
        (q40.run (q49.run i))))))))).s.M) q58 q59 :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q61 :); have q250 := (fun (q63 : Reidx q49.stage) (q64 : ∀ (i : ShelfModel.Sample), Block.Clamp
        (Tape.block (q22 (q31.run (q33.run (q40.run (q49.run (q63.run i))))))) (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run i)))))))))).s.M)) => have q65 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run i)))))))))) (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q4 _ z.f _ q51 q63) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _ (fun i => q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run i)))))))) q65 (Rep.reidx q53 q63) :); have q67 := (Rep.reidx
        (@Rep.reidx _ q16 _ d _ (@Rep.reidx _ q16 _ d q34 q35 q40) q49) q63 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ d _ (fun i => q34 (q40.run (q49.run
        (q63.run i)))) q66 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) q43 _ y _ (fun i => q41 (q49.run (q63.run i))) q68 (@Rep.reidx _ q43 _ y _
        (@Rep.reidx _ q43 _ y q41 q42 q49) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
        (q63.run i)))))))))).s.M) q69 (@Transfer.Prog.rep_read _ _ _ _ _ q60 (Input.M._proof_1 z) _ q65) :); have q71 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q70 :); have q248 := (fun
        (q72 : Reidx q63.stage) (q73 : ∀ (i : ShelfModel.Sample), Block.Clamp (Tape.block (q41 (q49.run (q63.run (q72.run i))))) (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run
        (q72.run i))))))))))).s.M)) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run i)))))))))))
        (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q51 q63) q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q14
        (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run i)))))))) q75 (Rep.reidx (@Rep.reidx _ q16 _ c _ q55 q63) q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q16 _ d _ (fun i => q34 (q40.run (q49.run (q63.run (q72.run i))))) q76 (@Rep.reidx _ q16 _ d _ q67 q72) :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z c d) _ q77 :);
        have q80 := (@Transfer.Prog.models_push q72.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q79 (fun i =>
        ⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run i))))))))))⟩) (fun i => Ctx.prod (q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run i)))))))) (q34 (q40.run
        (q49.run (q63.run (q72.run i)))))) q75 q78 :); have q81 := (Transfer.Prog.tr_readProp _ ((fun ρ => Fintype.card ρ.2.I ≤ ρ.1.2.s.M ∧ SlotList.size ρ.2.toSlotList ≤ ρ.1.2.s.M ^ 5 : ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C)) → Prop)) :) _ _ q80 :); have q247 := (fun (q82 : Reidx q72.stage) (q83 : (∀ (i : ShelfModel.Sample), Fintype.card (Ctx.prod (q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run
        (q82.run i))))))))) (q34 (q40.run (q49.run (q63.run (q72.run (q82.run i))))))).I ≤ (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run i)))))))))))).s.M ∧ SlotList.size (Ctx.prod (q14
        (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run i))))))))) (q34 (q40.run (q49.run (q63.run (q72.run (q82.run i))))))).toSlotList ≤ (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
        (q63.run (q72.run (q82.run i)))))))))))).s.M ^ 5 :)) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run
        (q82.run i)))))))))))) (@Transfer.Prog.models_empty q82.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q51 q63) q72) q82) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run i))))))))) q84 (@Rep.reidx _ q16 _ c _ (Rep.reidx (@Rep.reidx _ q16 _ c _ q55 q63) q72) q82) :);
        have q86 := (Transfer.Prog.tr_readProp _ (fun ρ => SlotList.All ρ.2.toSlotList (Catalog.Slot.All (Inv.Palette.Good ρ.1.2.toPalette))) _ _ q85 :); have q198 := (Rep.reidx (@Rep.reidx _ q43 _ y _ (@Rep.reidx _ q43 _ y _
        (@Rep.reidx _ q43 _ y q41 q42 q49) q63) q72) q82 :); have q245 := (fun (q87 : Reidx q82.stage) (q88 : ∀ (i : ShelfModel.Sample), SlotList.All (q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
        (q87.run i)))))))))).toSlotList (Catalog.Slot.All (Inv.Palette.Good (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run i))))))))))))).toPalette))) => have q89 := (Rep.reidx
        (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q51 q63) q72) q82) q87 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run
        (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run i))))))))))))) (@Transfer.Prog.models_empty q87.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ d _
        (fun i => q34 (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run i))))))) q90 (@Rep.reidx _ q16 _ d _ (@Rep.reidx _ q16 _ d _ (@Rep.reidx _ q16 _ d _ q67 q72) q82) q87) :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        SlotList.All ρ.2.toSlotList (Catalog.Slot.All (Inv.Palette.Good ρ.1.2.toPalette))) _ _ q91 :); have q192 := (Rep.reidx (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x _ (@Rep.reidx _ q24 _ x _ q57 q63) q72) q82) q87 :);
        have q243 := (fun (q93 : Reidx q87.stage) (q94 : ∀ (i : ShelfModel.Sample), SlotList.All (q34 (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run i)))))))).toSlotList (Catalog.Slot.All (Inv.Palette.Good (q2 (q5.run
        (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run i)))))))))))))).toPalette))) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q93.stage) (@Transfer.tr_std q93.stage ℝ (Nat.cast 2)) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ (Input.M z) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run
        (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run i)))))))))))))).s.M) q96 (@Transfer.Prog.rep_read _ _ _ _ _ q60 (Input.M._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx _ q4 _ z.f _ q89 q93))) :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q97 :); have q133 := (Rep.reidx (@Rep.reidx _ q16 _ d _ (@Rep.reidx _ q16 _ d _
        (@Rep.reidx _ q16 _ d _ q67 q72) q82) q87) q93 :); have q138 := (Rep.reidx (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (@Rep.reidx _ q10 _ v _ (Rep.reidx q53 q63) q72) q82) q87) q93 :); have q242 := (fun (q99 : Reidx q93.stage)
        (q100 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run i))))))))))))))).s.M)) => have q101 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run i))))))))))))))) (@Transfer.Prog.models_empty q99.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q89 q93) q99) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Inv.Palette.Ticket ρ.2.toPalette) _ _ q101 :); have q131 := (Rep.reidx (@Rep.reidx _ q16 _ c _ (@Rep.reidx _ q16 _ c _ (@Rep.reidx _ q16 _ c _ (Rep.reidx (@Rep.reidx _ q16 _ c _ q55 q63) q72) q82) q87) q93) q99 :);
        have q199 := (Rep.reidx (Rep.reidx (Rep.reidx q198 q87) q93) q99 :); have q233 := (fun (q103 : Obj.El (Input.Tickets z)) (q104 : Reidx q99.stage) (q105 : (i : ShelfModel.Sample) → Inv.Palette.Ticket (q2 (q5.run (q7.run (q13.run
        (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).toPalette) (q106 : Rep q104.stage q103 q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))))) (@Transfer.Prog.models_empty q104.stage)
        (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q89 q93) q99) q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.2.toPalette) (Input.Tickets z) _ q103 _ q105 q107 q106 :);
        have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => Requested ρ.1.2.book ρ.2) _ _ q108 :); have q193 := (Rep.reidx (Rep.reidx (Rep.reidx q192 q93) q99) q104 :);
        have q230 : (∀ (q110 : Obj.El Oracle.Worlds), ∀ (q111 : Reidx q104.stage), ∀ (q112 : ShelfModel.Sample → Oracle.World), (Rep q111.stage q110 q112) → @Transfer.Tr q111.stage (Input.Done z q103 q110 → Transfer.Prog.readProp
          ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q60 (Transfer.Prog.push Unit (fun ρ => ℝ) q60 Transfer.Prog.empty |ieval (reader (Reel.prod x y)) q110 - (ieval
          (reader x) q110 + ieval (reader y) q110)|) (Input.M z)⁻¹)) (fun (i : ShelfModel.Sample) => (@Inv.Palette.Holds (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World)
          (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
          (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.extra (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst
          ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
          (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Reader.table (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst
          ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
          (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.extra (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst
          ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
          (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.book (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World)
          (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
          (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.reader (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World)
          (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
          (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette)
          (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩)))) (@Reader.fee
          (@Frame.toPalette (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2
          (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.extra (@Sigma.snd Unit
          (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run
          (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.book (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst
          ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
          (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Frame.reader (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ =>
          Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
          (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Oracle.World) (@Sigma.fst ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ =>
          Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105
          (q111.run i)⟩)))) (@Sigma.snd ((_ : (_ : Unit) × Frame) × Oracle.World) (fun ρ => Inv.Palette.Ticket ρ.fst.snd.toPalette) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
          (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, q112 i⟩, q105 (q111.run i)⟩))) → @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Db.fare ((q2 (q5.run (q7.run (q13.run
          (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run
          (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) (q41
          (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))) - (Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
          (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q22
          (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run
          (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
          (q111.run i))))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))|⟩, (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run
          (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).s.M)⁻¹⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), |Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
          (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
          (q104.run (q111.run i))))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run
          (q93.run (q99.run (q104.run (q111.run i))))))))))) - (Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
          (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q22 (q31.run (q33.run
          (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run
          (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))))
          (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))|⟩, (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run
          (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).s.M)⁻¹⟩)))) := (fun (q110 : Obj.El Oracle.Worlds) (q111 : Reidx q104.stage) (q112 : ShelfModel.Sample → Oracle.World) (q113 : Rep q111.stage q110 q112) =>
        have q114 := (Rep.reidx (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q89 q93) q99) q104) q111 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q7.run
        (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))) (@Transfer.Prog.models_empty q111.stage) q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q110 _ q112 q115 q113 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Inv.Palette.Ticket ρ.1.2.toPalette) (Input.Tickets z) _ q103 _ (fun i =>
        q105 (q111.run i)) q116 (@Rep.reidx _ _ _ q103 q105 q106 q111) :); have q118 := (Transfer.Prog.tr_readProp _ (fun ρ => Inv.Palette.Holds ρ.1.1.2.extra (ρ.1.1.2.reader.table ρ.1.2) (ρ.1.1.2.reader.fee ρ.1.2) ρ.2) _ _ q117 :);
        let q122 := (ieval (reader (Reel.prod x y)) q110 :); let q123 := (ieval (reader x) q110 + ieval (reader y) q110 :); let q124 := (q122 - q123 :); have q129 := (fun (q119 : ShelfModel.Stage) => have q127 := (fun
        (q120 : ShelfModel.Sample → ℝ) (q121 : Rep q119 q124 q120) => have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ q124 _ q120 (@Transfer.Prog.models_empty q119) q121 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℝ)
        (fun ρ => |ρ.2|) _ q60 _ q125 (@Transfer.tr_std q119 Type ℝ) :); (Transfer.doneBase q119 _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q119 Type ℝ) q127 :) :); have q130 := (@ieval._proof_1 Oracle.Worlds q60
        (reader (Reel.prod x y)) q110 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 _ c _ (fun i => q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run
        (q93.run (q99.run (q104.run (q111.run i)))))))))))))) q115 (Rep.reidx (Rep.reidx q131 q104) q111) :); have q134 := (Rep.reidx (Rep.reidx (Rep.reidx q133 q99) q104) q111 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ d _ (fun i => q34 (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))) q132 q134 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Stage.prod._proof_1 z c d) _ q135 :); have q137 := (@Transfer.Prog.models_push q111.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q79 (fun i => ⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩)
        (fun i => Ctx.prod (q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))) (q34 (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run (q104.run (q111.run i)))))))))))) q115 q136 :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q138 q99) q104) q111 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q10 _ v _ (fun i => q8 (q13.run
        (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) q137 q139 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q10 _ v _
        (fun i => q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) q115 q139 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q16 _ c _ (fun i => q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))) q194 (Rep.reidx
        (Rep.reidx q131 q104) q111) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q16 _ d _ (fun i => q34 (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
        (q104.run (q111.run i))))))))))) q195 q134 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) q24 _ x _ (fun i => q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
        (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) q196 (Rep.reidx q193 q111) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) q43 _ y _ (fun i => q41 (q49.run
        (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))) q197 (Rep.reidx (Rep.reidx q199 q104) q111) :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q191) _ q200 :);
        have q202 := (@Transfer.Prog.models_push q111.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q79 v)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q79) v) (Reel.prod x y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run
        (q93.run (q99.run (q104.run (q111.run i))))))))))))))))⟩, Ctx.prod (q14 (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))) (q34 (q40.run (q49.run
        (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))⟩, q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))⟩) (fun i => Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run
        (q93.run (q99.run (q104.run (q111.run i))))))))))) q140 q201 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (@reader._proof_1 z q79 v (Reel.prod x y)) _ q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q111.stage) (@Transfer.tr_std q111.stage Type Oracle.World) :); have q205 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q60 _ (fun i => ℝ) q204 (@Transfer.tr_std q111.stage Type ℝ) :); have q206 := (@Transfer.Prog.models_push q111.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q60)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q60) (reader (Reel.prod x y))
        (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (Tape.prod (q22 (q31.run (q33.run
        (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))) q205 q203 :);
        have q207 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q110 _ q112 q206 q113 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ q122 _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run
        (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run
        (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) (q41 (q49.run
        (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))) (@Transfer.Prog.models_empty q111.stage) (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q207) :); have q209 := (@instAddHy._proof_1 ℝ Real.instAdd
        (ieval (reader x) q110) (ieval (reader y) q110) :); have q210 := (@ieval._proof_1 Oracle.Worlds q60 (reader x) q110 :); have q211 := (Transfer.Prog.rep_read _ _ _ _ _ (@reader._proof_1 z c v x) _
        (@Transfer.Prog.models_push _ _ _ q24 _ x _ _ (@Transfer.Prog.models_push _ _ _ q10 _ v _ _ q132 q139) (Rep.reidx q193 q111)) :); have q212 := (@Transfer.Prog.models_push q111.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr Oracle.Worlds q60) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q60) (reader x) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run
        (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))) (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))) q205 q211 :); have q213 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q110 _ q112 q212 q113 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ (ieval (reader x) q110) _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
        (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
        (q104.run (q111.run i))))))))))))))) (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))) (@Transfer.Prog.models_empty q111.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q210 _ q213) :); have q215 := (@ieval._proof_1 Oracle.Worlds q60 (reader y) q110 :); have q216 := (Transfer.Prog.rep_read _ _ _ _ _ (@reader._proof_1 z d v y) _
        (@Transfer.Prog.models_push _ _ _ q43 _ y _ _ (@Transfer.Prog.models_push _ _ _ q10 _ v _ _ (@Transfer.Prog.models_push _ _ _ q16 _ d _ _ q115 q134) q139) (Rep.reidx (Rep.reidx q199 q104) q111)) :);
        have q217 := (@Transfer.Prog.models_push q111.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q60) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q60) (reader y) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run
        (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
        (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))) q205 q216 :); have q218 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q110 _ q112 q217 q113 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ (ieval (reader y) q110) _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
        (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
        (q104.run (q111.run i))))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))) q214 (Transfer.Prog.rep_read _ _ _ _ _ q215 _ q218) :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ q123 _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q22 (q31.run (q33.run (q40.run
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q41
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))) q208 (Transfer.Prog.rep_read _ _ _ _ _ q209 _ q219) :); have q221 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubHy._proof_1 ℝ Real.instSub q122 q123) _ q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ q124 _ (fun i => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run
        (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run (q104.run (q111.run i))))))))))) - (Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q22 (q31.run (q33.run (q40.run
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q41
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))) (@Transfer.Prog.models_empty q111.stage) q221 :); have q223 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q129) _ q222 :); have q224 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q223 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ (|q124|) _ (fun i => |Db.fare ((q2 (q5.run (q7.run
        (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run
        (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))))
        (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))) - (Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))) (q22
        (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run
        (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i))))))))))))))))).reader.table (q112 i)) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run
        (q111.run i))))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run (q111.run i)))))))))))|) (@Transfer.Prog.models_empty q111.stage) q224 :); have q226 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instInvHy._proof_1 ℝ Real.instInv (Input.M z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q60 _ _ _ _ (@Transfer.Prog.models_empty q111.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q60 (Input.M._proof_1 z) _ q115)) :);
        have q227 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q60 _ ((Input.M z)⁻¹) _ (fun i => (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
        (q104.run (q111.run i))))))))))))))))).s.M)⁻¹) q225 q226 :); have q228 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q227 :); (Transfer.tr_arrow (Input.Done z q103 q110) _ _ _ q118 q228 :) :);
        have q231 := (@Transfer.tr_all q104.stage Oracle.Worlds (fun i => Oracle.World) (fun w => Input.Done z q103 w → |ieval (reader (Reel.prod x y)) w - (ieval (reader x) w + ieval (reader y) w)| ≤ (Input.M z)⁻¹) (fun i w =>
        Inv.Palette.Holds (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).extra ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run
        (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).reader.table w) ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
        (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).reader.fee w) (q105 i) → |Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
        (q104.run i)))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))) - (Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run
        (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run
        (q93.run (q99.run (q104.run i)))))))))))))) (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run
        (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run
        (q104.run i)))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run (q104.run i))))))))))| ≤ (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
        (q87.run (q93.run (q99.run (q104.run i)))))))))))))))).s.M)⁻¹) (@Transfer.tr_std q104.stage Type Oracle.World) q230 :); (Transfer.tr_and (Input.Needs z q103) _ _ _ q109 q231 :) :); have q234 := (@Transfer.tr_ex q99.stage
        (Input.Tickets z) (fun i => Inv.Palette.Ticket (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).toPalette) (fun t =>
        Input.Needs z t ∧ ∀ (w : Obj.El Oracle.Worlds), Input.Done z t w → |ieval (reader (Reel.prod x y)) w - (ieval (reader x) w + ieval (reader y) w)| ≤ (Input.M z)⁻¹) (fun i t => Requested (q2 (q5.run (q7.run (q13.run (q21.run (q31.run
        (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run
        (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).extra ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).reader.table w)
        ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).reader.fee w) t → |Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run
        (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i)))))))))))))
        (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))) - (Db.fare ((q2 (q5.run (q7.run
        (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
        (q87.run (q93.run (q99.run i))))))))))))) (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))) + Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i))))))))))))) (q41
        (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run i)))))))))| ≤ (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
        (q99.run i))))))))))))))).s.M)⁻¹) q102 q233 :); have q240 : (∀ (q235 : ShelfModel.Sample), ∃ t, Requested (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))))))))).book t ∧ ∀ (w : Oracle.World), Inv.Palette.Holds (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
                                                          (q87.run (q93.run (q99.run q235))))))))))))))).extra ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))))))))).reader.table w) ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))))))))).reader.fee w) t → |(fun w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run
                                                          (q93.run (q99.run q235))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))))))) (Tape.prod (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run q235))))))))))) (q41 (q49.run (q63.run (q72.run
                                                          (q82.run (q87.run (q93.run (q99.run q235)))))))))) w - ((fun w => Db.fare ((q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run
                                                          (q87.run (q93.run (q99.run q235))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))))))) (q22 (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run q235)))))))))))) w + (fun w => Db.fare ((q2 (q5.run (q7.run
                                                          (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run q235))))))))))))))).reader.table w) (q8 (q13.run (q21.run (q31.run
                                                          (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run (q99.run q235))))))))))))) (q41 (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))) w)| ≤ (Nat.cast (q2 (q5.run (q7.run (q13.run (q21.run (q31.run (q33.run (q40.run (q49.run (q63.run (q72.run (q82.run (q87.run (q93.run
                                                          (q99.run q235))))))))))))))).s.M)⁻¹) := (fun (q235 : ShelfModel.Sample) => let q236 := (q87.run (q93.run (q99.run q235)) :); let q237 := (q72.run (q82.run q236) :);
        let q238 := (q63.run q237 :); (q0 _ (q32 (q33.run (q40.run (q49.run q238)))) (q50 q238) (q64 q237) (q73 (q82.run q236)) (q83 q236) (q88 (q93.run (q99.run q235))) (q94 (q99.run q235)) (q100 q235) :) :); (Transfer.doneBase q99.stage _
        (Transfer.finish _ _ q234 q240) :) :); (Transfer.dischargeProof _ _ _ a _ q98 q242 :) :); (Transfer.dischargeProof _ _ _ (Stage.Sound.pure_all (sound k)) _ q92 q243 :) :); (Transfer.dischargeProof _ _ _ (Stage.Sound.pure_all
        (sound h)) _ q86 q245 :) :); (Transfer.dischargeProof _ _ _ q74 _ q81 q247 :) :); (Transfer.dischargeProof _ _ _ (clamp_M k) _ q71 q248 :) :); (Transfer.dischargeProof _ _ _ (clamp_M h) _ q62 q250 :) :);
        (Transfer.dischargeProof _ _ _ (clean k) _ q48 q252 :) :); (Transfer.discharge _ _ q43 _ _ q39 q254 :) :); (Transfer.discharge _ _ q16 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q25 q31))) q255 :) :); (Transfer.dischargeProof _ _ _ (clean h) _ q30 q257 :) :); (Transfer.discharge _ _ q24 _ _ q20 q259 :) :);
        (Transfer.discharge _ _ q16 _ _ q12 q260 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q261 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q263 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q265 :)
      exact Transfer.doneClose _ _ q267); clear c d v x y prod_on h k a; intro F v c x u d y v' b e s p q a)
  let f := fun t : Bool => if t then x.block else y.block
  have j : Block.Same (.pi f) (x.prod y).block := by
    rw [← Block.pile_eq, Tape.prod_block]; simp [f]
  let t : F.toPalette.Joint :=
    { v := v
      list := .ofFamily f
      size := by rw [SlotList.size_ofFamily, Fintype.card_bool]; exact_mod_cast a
      total := j.size.trans_le s.2
      clamp := fun | true => b | false => e
      good := fun | true => p | false => q }
  refine ⟨.add t, ?_, fun w hw => ?_⟩
  · exact fun | true => u | false => v'
  · let g := (F.reader.table w).cost v
    change |g (.pi f) - ∑ i, g (f i)| ≤ _ at hw
    have e : g (.pi f) = g (x.prod y).block := j.cost (F.reader.blanket w).toInvariant
    rw [e,Fintype.sum_bool] at hw
    exact hw

end Reel

/-- Reel is good, with the given fare. -/
structure Record (x : Reel c v) (a : z.G.R) : Prop where
  good : x.Good
  reads : Reads z ω x.reader a

theorem Reel.Good.record {x : Reel c v} (h : x.Good) : Record ω x (x.fare ω) :=
  ⟨h, h.reads ω⟩

theorem Stage.Sound.step (h : c.Sound) (v) {a} (ha : z.G.Mod a) :
    Record ω (.step c v a) (z.G.res a * c.rate ω) :=
  ⟨Reel.good_step h _ ha,Reel.reads_step _ h v ha⟩

theorem Stage.Sound.zero (h : c.Sound) (v) :
    Record ω (.step c v 0) 0 := by simpa using h.step ω v z.G.mod_zero

variable {ω}
namespace Record
variable {x : Reel c v} {y : Reel d v} {a b : z.G.R}

theorem fare (h : Record ω x a) : x.fare ω = a := h.reads.score_eq

theorem prod (h : Record ω x a) (k : Record ω y b) :
    Record ω (x.prod y) (a+b) := by
  refine ⟨h.good.prod k.good, (h.reads.add k.reads).pull (Reel.bounded _)
    (h.good.prod_on k.good) ?_⟩
  intro w e
  rw [Arr.add_apply]; (set_option backward.isDefEq.respectTransparency false in
                       let q2 := Scale.v z.G
                       let q3 := ieval (Reel.reader (Reel.prod x y)) w
                       let q4 := ieval (Reel.reader x) w + ieval (Reel.reader y) w
                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                       let q7 := Input.Gbig z
                       let q8 := Tropic.Step.one q6
                       have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q2 q7 q8) (@Iff.refl _) (And.left (@And.right _ _ (@Input.g_size z)))
                       have q12 := fun (q10 : Tropic.Good q6 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q10)
                       let q13 := q3 - q4
                       let q14 := |q3 - q4|
                       let q15 := Tropic.Op.sub q6 q14 (Input.M z)⁻¹
                       let q16 := Tropic.Op.sub q6 q14 (Tropic.Op.neg q6 q13)
                       let q17 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q13)) (Tropic.fork q6 3 (fun h => Input.M z)
                                                          (Tropic.fork q6 4 (fun h => (Input.M z)⁻¹) fun h => q15))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q7 (Input.M z)) (Tropic.fork q6 7 (fun h =>
                         Tropic.Op.neg q6 q13) fun h => Tropic.Step.zero q6)) (Tropic.fork q6 9 (fun h => q16) (Tropic.fork q6 10 (fun h => q14) fun h => Tropic.Op.sub q6 q14 q13))) }
                       have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl)
                       have q19 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q18) 2
                       have q23 := Tropic.spot_intro q6 q17 3 (Input.M z) 23 rfl rfl
                       have q24 := Tropic.spot_intro q6 q17 4 ((Input.M z)⁻¹) 23 rfl rfl
                       have q26 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q7 (Input.M z))) (Tropic.Op.leSub q6 q7 (Input.M z)) (And.right (@And.right _ _ (@Input.g_size z)))
                       have q27 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q17 6 _ 23 rfl rfl) q26
                       have q32 := fun (q30 : Tropic.Good q6 true true q7) => have q31 := (Tropic.Step.sign_zero q6 q7 (@And.left _ _ (@Input.g_size z)) q30 :); (Tropic.Step.cmp_z _ _ _ _ q9 q31 :)
                       have q34 := fun (q25 : ¬Tropic.Promo q6 true q7 (Input.M z)) => have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q23 q25) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 23 6))) q27 :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q7 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 6 _ 23 rfl rfl) _ _ q23 q7 _
                         (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) (@Tropic.Op.subRow q6 q7 _))) _ q28 :);
                         (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
                            (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 23 6))))) q29 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q32 :)
                       have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
                       let q36 := Tropic.Step.two q6
                       have q37 := Tropic.Step.cmp_link _ q36 _ _ q35 (Tropic.Step.cmp_z _ _ _ _ q9)
                       have q38 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q23 _ _ q24 rfl q37)
                       have q39 := Tropic.Mag.ofUnit _ _ q2 _ q38
                       have q41 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) _ _ q23 q35 (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 q2)
                       have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 q16 _ (@Tropic.spot_intro q6 q17 9 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 23 rfl rfl) q14 _ (@Tropic.spot_intro q6 q17 10 q14 23 rfl rfl)
                         (@Tropic.Op.subRow q6 q14 _)) _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) _ _ q24 q14 _ (@Tropic.spot_intro q6 q17 10 q14 23 rfl rfl)
                         (@Tropic.Op.subRow q6 q14 _)))
                       have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) _ _
                         (@Tropic.spot_intro q6 q17 8 _ 23 rfl rfl) (@Tropic.Op.negRow q6 q13))) _ q43
                       have q45 := Tropic.spot_intro q6 q17 8 (Tropic.Step.zero q6) 23 rfl rfl
                       have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q13 _ q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ false q13 true _ _ q45 rfl)
                       have q51 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) _ _ q45 (@Tropic.Op.negRow q6 q13)) _
                         (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 11 _ 23 rfl rfl) q13 _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) q14 _ (@Tropic.spot_intro q6 q17 10 q14 23 rfl rfl)
                         (@Tropic.Op.subRow q6 q14 q13)))
                       have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 q16 _ (Tropic.spot_intro q6 q17 9 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 7 _ 23 rfl rfl) q14 _
                         (@Tropic.spot_intro q6 q17 10 q14 23 rfl rfl) (@Tropic.Op.subRow q6 q14 _))) _ (@Tropic.Lin.rzTimes q6 q17 _ (@Tropic.Lin.radd q6 q17 q15 _ (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) _ _ q24 q14 _
                         (@Tropic.spot_intro q6 q17 10 q14 23 rfl rfl) (@Tropic.Op.subRow q6 q14 _)) 2)
                       have q53 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)
                       have q54 := @Eq.refl (Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                       have q55 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ q45 (Tropic.Step.of_zero _ _ false q54)
                       have q56 := Tropic.Lin.plus _ _ _ _ _ q53 (Tropic.Pack.spot (Nat.pow 23 8)) q55
                       have q58 := @Iff.mp _ (Tropic.Good q6 true true q15) (Tropic.Op.leSub q6 q14 ((Input.M z)⁻¹)) e
                       have q59 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) q58
                       have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q59 2
                       have q61 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q6 q17 11 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q13 _)
                       have q84 := Tropic.Lin.ofGood _ _ true q15 false _ _ (Tropic.spot_intro q6 q17 9 q16 23 rfl rfl) (@Tropic.Op.maxY q6 q13 _)
                       have q87 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q6 q17 11 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q13 _)
                       have q89 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q45 (Tropic.Step.of_zero _ _ false q54)
                       have q90 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q15 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q52)) (Tropic.Pack.spot (Nat.pow 23 8)) q89
                       have q99 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                         (Tropic.Pack.spot (Nat.pow 23 0)) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))) 23 rfl rfl
                       have q101 := fun (q1 : ¬AlmostEq q2 q3 q4) => have q21 := (fun (q20 : ¬Tropic.Cmp q6 q2 q8 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q22 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) (Classical.byContradiction q21) q12 (Tropic.Mag.rootMark q6 q2) :); have q40 := (Tropic.Mag.plus _ _ _ _ q19 _
                         (Tropic.Mag.plus _ _ _ _ q22 _ q39) :); have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q12 :); have q71 := (fun (q47 : Tropic.Cmp q6 q36 q13 q16) =>
                         have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 9 q16 23 rfl rfl) q47 q48 (Tropic.Mag.twoMark q6 q2) :); have q65 := (fun
                         (q63 : Tropic.Good q6 true true q16) => have q64 := (Tropic.Step.sign_zero _ q16 (@Tropic.Op.maxY q6 q13 _) q63 :); (Tropic.Step.cmp_link _ _ _ _ q47 q48 q64 :) :); have q67 := (fun (q50 : ¬Tropic.Cmp q6 q36 q16
                         (Input.M z)⁻¹) => have q57 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q50) 2 :); have q62 := (Tropic.Lin.plus _ _ _ _
                         (Tropic.Pack.spot (Nat.pow 23 11)) q61 _ (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) :); (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q6 q17 9 q16 23 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.times
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) 2))) (Tropic.Pack.spot (Nat.pow 23 8)))
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 23 5))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q62) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q65 :) :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 9 q16 23 rfl rfl) _ _ q24
                         (Classical.byContradiction q67) (Tropic.Step.cmp_link _ _ _ _ q47 q48) (Tropic.Mag.twoMark q6 q2) :); have q69 := (Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q49 _ q68) :);
                         have q70 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q9 q12 _ (Tropic.Mag.plus _ _ _ _ q40 _ q69)
                         (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q70 :) :); have q72 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q17 9 q16 23 rfl rfl) q71 :); have q76 := (fun
                         (q73 : Tropic.Cmp q6 q36 q13 (Input.M z)⁻¹) => have q74 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q17 q2 _ q19 _ q22) _ (@Tropic.Mag.plus q6 q17 q2 _ q39 _ (@Tropic.Mag.plus q6 q17 q2 _ q41 _
                         (@Tropic.Mag.weak q6 q17 q2 q36 q13 _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) _ _ q24 q73 q48 (Tropic.Mag.twoMark q6 q2)))) :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _
                         (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q9 q12 _ q74 (@Tropic.checked q6 q17 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q81 := (fun
                         (q42 : ¬Tropic.Cmp q6 q36 q13 q15) => have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) q42 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4))
                         (Tropic.Lin.ofSmall _ _ false _ false _ _ q24 q76) (Tropic.Pack.spot (Nat.pow 23 5)) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q72 _ q78 :);
                         (Tropic.Lin.finish q6 q17 false q13 true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                         (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q79) 0 (@Tropic.checked q6 q17 _ 23 rfl rfl) q48 :) :);
                         have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) (Classical.byContradiction q81) q48 (Tropic.Mag.twoMark q6 q2) :);
                         have q93 := (fun (q91 : Tropic.Good q6 true false q15) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q48 (Tropic.Step.sign_zero _ _ q91 q58) :); have q95 := (fun (q83 : ¬Tropic.Cmp q6 q36 q15
                         (Input.M z)⁻¹) => have q85 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q83) 2 :); have q86 := (Tropic.Lin.plus _ _ _ _
                         (Tropic.Pack.spot (Nat.pow 23 9)) q84 _ q85 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q87 _ q86 :); (Tropic.Lin.finish q6 q17 true q15 false (Tropic.Pack.spot (Nat.pow 23 5))
                         (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot
                         (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 23 10))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) 2)))
                         (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q88) 1 (@Tropic.checked q6 q17 _ 23 rfl rfl) q93 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q81) q48 :);
                         have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 5 q15 23 rfl rfl) _ _ q24 (Classical.byContradiction q95) q96 (Tropic.Mag.twoMark q6 q2) :); have q98 := (Tropic.Mag.plus _ _ _ _ q41 _
                         (Tropic.Mag.plus _ _ _ _ q82 _ q97) :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 23 rfl rfl) q9 q12 _
                         (Tropic.Mag.plus _ _ _ _ q40 _ q98) q99 :); (Tropic.Mag.finish _ _ q100 :)
                       exact Classical.byContradiction q101)

set_option maxHeartbeats 4000000 in
theorem same (h : Record ω x a) (k : Record ω y b) (s : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape
  (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))) × Tape (delta% ρ.2) (Clock.ports
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Block.Same (Tape.block (delta% (delta% (delta% ρ.1).1).2)) (Tape.block (delta% ρ.2))) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) × Ctx
  (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))) (fun ρ => Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2)))
  (tapes d v) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
  (delta% (delta% ρ.1).2))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))) (contexts z) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym
  (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))) (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V)
  (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) x) d) y))) :
    a = b := by
  refine h.reads.eq k.reads on_true ?_
  (suffices q0 : ∀ (F : Frame) {v : Option F.K.V} {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} {x : Tape c (Clock.ports F.K v)} {d : Ctx (Catalog.Sym (Catalog.tokens F.C))} {y : Tape d (Clock.ports F.K v)}, Block.Same (Tape.block x)
     (Tape.block y) → ∀ (w : Oracle.World), True → (fun w => Db.fare (F.reader.table w) v x) w = (fun w => Db.fare (F.reader.table w) v y) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q14 := contexts z
      have q84 := fun (q1 : ShelfModel.Stage) => have q82 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q80 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q78 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q6.run i))).K.V) (q8 : Rep q6.stage v q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i)))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q9 :); have q77 := (fun (q11 : Reidx q6.stage)
        (q12 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q11.run i)))).C))) (q13 : Rep q11.stage c q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q6.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q14 _ c _ q12 q15 q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q7 (q11.run i)) q16 (Rep.reidx q8 q11) :); have q18 := (Transfer.Prog.rep_readType _
        (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q17 :); have q76 := (fun (q19 : Reidx q11.stage) (q20 : (i : ShelfModel.Sample) → Tape (q12 (q19.run i)) (Clock.ports (q2 (q4.run (q6.run (q11.run (q19.run i))))).K (q7 (q11.run
        (q19.run i))))) (q21 : Rep q19.stage x q20) => have q74 := (fun (q22 : Reidx q19.stage) (q23 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run (q11.run (q19.run (q22.run i)))))).C)))
        (q24 : Rep q22.stage d q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q19.run (q22.run i)))))) (@Transfer.Prog.models_empty q22.stage)
        (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q19) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q14 _ d _ q23 q25 q24 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q7 (q11.run (q19.run (q22.run i)))) q26 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (Rep.reidx q8 q11) q19) q22) :);
        have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q27 :); have q73 := (fun (q29 : Reidx q22.stage) (q30 : (i : ShelfModel.Sample) → Tape (q23 (q29.run i)) (Clock.ports (q2 (q4.run
        (q6.run (q11.run (q19.run (q22.run (q29.run i))))))).K (q7 (q11.run (q19.run (q22.run (q29.run i))))))) (q31 : Rep q29.stage y q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q6.run (q11.run (q19.run (q22.run (q29.run i))))))) (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q11) q19) q22) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q7 (q11.run (q19.run (q22.run (q29.run i))))) q32 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
        (@Rep.reidx _ _ _ v _ (Rep.reidx q8 q11) q19) q22) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q14 _ c _ (fun i => q12 (q19.run (q22.run (q29.run i)))) q33
        (@Rep.reidx _ q14 _ c _ (@Rep.reidx _ q14 _ c _ (@Rep.reidx _ q14 _ c q12 q13 q19) q22) q29) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c v) _ x _ (fun i => q20 (q22.run
        (q29.run i))) q34 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q20 q21 q22) q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) q14 _ d _ (fun i => q23 (q29.run i)) q35
        (@Rep.reidx _ q14 _ d q23 q24 q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes d v) _ y _ q30 q36 q31 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Block.Same (Tape.block ρ.1.1.2) (Tape.block ρ.2)) _ _ q37 :); have q72 := (fun (q39 : Reidx q29.stage) (q40 : ∀ (i : ShelfModel.Sample), Block.Same (Tape.block (q20 (q22.run (q29.run (q39.run i))))) (Tape.block (q30
        (q39.run i)))) => have q46 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q19) q22) q29) q39 :); have q48 := (Rep.reidx (@Rep.reidx _ q14 _ c _
        (@Rep.reidx _ q14 _ c _ (@Rep.reidx _ q14 _ c q12 q13 q19) q22) q29) q39 :); have q50 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _ (Rep.reidx q8 q11) q19) q22) q29) q39 :); have q68 := (fun
        (q41 : Obj.El Oracle.Worlds) (q42 : Reidx q39.stage) (q43 : ShelfModel.Sample → Oracle.World) (q44 : Rep q42.stage q41 q43) => have q45 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (Reel.reader x) q41 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q11.run (q19.run (q22.run (q29.run (q39.run (q42.run i))))))))) (@Transfer.Prog.models_empty q42.stage)
        (Rep.reidx q46 q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q14 _ c _ (fun i => q12 (q19.run (q22.run (q29.run (q39.run (q42.run i)))))) q47 (Rep.reidx q48 q42) :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q7 (q11.run (q19.run (q22.run (q29.run (q39.run (q42.run i))))))) q49 (Rep.reidx q50 q42) :); have q52 := (Rep.reidx
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q20 q21 q22) q29) q39) q42 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c v) _ x _ (fun i => q20 (q22.run
        (q29.run (q39.run (q42.run i))))) q51 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c v x) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type Oracle.World) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q55 (@Transfer.tr_std q42.stage Type ℝ) :); have q57 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Reel.reader x)
        (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q11.run (q19.run (q22.run (q29.run (q39.run (q42.run i))))))))).reader.table w) (q7 (q11.run (q19.run (q22.run (q29.run (q39.run (q42.run i)))))))
        (q20 (q22.run (q29.run (q39.run (q42.run i)))))) q56 q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q41 _ q43 q57 q44 :); have q59 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ)
        (Reel.reader y) q41 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q14 _ d _ (fun i => q23 (q29.run (q39.run (q42.run i)))) q47 (@Rep.reidx _ q14 _ d _ (@Rep.reidx _ q14 _ d _
        (@Rep.reidx _ q14 _ d q23 q24 q29) q39) q42) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q7 (q11.run (q19.run (q22.run (q29.run (q39.run (q42.run i))))))) q60
        (Rep.reidx q50 q42) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes d v) _ y _ (fun i => q30 (q39.run (q42.run i))) q61 (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y q30 q31 q39) q42) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z d v y) _ q62 :); have q64 := (@Transfer.Prog.models_push q42.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Reel.reader y) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q11.run (q19.run (q22.run (q29.run (q39.run
        (q42.run i))))))))).reader.table w) (q7 (q11.run (q19.run (q22.run (q29.run (q39.run (q42.run i))))))) (q30 (q39.run (q42.run i)))) q56 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q41 _ q43 q64 q44 :); have q66 := (Transfer.tr_eq _ _ (ieval (Reel.reader x) q41) (ieval (Reel.reader y) q41) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q45 _ q58) (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q65) :);
        (Transfer.tr_arrow _ _ _ _ (@Transfer.tr_const q42.stage True) q66 :) :); have q69 := (Transfer.tr_all _ _ (fun w => True → ieval (Reel.reader x) w = ieval (Reel.reader y) w) (fun i w => True → Db.fare ((q2 (q4.run (q6.run (q11.run
        (q19.run (q22.run (q29.run (q39.run i)))))))).reader.table w) (q7 (q11.run (q19.run (q22.run (q29.run (q39.run i)))))) (q20 (q22.run (q29.run (q39.run i)))) = Db.fare ((q2 (q4.run (q6.run (q11.run (q19.run (q22.run (q29.run
        (q39.run i)))))))).reader.table w) (q7 (q11.run (q19.run (q22.run (q29.run (q39.run i)))))) (q30 (q39.run i))) (@Transfer.tr_std q39.stage Type Oracle.World) q68 :); have q71 := (Transfer.finish _ _ q69 (fun
        (q70 : ShelfModel.Sample) => q0 _ (q40 q70)) :); (Transfer.doneBase q39.stage _ q71 :) :); (Transfer.dischargeProof _ _ _ s _ q38 q72 :) :); (Transfer.discharge _ _ (tapes d v) _ _ q28 q73 :) :); (Transfer.discharge _ _ q14 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q11) q19))) q74 :) :);
        (Transfer.discharge _ _ (tapes c v) _ _ q18 q76 :) :); (Transfer.discharge _ _ q14 _ _ q10 q77 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q78 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q82 :)
      exact Transfer.doneClose _ _ q84); clear c d v x y same h k s; intro F v c x d y s); exact fun w _ => s.cost (F.reader.blanket w).toInvariant

theorem cmp (h : Record ω x a) (k : Record ω y b)
    (s : ∀ w, x.reader w ≤ y.reader w) :
    a ≤ b :=
  h.reads.le k.reads on_true fun w _ => s w

theorem same_read (h : Record ω x a) (k : Record ω y b)
    (s : ∀ w, x.reader w = y.reader w) :
    a = b :=
  h.reads.eq k.reads on_true fun w _ => s w

/-- Compare by a stitch, using local law in the window on the target reel. -/
theorem stitch (h : Record ω x a) (k : Record ω y b) {e v'} {p : Reel e v'} {u}
    (l : Record ω p u) (s : ∀ w, window c w → x.reader w ≤ y.reader w + p.reader w) :
    a ≤ b + u :=
  h.reads.le (k.reads.add l.reads) h.good.sound.on fun w g => by
    rw [Arr.add_apply]; exact s w g

set_option maxHeartbeats 4000000 in
theorem mono (h : Record ω x a) {y : Reel c v} (k : Record ω y b)
    (s : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
      (delta% (delta% ρ.1).2))) × Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Tape.scene (delta% (delta% ρ.1).2) ≤ Tape.scene (delta% ρ.2))
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
      (delta% (delta% ρ.1).2))) (fun ρ => Tape (delta% (delta% ρ.1).2) (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (tapes c v) (Transfer.Prog.push
      ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Tape (delta% ρ.2) (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)))
      (tapes c v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
      Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) c) x) y))) : a ≤ b := by
  rw [← h.fare, ← k.fare]
  exact h.good.mono _ k.good s
