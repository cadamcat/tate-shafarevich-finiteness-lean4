-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Scan
public import OAI.NumberTheory.EllipticRank.Inv.API.DPI
public import OAI.NumberTheory.EllipticRank.FQ.Press.Project

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye) {c d : Stage z}

theorem Stage.Sound.project (h : c.Sound) (p : (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ =>
  ∃ f, Ctx.Project (delta% (delta% ρ.1).2) (delta% ρ.2) f) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C)))
  (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
  (delta% z.2)) c) d))) : d.Sound := by
  obtain ⟨s,a⟩ : hcard d.idx ≤ hcard c.idx ∧
      ∀ j, ∃ i, d.atSlot j = c.atSlot i := by
    (suffices q0 : ∀ (capture : Frame) {c d : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, (∃ f, Ctx.Project c d f) → Nat.card d.I ≤ Nat.card c.I ∧ ∀ (j : d.I), ∃ i, d.slot j = c.slot i from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := contexts z
        have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q58 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q56 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage d q9) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ c q5 q6 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q7 _ d _ q9 q12 q10 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q13 :); have q55 := (fun (q15 : Reidx q8.stage)
          (q16 : ∀ (i : ShelfModel.Sample), ∃ f, Ctx.Project (q5 (q8.run (q15.run i))) (q9 (q15.run i)) f) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ (fun i => q9 (q15.run i)) q17
          (@Rep.reidx _ q7 _ d q9 q10 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx d) _ (fun i => (q9
          (q15.run i)).I) (@Transfer.Prog.models_empty q15.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (idx d)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (idx d)) _
          (fun i => Nat.card (q9 (q15.run i)).I) (@Transfer.Prog.models_empty q15.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run (q15.run i))) q17
          (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q15) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx c) _
          (fun i => (q5 (q8.run (q15.run i))).I) (@Transfer.Prog.models_empty q15.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (idx c)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (hcard (idx c)) _ (fun i => Nat.card (q5 (q8.run (q15.run i))).I) q22 q26 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q27 :); have q51 := (fun (q29 : Obj.El (idx d)) (q30 : Reidx q15.stage)
          (q31 : (i : ShelfModel.Sample) → (q9 (q15.run (q30.run i))).I) (q32 : Rep q30.stage q29 q31) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q15) q30 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q30.run i))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Rep.reidx (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q15) q30 :);
          have q36 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run (q15.run (q30.run i)))) q34 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q36 :);
          have q49 := (fun (q38 : Obj.El (idx c)) (q39 : Reidx q30.stage) (q40 : (i : ShelfModel.Sample) → (q5 (q8.run (q15.run (q30.run (q39.run i))))).I) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q15.run (q30.run (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ z.f _ q33 q39) :); have q43 := (Rep.reidx (@Rep.reidx _ q7 _ d _
          (@Rep.reidx _ q7 _ d q9 q10 q15) q30) q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ (fun i => q9 (q15.run (q30.run (q39.run i)))) q42 q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx d) _ q29 _ (fun i => q31 (q39.run i)) q44 (@Rep.reidx _ _ _ q29 q31 q32 q39) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@atSlot._proof_1 z d q29) _ q45 :);
          have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@atSlot._proof_1 z c q38) _ (@Transfer.Prog.models_push _ _ _ _ _ q38 _ q40 (@Transfer.Prog.models_push _ _ _ q7 _ c _ _ q42 (@Rep.reidx _ q7 _ c _ q35 q39)) q41) :);
          (Transfer.tr_eq _ _ (atSlot d q29) (atSlot c q38) _ _ q46 q47 :) :); (@Transfer.tr_ex q30.stage (idx c) (fun i => (q5 (q8.run (q15.run (q30.run i)))).I) (fun i => atSlot d q29 = atSlot c i) (fun i i_1 => (q9 (q15.run
          (q30.run i))).slot (q31 i) = (q5 (q8.run (q15.run (q30.run i)))).slot i_1) q37 q49 :) :); have q52 := (@Transfer.tr_all q15.stage (idx d) (fun i => (q9 (q15.run i)).I) (fun j => ∃ i, atSlot d j = atSlot c i) (fun i j => ∃ i_1, (q9
          (q15.run i)).slot j = (q5 (q8.run (q15.run i))).slot i_1) q19 q51 :); have q54 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q28 q52) (fun (q53 : ShelfModel.Sample) => q0 _ (q16 q53)) :);
          (Transfer.doneBase q15.stage _ q54 :) :); (Transfer.dischargeProof _ _ _ p _ q14 q55 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q56 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q60 :)
        exact Transfer.doneClose _ _ q62); clear c d project h p; intro capture c d p)
    obtain ⟨_,i,a,_⟩ := p
    exact ⟨Nat.card_le_card_of_injective _ i.injective,fun _ => ⟨_,a _⟩⟩
  have := h.small
  refine ⟨Scale.small_of_card_le s,fun j => ?_⟩
  obtain ⟨i,e⟩ := a j; rw [e]; exact h.awake _

namespace Scan

set_option maxHeartbeats 4000000 in
def Marginal (x : Scan c) (y : Scan d) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Shot (delta% (delta% ρ.1).2).Ω) × Shot
    (delta% (delta% ρ.1).2).Ω) (fun ρ => ∃ f, Ctx.Project (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2) f ∧ ∀ (a b : (delta% (delta% (delta% (delta% ρ.1).1).1).2).Ω), (delta% (delta% ρ.1).2).fn a = (delta% (delta% ρ.1).2).fn b ↔ (delta% ρ.2).fn (f a) = (delta% ρ.2).fn (f b)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Shot (delta% (delta% ρ.1).2).Ω) (fun ρ => Shot (delta% (delta% ρ.1).2).Ω)
    (scans d) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Shot (delta% (delta% ρ.1).2).Ω) (scans c)
    (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
    (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) d) x) y)

set_option maxHeartbeats 4000000 in
/-- Marginal read has same entropy (independent factors don't matter). -/
theorem marginal (x : Scan c) (y : Scan d) (h : c.Sound) (m : x.Marginal y) :
    x.h ω = y.h ω := by
  obtain ⟨e,p,q,s⟩ :
      ∃ e : Stage z, (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => ∃ f, Ctx.Project
        (delta% (delta% ρ.1).2) (delta% ρ.2) f) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) d)) ∧ 
                                             (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ =>
                                                ∃ g, Ctx.Project (delta% (delta% ρ.1).2) (delta% ρ.2) g) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Ctx (Catalog.Sym
                                               (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z)
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) e)) ∧
        (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens
           (Frame.toPalette (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette
           (delta% (delta% (delta% ρ.1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) × Ctx (W := Catalog.Slot
           (g := (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
           (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).C)) (delta% (delta% ρ.1).2))) (fun
           (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
           (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).g)
           (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette
           (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
           (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).C)) (delta% (delta% ρ.1).2))) => Block.Same
           (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C)) (P := Clock.ports (Frame.toPalette
           (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).K none) (Tape.block (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C))
           (c := (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C))
           (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette
           (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C)) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Shot.fn
           (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (Tape.block (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C)) (c := Ctx.prod (α := Catalog.Sym
           (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C)) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Tape.prod (α := Catalog.Sym (Catalog.tokens (Frame.toPalette
           (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C))
           (delta% (delta% (delta% ρ.1).1).2) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C))
           (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2)) (Shot.fn (delta% ρ.2))) (Tape.step (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).C))
           (delta% (delta% ρ.1).2) (OfNat.ofNat (nat_lit 0)))))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette
          (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) × Ctx
          (W := Catalog.Slot (g := (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
          (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C))) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))
          (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette
          (delta% (delta% (delta% ρ.1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
          (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C))) => Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).C)) (delta% (delta% ρ.1).2))) (scans d)
          (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
          (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).g) (Catalog.tokens
          (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette
          (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym
          (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) => Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (Catalog.tokens (Frame.toPalette
          (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C))) (contexts z) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))
          (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) => Ctx (W := Catalog.Slot (g := (Frame.toPalette
          (delta% (delta% (delta% ρ.1).1).2)).g) (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% (delta% ρ.1).1).2)).C))) (contexts z)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
          (delta% ρ.2)).C))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette
          (delta% ρ.2)).C))) => Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% (delta% ρ.1).2)).C)) (delta% ρ.2))) (scans c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Ctx
          (W := Catalog.Slot (g := (Frame.toPalette (delta% ρ.2)).g) (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette (delta% ρ.2)).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun
          (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) x) d) e) y)) := by
    (suffices q0 : ∀ (capture : Frame) {c d : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (x : Shot (c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))) (y : Shot (d.Ω
       (α := Catalog.Sym (Catalog.tokens capture.C)))), (∃ (f : c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)) → d.Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Ctx.Project (α := Catalog.Sym
       (Catalog.tokens capture.C)) c d f ∧ ∀ (a b : c.Ω (α := Catalog.Sym (Catalog.tokens capture.C))), x.fn a = x.fn b ↔ y.fn (f a) = y.fn (f b)) → ∃ (e : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym
       (Catalog.tokens capture.C))), (∃ (f : c.Ω (α := Catalog.Sym (Catalog.tokens capture.C)) → d.Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens capture.C)) c d f) ∧ (∃ (g : c.Ω
       (α := Catalog.Sym (Catalog.tokens capture.C)) → e.Ω (α := Catalog.Sym (Catalog.tokens capture.C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens capture.C)) c e g) ∧ Block.Same (α := Catalog.Sym (Catalog.tokens capture.C))
       (P := Clock.ports capture.K none) (Tape.block (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)) x.fn)) (Tape.block (α := Catalog.Sym
       (Catalog.tokens capture.C)) (Tape.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) d (OfNat.ofNat (nat_lit 1)) y.fn) (Tape.step (α := Catalog.Sym (Catalog.tokens capture.C)) e
       (OfNat.ofNat (nat_lit 0))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := contexts z
        have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q60 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q58 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage d q9) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run i)) q11 (@Rep.reidx _ q7 _ c q5 q6 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q12 :); have q57 := (fun
          (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Shot (q5 (q8.run (q14.run i))).Ω) (q16 : Rep q14.stage x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run
          (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ (fun i => q9
          (q14.run i)) q17 (@Rep.reidx _ q7 _ d q9 q10 q14) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q18 :); have q56 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Shot (q9 (q14.run
          (q20.run i))).Ω) (q22 : Rep q20.stage y q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
          (q8.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Ctx
          (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run (q14.run (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ (fun i => q9 (q14.run
          (q20.run i))) q26 (@Rep.reidx _ q7 _ d _ (@Rep.reidx _ q7 _ d q9 q10 q14) q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans c) _ x _ (fun i => q15 (q20.run i)) q27
          (@Rep.reidx _ _ _ x q15 q16 q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans d) _ y _ q21 q28 q22 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∃ f, Ctx.Project ρ.1.1.1.2 ρ.1.1.2 f ∧ ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.2.fn a = ρ.1.2.fn b ↔ ρ.2.fn (f a) = ρ.2.fn (f b)) _ _ q29 :); have q55 := (fun (q31 : Reidx q20.stage) (q32 : ∀ (i : ShelfModel.Sample), ∃ f, Ctx.Project (q5
          (q8.run (q14.run (q20.run (q31.run i))))) (q9 (q14.run (q20.run (q31.run i)))) f ∧ ∀ (a b : (q5 (q8.run (q14.run (q20.run (q31.run i))))).Ω), (q15 (q20.run (q31.run i))).fn a = (q15 (q20.run (q31.run i))).fn b ↔ (q21
          (q31.run i)).fn (f a) = (q21 (q31.run i)).fn (f b)) => have q50 := (fun (q33 : Stage z) (q34 : Reidx q31.stage) (q35 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run
          (q34.run i))))))).C))) (q36 : Rep q34.stage q33 q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q20.run (q31.run (q34.run i)))))))
          (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q23 q31) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run
          (q14.run (q20.run (q31.run (q34.run i)))))) q37 (Rep.reidx (@Rep.reidx _ q7 _ c _ q25 q31) q34) :); have q39 := (Rep.reidx (@Rep.reidx _ q7 _ d _ (@Rep.reidx _ q7 _ d _ (@Rep.reidx _ q7 _ d q9 q10 q14) q20) q31) q34 :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ (fun i => q9 (q14.run (q20.run (q31.run (q34.run i))))) q38 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.2.Ω) (scans c) _ x _ (fun i => q15 (q20.run (q31.run (q34.run i)))) q38 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x q15 q16 q20) q31) q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q7 _ d _ (fun i => q9 (q14.run (q20.run (q31.run (q34.run i))))) q42 q39 :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) q7 _ q33 _ q35 q43 q36 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans d) _ y _ (fun i => q21 (q31.run
          (q34.run i))) q44 (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q21 q22 q31) q34) :); have q46 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx
          (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.2).C)) ρ.1.2)) => Block.Same
          (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (P := Clock.ports (Frame.toPalette ρ.1.1.1.1.1.2).K none) (Tape.block (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (c := ρ.1.1.1.1.2)
          (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.1.1.2 (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.1.1.2) ρ.1.1.1.2) (Shot.fn ρ.1.1.1.2))) (Tape.block (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (c := Ctx.prod (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2 ρ.1.2) (Tape.prod (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2
          (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2) ρ.2) (Shot.fn ρ.2)) (Tape.step (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.2 (OfNat.ofNat (nat_lit 0)))))) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ q33 _ q35 q38 q36 :);
          have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ f, Ctx.Project ρ.1.2 ρ.2 f) _ _ q47 :); (Transfer.tr_and _ _ _ _ q41 (Transfer.tr_and _ _ _ _ q48 q46) :) :); have q51 := (@Transfer.tr_ex q31.stage q7 (fun i => Ctx
          (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C))) (fun (e : Stage z) => Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g)
          (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C)) (Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.2).C))) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C))) => ∃ (f : Ctx.Ω (α := Catalog.Sym
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) ρ.1.2 → Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) ρ.2), Ctx.Project (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) ρ.1.2 ρ.2 f)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) => Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Ctx
          (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) q7 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) c) d) ∧ Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym
          (Catalog.tokens (Frame.toPalette ρ.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C))) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C))) => ∃ (g : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) ρ.1.2 → Ctx.Ω
          (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) ρ.2), Ctx.Project (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) ρ.1.2 ρ.2 g) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
          (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) => Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.2).g) (Catalog.tokens
          (Frame.toPalette ρ.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g)
          (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) q7 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame)
          (fixed Frame) Transfer.Prog.empty z.f) c) e) ∧ Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C))
          (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
          (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.2).C)) ρ.1.2)) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx
          (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.2).C)) ρ.1.2)) => Block.Same
          (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (P := Clock.ports (Frame.toPalette ρ.1.1.1.1.1.2).K none) (Tape.block (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (c := ρ.1.1.1.1.2)
          (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.1.1.2 (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.1.1.2) ρ.1.1.1.2) (Shot.fn ρ.1.1.1.2))) (Tape.block (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (c := Ctx.prod (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2 ρ.1.2) (Tape.prod (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2
          (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2) ρ.2) (Shot.fn ρ.2)) (Tape.step (α := Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.2 (OfNat.ofNat (nat_lit 0)))))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens
          (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym
          (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C))) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens
          (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C))) => Shot
          (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.2).C)) ρ.1.2)) (scans d) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens
          (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens
          (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g)
          (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) => Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym
          (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C))) q7 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym
          (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g)
          (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) => Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot
          (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g)
          (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) => Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) (scans c) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.2).C))) q7
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) x) d) e) y)) (fun (i : ShelfModel.Sample) (e : Ctx (W := Catalog.Slot (g := (q2 (q4.run (q8.run (q14.run (q20.run
          (q31.run i)))))).g) (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C))) => (∃ (f : Ctx.Ω (α := Catalog.Sym
          (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q5 (q8.run (q14.run (q20.run (q31.run i))))) → Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q9
          (q14.run (q20.run (q31.run i))))), Ctx.Project (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q5 (q8.run (q14.run (q20.run (q31.run i))))) (q9 (q14.run (q20.run
          (q31.run i)))) f) ∧ (∃ (g : Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q5 (q8.run (q14.run (q20.run (q31.run i))))) → e.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run
          (q8.run (q14.run (q20.run (q31.run i)))))).C))), Ctx.Project (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q5 (q8.run (q14.run (q20.run (q31.run i))))) e g) ∧ Block.Same
          (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (P := Clock.ports (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).K none) (Tape.block (α := Catalog.Sym (Catalog.tokens (q2
          (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q5 (q8.run (q14.run (q20.run (q31.run i))))) (OfNat.ofNat (nat_lit 1))
          (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q5 (q8.run (q14.run (q20.run (q31.run i)))))) (q15 (q20.run (q31.run i)))) (Shot.fn (q15 (q20.run
          (q31.run i)))))) (Tape.block (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (Tape.prod (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C))
          (Tape.tap (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q9 (q14.run (q20.run (q31.run i)))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens
          (q2 (q4.run (q8.run (q14.run (q20.run (q31.run i)))))).C)) (q9 (q14.run (q20.run (q31.run i))))) (q21 (q31.run i))) (Shot.fn (q21 (q31.run i)))) (Tape.step (α := Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run (q14.run (q20.run
          (q31.run i)))))).C)) e (OfNat.ofNat (nat_lit 0)))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q23 q31))) q50 :);
          have q53 := (fun (q52 : ShelfModel.Sample) => q0 _ _ _ (q32 q52) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q51 q53) :) :); (Transfer.dischargeProof _ _ _ m _ q30 q55 :) :); (Transfer.discharge _ _
          (scans d) _ _ q19 q56 :) :); (Transfer.discharge _ _ (scans c) _ _ q13 q57 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q58 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q62 :)
        exact Transfer.doneClose _ _ q64); clear c d marginal x y h m; intro capture c d x y m)
    obtain ⟨f,p,q⟩ := m
    obtain ⟨e,r,t⟩ := p.split
    refine ⟨_, ⟨_,p⟩,⟨_,(Ctx.Project.snd _ _).comp (.of_reindex r)⟩, ?_⟩
    exact (Block.Same.tap r 1 x (y.fn ∘ Prod.fst) (fun a b => by rw [q,t,t]; rfl)).trans
      (.tap_fst _ _ _)
  have t := (y.recOne ω (h.project p)).prod ((h.project q).zero ω _)
  simpa using (x.recOne ω h).same t (by (suffices qqq0 : ∀ (capture : Frame) {c : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (x : Shot (c.Ω (α := Catalog.Sym
                                           (Catalog.tokens capture.C)))) {d : Ctx (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} (e : Ctx (W := Catalog.Slot (g := capture.g)
                                           (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))) (y : Shot (d.Ω (α := Catalog.Sym (Catalog.tokens capture.C)))), Block.Same (α := Catalog.Sym (Catalog.tokens capture.C))
                                           (P := Clock.ports capture.K none) (Tape.block (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)) x.fn)) (Tape.block
                                           (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) d (OfNat.ofNat (nat_lit 1)) y.fn)
                                           (Tape.step (α := Catalog.Sym (Catalog.tokens capture.C)) e (OfNat.ofNat (nat_lit 0))))) → Block.Same (α := Catalog.Sym (Catalog.tokens capture.C)) (P := Clock.ports capture.K none) (Tape.block
                                           (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) c (OfNat.ofNat (nat_lit 1)) x.fn)) (Tape.block (α := Catalog.Sym (Catalog.tokens capture.C))
                                           (Tape.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens capture.C)) d (OfNat.ofNat (nat_lit 1)) y.fn) (Tape.step (α := Catalog.Sym
                                           (Catalog.tokens capture.C)) e (OfNat.ofNat (nat_lit 0))))) from (by
                                            set_option backward.isDefEq.respectTransparency false in
                                            let qq7 := contexts z
                                            let qq40 := cold z
                                            let qq54 := Reel.step e qq40 0
                                            have qq77 := fun (qq1 : ShelfModel.Stage) => have qq75 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq73 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Ctx
                                              (Catalog.Sym (Catalog.tokens (qq2 (qq4.run i)).C))) (qq6 : Rep qq4.stage c qq5) => have qq8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run i))
                                              (@Transfer.Prog.models_empty qq4.stage) (Rep.reidx qq3 qq4) :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) qq7 _ c _ qq5 qq8 qq6 :);
                                              have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ qq9 :); have qq72 := (fun (qq11 : Reidx qq4.stage) (qq12 : (i : ShelfModel.Sample) → Shot (qq5 (qq11.run i)).Ω)
                                              (qq13 : Rep qq11.stage x qq12) => have qq70 := (fun (qq14 : Reidx qq11.stage) (qq15 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run i)))).C)))
                                              (qq16 : Rep qq14.stage d qq15) => have qq17 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq11) qq14 :); have qq18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
                                              qq2 (qq4.run (qq11.run (qq14.run i)))) (@Transfer.Prog.models_empty qq14.stage) qq17 :); have qq19 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
                                              (Catalog.tokens ρ.2.C))) _ _ qq18 :); have qq69 := (fun (qq20 : Reidx qq14.stage) (qq21 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run
                                              (qq20.run i))))).C))) (qq22 : Rep qq20.stage e qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq11.run (qq14.run
                                              (qq20.run i))))) (@Transfer.Prog.models_empty qq20.stage) (Rep.reidx qq17 qq20) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) qq7 _ d _
                                              (fun i => qq15 (qq20.run i)) qq23 (Rep.reidx qq16 qq20) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ qq24 :); have qq68 := (fun (qq26 : Reidx qq20.stage)
                                              (qq27 : (i : ShelfModel.Sample) → Shot (qq15 (qq20.run (qq26.run i))).Ω) (qq28 : Rep qq26.stage y qq27) => have qq29 := (Rep.reidx (@Rep.reidx _ qq7 _ c _ (@Rep.reidx _ qq7 _ c _
                                              (@Rep.reidx _ qq7 _ c qq5 qq6 qq11) qq14) qq20) qq26 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq11.run (qq14.run (qq20.run
                                              (qq26.run i)))))) (@Transfer.Prog.models_empty qq26.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq17 qq20) qq26) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
                                              (Catalog.tokens ρ.2.C))) qq7 _ c _ (fun i => qq5 (qq11.run (qq14.run (qq20.run (qq26.run i))))) qq30 qq29 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.2.Ω) (scans c) _ x _
                                              (fun i => qq12 (qq14.run (qq20.run (qq26.run i)))) qq31 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x qq12 qq13 qq14) qq20) qq26) :); have qq33 := (Transfer.Prog.models_push _
                                              (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq7 _ d _ (fun i => qq15 (qq20.run (qq26.run i))) qq32 (@Rep.reidx _ qq7 _ d _ (Rep.reidx qq16 qq20) qq26) :);
                                              have qq34 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) qq7 _ e _ (fun i => qq21 (qq26.run i)) qq33 (@Rep.reidx _ qq7 _ e qq21 qq22 qq26) :);
                                              have qq35 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) (scans d) _ y _ qq27 qq34 qq28 :); have qq36 := (Transfer.Prog.tr_readProp _ (fun
                                              (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.2).g) (Catalog.tokens (Frame.toPalette ρ.2).C)) (Catalog.Sym (Catalog.tokens
                                              (Frame.toPalette ρ.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.2).C)) ρ.2)) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.2).g) (Catalog.tokens
                                              (Frame.toPalette ρ.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.2).C))) × Ctx (W := Catalog.Slot (g := (Frame.toPalette ρ.1.1.1.2).g) (Catalog.tokens
                                              (Frame.toPalette ρ.1.1.1.2).C)) (Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.2).C))) × Shot (Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.2).C)) ρ.1.2)) =>
                                              Block.Same (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) (P := Clock.ports (Frame.toPalette ρ.1.1.1.1.1.2).K none) (Tape.block (α := Catalog.Sym (Catalog.tokens
                                              (Frame.toPalette ρ.1.1.1.1.1.2).C)) (c := ρ.1.1.1.1.2) (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.1.1.2 (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest
                                              (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.1.1.2) ρ.1.1.1.2) (Shot.fn ρ.1.1.1.2))) (Tape.block (α := Catalog.Sym (Catalog.tokens
                                              (Frame.toPalette ρ.1.1.1.1.1.2).C)) (c := Ctx.prod (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2 ρ.1.2) (Tape.prod (α := Catalog.Sym (Catalog.tokens
                                              (Frame.toPalette ρ.1.1.1.1.1.2).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2 (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω
                                              (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.1.2) ρ.2) (Shot.fn ρ.2)) (Tape.step (α := Catalog.Sym (Catalog.tokens (Frame.toPalette ρ.1.1.1.1.1.2).C)) ρ.1.2
                                              (OfNat.ofNat (nat_lit 0)))))) _ _ qq35 :); have qq67 := (fun (qq37 : Reidx qq26.stage) (qq38 : ∀ (i : ShelfModel.Sample), Block.Same (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run
                                              (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (P := Clock.ports (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).K none) (Tape.block (α := Catalog.Sym
                                              (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run
                                              (qq37.run i))))))).C)) (qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i)))))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run
                                              (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))) (qq12 (qq14.run (qq20.run (qq26.run (qq37.run i)))))) (Shot.fn
                                              (qq12 (qq14.run (qq20.run (qq26.run (qq37.run i)))))))) (Tape.block (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (c := Ctx.prod
                                              (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (qq15 (qq20.run (qq26.run (qq37.run i)))) (qq21 (qq26.run (qq37.run i))))
                                              (Tape.prod (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (Tape.tap (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run
                                              (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (qq15 (qq20.run (qq26.run (qq37.run i)))) (OfNat.ofNat (nat_lit 1)) (X := Shot.Dest (X := Ctx.Ω (α := Catalog.Sym (Catalog.tokens (qq2
                                              (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (qq15 (qq20.run (qq26.run (qq37.run i))))) (qq27 (qq37.run i))) (Shot.fn (qq27 (qq37.run i)))) (Tape.step
                                              (α := Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))).C)) (qq21 (qq26.run (qq37.run i))) (OfNat.ofNat (nat_lit 0)))))) =>
                                              have qq39 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _
                                              (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq17 qq20) qq26) qq37)) :); have qq41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq11.run (qq14.run
                                              (qq20.run (qq26.run (qq37.run i))))))) (@Transfer.Prog.models_empty qq37.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq17 qq20) qq26) qq37) :);
                                              have qq42 := (@Transfer.Prog.models_push qq37.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                              (fixed Frame) Transfer.Prog.empty z.f) qq40 (fun i => ⟨PUnit.unit, qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))⟩) (fun i => none) qq41 qq39 :);
                                              have qq43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 _ c _ (fun i => qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i)))))) qq42
                                              (@Rep.reidx _ qq7 _ c _ qq29 qq37) :); have qq44 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x qq12 qq13 qq14) qq20) qq26) qq37 :);
                                              have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) qq43 (@Transfer.tr_std qq37.stage ℝ 1) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω)
                                              (scans c) _ x _ (fun i => qq12 (qq14.run (qq20.run (qq26.run (qq37.run i))))) qq45 qq44 :); have qq47 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c x qq40 1) _ qq46 :);
                                              have qq48 := (@Transfer.Prog.models_push qq37.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2
                                              (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c qq40) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq40) c) (one x) (fun i => ⟨⟨⟨PUnit.unit, qq2
                                              (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))⟩, none⟩, qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i)))))⟩) (fun i => Tape.tap (qq5 (qq11.run (qq14.run (qq20.run
                                              (qq26.run (qq37.run i)))))) 1 (qq12 (qq14.run (qq20.run (qq26.run (qq37.run i))))).fn) qq43 qq47 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
                                              (Catalog.tokens ρ.2.C))) qq7 _ d _ (fun i => qq15 (qq20.run (qq26.run (qq37.run i)))) qq41 (@Rep.reidx _ qq7 _ d _ (@Rep.reidx _ qq7 _ d _ (Rep.reidx qq16 qq20) qq26) qq37) :);
                                              have qq50 := (Rep.reidx (@Rep.reidx _ qq7 _ e qq21 qq22 qq26) qq37 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 _ e _ (fun i => qq21
                                              (qq26.run (qq37.run i))) qq49 qq50 :); have qq52 := (Transfer.Prog.rep_read _ _ _ _ _ (@Stage.prod._proof_1 z d e) _ qq51 :); have qq53 := (@Transfer.Prog.models_push qq37.stage
                                              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Ctx (Catalog.Sym
                                              (Catalog.tokens ρ.1.1.1.2.C))) qq7 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2
                                              (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c qq40) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq40) c) (one x)) (Stage.prod d e) (fun i =>
                                              ⟨⟨⟨⟨PUnit.unit, qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))⟩, none⟩, qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i)))))⟩, Tape.tap (qq5 (qq11.run (qq14.run
                                              (qq20.run (qq26.run (qq37.run i)))))) 1 (qq12 (qq14.run (qq20.run (qq26.run (qq37.run i))))).fn⟩) (fun i => Ctx.prod (qq15 (qq20.run (qq26.run (qq37.run i)))) (qq21 (qq26.run
                                              (qq37.run i)))) qq48 qq52 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 _ d _ (fun i => qq15 (qq20.run (qq26.run (qq37.run i)))) qq42
                                              (@Rep.reidx _ qq7 _ d _ (@Rep.reidx _ qq7 _ d _ (Rep.reidx qq16 qq20) qq26) qq37) :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq7 _ e _
                                              (fun i => qq21 (qq26.run (qq37.run i))) qq55 qq50 :); have qq57 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z d y qq40 1) _ (@Transfer.Prog.models_push _ _ _ _ _ y _ _
                                              (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ qq55 (@Transfer.tr_std qq37.stage ℝ 1)) (@Rep.reidx _ _ _ y qq27 qq28 qq37)) :); have qq58 := (@Transfer.Prog.models_push qq37.stage
                                              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Tape ρ.1.2
                                              (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes d qq40) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx
                                              (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq40) d) e) (one y) (fun i =>
                                              ⟨⟨⟨⟨PUnit.unit, qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))⟩, none⟩, qq15 (qq20.run (qq26.run (qq37.run i)))⟩, qq21 (qq26.run (qq37.run i))⟩) (fun i => Tape.tap (qq15
                                              (qq20.run (qq26.run (qq37.run i)))) 1 (qq27 (qq37.run i)).fn) qq56 qq57 :); have qq59 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.step._proof_1 z e qq40 0) _
                                              (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq7 _ e _ _ qq42 qq50) (@Transfer.tr_std _ ℝ _)) :); have qq60 := (@Transfer.Prog.models_push qq37.stage
                                              ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2
                                              (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes e qq40) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx
                                              (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes d qq40) (Transfer.Prog.push
                                              ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) qq7 (Transfer.Prog.push
                                              ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq40) d) e) (one y)) qq54 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run
                                              (qq37.run i))))))⟩, none⟩, qq15 (qq20.run (qq26.run (qq37.run i)))⟩, qq21 (qq26.run (qq37.run i))⟩, Tape.tap (qq15 (qq20.run (qq26.run (qq37.run i)))) 1 (qq27 (qq37.run i)).fn⟩) (fun i =>
                                              Tape.step (qq21 (qq26.run (qq37.run i))) 0) qq58 qq59 :); have qq61 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.prod._proof_1 z d e qq40 (one y) qq54) _ qq60 :);
                                              have qq62 := (@Transfer.Prog.models_push qq37.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2
                                              (Clock.ports ρ.1.1.2.K ρ.1.2)) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes (Stage.prod d e) qq40) (Transfer.Prog.push
                                              ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Ctx (Catalog.Sym
                                              (Catalog.tokens ρ.1.1.1.2.C))) qq7 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2
                                              (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes c qq40) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq7 (Transfer.Prog.push
                                              ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) qq40) c) (one x)) (Stage.prod d e)) (Reel.prod
                                              (one y) qq54) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq2 (qq4.run (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i))))))⟩, none⟩, qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i)))))⟩, Tape.tap
                                              (qq5 (qq11.run (qq14.run (qq20.run (qq26.run (qq37.run i)))))) 1 (qq12 (qq14.run (qq20.run (qq26.run (qq37.run i))))).fn⟩, Ctx.prod (qq15 (qq20.run (qq26.run (qq37.run i)))) (qq21 (qq26.run
                                              (qq37.run i)))⟩) (fun i => Tape.prod (Tape.tap (qq15 (qq20.run (qq26.run (qq37.run i)))) 1 (qq27 (qq37.run i)).fn) (Tape.step (qq21 (qq26.run (qq37.run i))) 0)) qq53 qq61 :);
                                              have qq63 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Same (Tape.block ρ.1.1.2) (Tape.block ρ.2)) _ _ qq62 :); have qq65 := (fun (qq64 : ShelfModel.Sample) => qqq0 _ _ _ _ (qq38 qq64) :);
                                              (Transfer.doneBase qq37.stage _ (Transfer.finish _ _ qq63 qq65) :) :); (Transfer.dischargeProof _ _ _ s _ qq36 qq67 :) :); (Transfer.discharge _ _ (scans d) _ _ qq25 qq68 :) :);
                                              (Transfer.discharge _ _ qq7 _ _ qq19 qq69 :) :); (Transfer.discharge _ _ qq7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                              (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq3 qq4) qq11))) qq70 :) :); (Transfer.discharge _ _ (scans c) _ _ qq10 qq72 :) :); (Transfer.discharge _ _ qq7 _ _
                                              (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ z.f _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq73 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq75 :)
                                            exact Transfer.doneClose _ _ qq77); clear c d marginal x y h m e p q s t; intro capture c x d e y s); exact s)

private theorem local_pair {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} (h : p.LocalCore c)
    (x y z : Shot c.Ω) (hx : ∀ a b, y a = y b → z a = z b → x a = x b) :
    p.ent c x ≤ p.ent c y + p.ent c z := by
  apply h.merge (v := none) (x := .tap c 1 y) (y := .tap c 1 z) (z := .tap c 1 x)
  apply (Tape.tap_pair _ _ _ _).down
  rw [Tape.tap_scene c 1 x]
  refine Test.add_le.mpr ⟨Tape.zero_le_tap ..,Test.exact_le.mpr ?_⟩
  intro a b e
  obtain ⟨u,v⟩ := Prod.mk.inj (e.eq (f := fun v => (y v,z v)) (Tape.tap_read ..))
  exact hx a b u v

set_option maxHeartbeats 4000000 in
theorem pair_le (x y z' : Scan c) (hc : c.Sound)
    (e : (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Shot (delta% ρ.2).Ω) × Shot (delta% (delta% ρ.1).2).Ω) × Shot (delta% (delta% (delta% ρ.1).1).2).Ω)
      (fun ρ => ∀ (a b : (delta% (delta% (delta% (delta% ρ.1).1).1).2).Ω), (delta% (delta% (delta% ρ.1).1).2).fn a = (delta% (delta% (delta% ρ.1).1).2).fn b → (delta% (delta% ρ.1).2).fn a = (delta% (delta% ρ.1).2).fn b → (delta% ρ.2).fn a = (delta% ρ.2).fn b)
      (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Shot (delta% ρ.2).Ω) × Shot (delta% (delta% ρ.1).2).Ω) (fun ρ => Shot (delta% (delta% (delta% ρ.1).1).2).Ω) (scans c)
      (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Shot (delta% ρ.2).Ω) (fun ρ => Shot (delta% (delta% ρ.1).2).Ω) (scans c) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Shot (delta% ρ.2).Ω) (scans c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C)))
      (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) y) z') x))) :
    x.h ω ≤ y.h ω + z'.h ω := by
  refine (x.recOne ω hc).stitch (y.recOne ω hc) (z'.recOne ω hc) ?_
  (suffices q0 : ∀ (F : Frame) {c : Ctx (Catalog.Sym (Catalog.tokens F.C))} (y z' x : Shot c.Ω), (∀ (a b : c.Ω), y.fn a = y.fn b → z'.fn a = z'.fn b → x.fn a = x.fn b) → ∀ (w : Oracle.World), Window F c w → (fun w => Db.fare
     (F.reader.table w) none (Tape.tap c 1 x.fn)) w ≤ (fun w => Db.fare (F.reader.table w) none (Tape.tap c 1 y.fn)) w + (fun w => Db.fare (F.reader.table w) none (Tape.tap c 1 z'.fn)) w from (by
      set_option backward.isDefEq.respectTransparency false in
      let q15 := scans c
      let q46 := fixed ℝ
      let q47 := cold z
      have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q94 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q92 := (fun
        (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
        (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q10 :); have q91 := (fun (q12 : Reidx q6.stage) (q13 : (i : ShelfModel.Sample) → Shot (q7 (q12.run i)).Ω)
        (q14 : Rep q12.stage y q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q12.run i)) q16 (@Rep.reidx _ _ _ c q7 q8 q12) :);
        have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q17 :); have q90 := (fun (q19 : Reidx q12.stage) (q20 : (i : ShelfModel.Sample) → Shot (q7 (q12.run (q19.run i))).Ω) (q21 : Rep q19.stage z' q20) =>
        have q22 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q19.run i)))))
        (@Transfer.Prog.models_empty q19.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q12.run (q19.run i))) q23 (Rep.reidx
        (@Rep.reidx _ _ _ c q7 q8 q12) q19) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q24 :); have q89 := (fun (q26 : Reidx q19.stage) (q27 : (i : ShelfModel.Sample) → Shot (q7 (q12.run (q19.run
        (q26.run i)))).Ω) (q28 : Rep q26.stage x q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q19.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage)
        (@Rep.reidx _ _ _ z.f _ q22 q26) :); have q30 := (Rep.reidx (Rep.reidx (@Rep.reidx _ _ _ c q7 q8 q12) q19) q26 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _
        (fun i => q7 (q12.run (q19.run (q26.run i)))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.2.Ω) q15 _ y _ (fun i => q13 (q19.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q14 q19) q26) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) q15 _ z' _ (fun i => q20 (q26.run i)) q32 (@Rep.reidx _ q15 _ z' q20 q21 q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Shot ρ.1.1.2.Ω) q15 _ x _ q27 q33 q28 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (a b : ρ.1.1.1.2.Ω), ρ.1.1.2.fn a = ρ.1.1.2.fn b → ρ.1.2.fn a = ρ.1.2.fn b → ρ.2.fn a = ρ.2.fn b) _ _ q34 :); have q88 := (fun
        (q36 : Reidx q26.stage) (q37 : ∀ (i : ShelfModel.Sample) (a b : (q7 (q12.run (q19.run (q26.run (q36.run i))))).Ω), (q13 (q19.run (q26.run (q36.run i)))).fn a = (q13 (q19.run (q26.run (q36.run i)))).fn b → (q20 (q26.run
        (q36.run i))).fn a = (q20 (q26.run (q36.run i))).fn b → (q27 (q36.run i)).fn a = (q27 (q36.run i)).fn b) =>
        have q83 : (∀ (q38 : Obj.El Oracle.Worlds), ∀ (q39 : Reidx q36.stage), ∀ (q40 : ShelfModel.Sample → Oracle.World), (Rep q39.stage q38 q40) → @Transfer.Tr q39.stage (window c q38 → Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ)
          (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q46 (Transfer.Prog.push Unit (fun ρ => ℝ) q46 Transfer.Prog.empty (ieval (Reel.reader (one x)) q38)) (ieval (Reel.reader (one y)) q38 + ieval
          (Reel.reader (one z')) q38))) (fun (i : ShelfModel.Sample) => (@Window (@Sigma.snd Unit (fun ρ => Frame) (@Sigma.fst ((_ : Unit) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst
          ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))⟩, q7 (q12.run (q19.run (q26.run (q36.run
          (q39.run i)))))⟩, q40 i⟩)))) (@Sigma.snd ((_ : Unit) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (@Sigma.fst ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World)
          (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))⟩, q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))⟩, q40 i⟩))) (@Sigma.snd ((ρ : (_ : Unit) × Frame) × Ctx (Catalog.Sym
          (Catalog.tokens ρ.snd.C))) (fun ρ => Oracle.World) (⟨⟨⟨(), q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))⟩, q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))⟩, q40 i⟩))) → @LE.le ℝ _ (@Sigma.snd Unit
          (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run
          (q39.run i)))))) 1 (q27 (q36.run (q39.run i))).fn)⟩, Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run
          (q39.run i)))))) 1 (q13 (q19.run (q26.run (q36.run (q39.run i))))).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run
          (q36.run (q39.run i)))))) 1 (q20 (q26.run (q36.run (q39.run i)))).fn)⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table
          (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q27 (q36.run (q39.run i))).fn)⟩, Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none
          (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q13 (q19.run (q26.run (q36.run (q39.run i))))).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table
          (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q20 (q26.run (q36.run (q39.run i)))).fn)⟩)))) := (fun (q38 : Obj.El Oracle.Worlds) (q39 : Reidx q36.stage)
        (q40 : ShelfModel.Sample → Oracle.World) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run
        (q39.run i)))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q22 q26) q36) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) q42 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ q30 q36) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        Oracle.World) Oracle.Worlds _ q38 _ q40 q43 q41 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q44 :); have q48 := (@ieval._proof_1 Oracle.Worlds q46 (Reel.reader (one x)) q38 :);
        have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q42 :); have q50 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47 (fun i =>
        ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))⟩, q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))⟩) (fun i => none) q43 q49 :); have q51 := (@Transfer.Prog.models_push q39.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q47 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run
        (q39.run i)))))))⟩) (fun i => none) q42 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) q51
        (Rep.reidx (@Rep.reidx _ _ _ c _ q30 q36) q39) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ 1 _ (fun i => 1) q52 (@Transfer.tr_std q39.stage ℝ 1) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Shot ρ.1.2.Ω) q15 _ x _ (fun i => q27 (q36.run (q39.run i))) q53 (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x q27 q28 q36) q39) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c x q47 1) _ q54 :);
        have q56 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q47)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47) (one x) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))⟩, q7 (q12.run
        (q19.run (q26.run (q36.run (q39.run i)))))⟩, none⟩) (fun i => Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q27 (q36.run (q39.run i))).fn) q50 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Reel.reader._proof_1 z c q47 (one x)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q39.stage)
        (@Transfer.tr_std q39.stage Type Oracle.World) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q46 _ (fun i => ℝ) q58 (@Transfer.tr_std q39.stage Type ℝ) :);
        have q60 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q46) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q46) (Reel.reader (one x)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run
        (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table w) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q27 (q36.run (q39.run i))).fn)) q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q38 _ q40 q60 q41 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (ieval (Reel.reader (one x)) q38) _ (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run
        (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q27 (q36.run (q39.run i))).fn)) (@Transfer.Prog.models_empty q39.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q61) :); let q63 := (ieval (Reel.reader (one y)) q38 :); let q64 := (ieval (Reel.reader (one z')) q38 :); have q65 := (@ieval._proof_1 Oracle.Worlds q46 (Reel.reader (one y)) q38 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c y q47 1) _ (@Transfer.Prog.models_push _ _ _ q15 _ y _ _ q53 (@Rep.reidx _ q15 _ y _ (@Rep.reidx _ q15 _ y _ (Rep.reidx (Rep.reidx q14 q19) q26) q36) q39)) :);
        have q67 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q47)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47) (one y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))⟩, q7 (q12.run
        (q19.run (q26.run (q36.run (q39.run i)))))⟩, none⟩) (fun i => Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q13 (q19.run (q26.run (q36.run (q39.run i))))).fn) q50 q66 :);
        have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q47 (one y)) _ q67 :); have q69 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q46)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q46) (Reel.reader (one y)) (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table w) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q13 (q19.run
        (q26.run (q36.run (q39.run i))))).fn)) q59 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q38 _ q40 q69 q41 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ q63 _ (fun i => Db.fare
        ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q13 (q19.run (q26.run (q36.run (q39.run i))))).fn))
        (@Transfer.Prog.models_empty q39.stage) (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q70) :); have q72 := (@ieval._proof_1 Oracle.Worlds q46 (Reel.reader (one z')) q38 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Shot ρ.1.2.Ω) q15 _ z' _ (fun i => q20 (q26.run (q36.run (q39.run i)))) q53 (@Rep.reidx _ q15 _ z' _ (@Rep.reidx _ q15 _ z' _ (@Rep.reidx _ q15 _ z' q20 q21 q26) q36) q39) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _
        (@tap._proof_1 z c z' q47 1) _ q73 :); have q75 := (@Transfer.Prog.models_push q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q47) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47) (one z') (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q19.run (q26.run
        (q36.run (q39.run i)))))))⟩, q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))⟩, none⟩) (fun i => Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q20 (q26.run (q36.run (q39.run i)))).fn) q50 q74 :);
        have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q47 (one z')) _ q75 :); have q77 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds q46)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) q46) (Reel.reader (one z')) (fun i =>
        ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table w) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q20 (q26.run
        (q36.run (q39.run i)))).fn)) q59 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q38 _ q40 q77 q41 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ q64 _ (fun i => Db.fare ((q2
        (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q20 (q26.run (q36.run (q39.run i)))).fn)) q71
        (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q78) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q63 q64) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q46 _ (q63 + q64) _
        (fun i => Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q13 (q19.run (q26.run (q36.run
        (q39.run i))))).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run (q39.run i)))))))).reader.table (q40 i)) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run (q39.run i)))))) 1 (q20 (q26.run (q36.run
        (q39.run i)))).fn)) q62 q80 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q81 :); (Transfer.tr_arrow (window c q38) _ _ _ q45 q82 :) :); have q84 := (@Transfer.tr_all q36.stage Oracle.Worlds (fun i =>
        Oracle.World) (fun w => window c w → ieval (Reel.reader (one x)) w ≤ ieval (Reel.reader (one y)) w + ieval (Reel.reader (one z')) w) (fun i w => Window (q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run i))))))) (q7 (q12.run
        (q19.run (q26.run (q36.run i))))) w → Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run i))))))).reader.table w) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run i))))) 1 (q27 (q36.run i)).fn) ≤ Db.fare ((q2
        (q4.run (q6.run (q12.run (q19.run (q26.run (q36.run i))))))).reader.table w) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run i))))) 1 (q13 (q19.run (q26.run (q36.run i)))).fn) + Db.fare ((q2 (q4.run (q6.run (q12.run (q19.run
        (q26.run (q36.run i))))))).reader.table w) none (Tape.tap (q7 (q12.run (q19.run (q26.run (q36.run i))))) 1 (q20 (q26.run (q36.run i))).fn)) (@Transfer.tr_std q36.stage Type Oracle.World) q83 :); have q86 := (fun
        (q85 : ShelfModel.Sample) => q0 _ _ _ _ (q37 q85) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q84 q86) :) :); (Transfer.dischargeProof _ _ _ e _ q35 q88 :) :); (Transfer.discharge _ _ q15 _ _ q25 q89 :) :);
        (Transfer.discharge _ _ q15 _ _ q18 q90 :) :); (Transfer.discharge _ _ q15 _ _ q11 q91 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q92 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q96 :)
      exact Transfer.doneClose _ _ q98); clear c pair_le x y z' hc e; intro F c y z' x e); exact fun _ h => local_pair h.db.toLocalCore _ _ _ e

private theorem local_many {W : Type} {α : W → Type} {c : Ctx α} {K : Clock}
    {p : Db α K} (h : p.LocalCore c) {I : Type} (y : I → Shot c.Ω)
    (s : Finset I) (x : Shot c.Ω)
    (hx : ∀ a b, (∀ i ∈ s, (y i) a = (y i) b) → x a = x b) :
    p.ent c x ≤ ∑ i ∈ s, p.ent c (y i) := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have e := Tape.step_stitch (P := Clock.dry) (Q := Clock.dry) c 0 0 0 (by simp)
    rw [Finset.sum_empty, show (0:ℝ) = p.fare none (0 : Tape c _) + p.fare none (0 : Tape c _) from
      by simp [h.fare_zero]]
    apply h.merge (z := .tap c 1 x)
    apply e.down
    rw [Tape.tap_scene]
    exact Test.add_le.mpr ⟨le_rfl,Test.exact_le.mpr (fun _ _ _ => hx _ _ (by simp))⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    let z : Shot c.Ω := ⟨∀ j : s, (y j).Dest, fun a j => y j a⟩
    refine le_trans (local_pair h x (y i) z ?_) (add_le_add le_rfl (ih z ?_))
    · intro a b u v; apply hx; intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact u
      · exact congrFun v ⟨j,hj⟩
    · exact fun a b l => funext fun j => l _ j.property

variable {I : Obj.{0}} [HFinite I] [z.G.Small I]

set_option maxHeartbeats 4000000 in
/-- Entropy subadditivity for small joint reads. -/
theorem many_le (x : Scan c) (y : I ⟶ᵢ scans c) (hc : c.Sound)
    (e : (Transfer.Prog.readProp ((ρ : (ρ : (_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Type) × ((delta% ρ.2) → Shot (delta% (delta% ρ.1).2).Ω)) × Shot (delta% (delta% (delta% ρ.1).1).2).Ω)
      (fun ρ => ∀ (a b : (delta% (delta% (delta% (delta% ρ.1).1).1).2).Ω), (∀ (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i).fn a = ((delta% (delta% ρ.1).2) i).fn b) → (delta% ρ.2).fn a = (delta% ρ.2).fn b)
      (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Type) × ((delta% ρ.2) → Shot (delta% (delta% ρ.1).2).Ω)) (fun ρ => Shot (delta% (delta% (delta% ρ.1).1).2).Ω)
      (scans c) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Type) (fun ρ => (delta% ρ.2) → Shot (delta% (delta% ρ.1).2).Ω) (Arr I (scans c)) (Transfer.Prog.push
      ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C)))
      (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) I) y) x))) :
    x.h ω ≤ Scale.sum (fun i => h ω (y i)) := by
  let r := opack fun i => (one (y i)).reader
  have t : ∀ i, Reads z ω (r i) (h ω (y i)) := fun i => by
    rw [show r i = (one (y i)).reader from by (suffices q0 : ∀ {I : Type} (capture : Frame) {c : Ctx (Catalog.Sym (Catalog.tokens capture.C))} (y : I → Shot c.Ω) (i : I), (fun i w => Db.fare (capture.reader.table w) none (Tape.tap c 1
                                                 (y i).fn)) i = fun w => Db.fare (capture.reader.table w) none (Tape.tap c 1 (y i).fn) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q13 := scans c
                                                  let q31 := cold z
                                                  have q86 := fun (q1 : ShelfModel.Stage) => have q84 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q82 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) =>
                                                    have q80 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q4 (q6.run i)).C))) (q8 : Rep q6.stage c q7) => have q9 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
                                                    (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                                    Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Shot (q7 i).Ω) q9 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q79 := (fun
                                                    (q16 : Reidx q6.stage) (q17 : (i : ShelfModel.Sample) → q2 (q6.run (q16.run i)) → Shot (q7 (q16.run i)).Ω) (q18 : Rep q16.stage y q17) => have q77 := (fun (q19 : Reidx q16.stage)
                                                    (q20 : (i : ShelfModel.Sample) → q2 (q6.run (q16.run (q19.run i)))) (q21 : Rep q19.stage i q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                    (fun i => q2 (q6.run (q16.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q16) q19) :); have q23 := (Transfer.Prog.models_push _
                                                    (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type Oracle.World) :);
                                                    have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q23 (@Transfer.tr_std q19.stage Type ℝ) :);
                                                    have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Read _ (fun i =>
                                                    Oracle.World → ℝ) q22 q25 :); have q52 := (fun (q27 : Obj.El I) (q28 : Reidx q19.stage) (q29 : (i : ShelfModel.Sample) → q2 (q6.run (q16.run (q19.run (q28.run i)))))
                                                    (q30 : Rep q28.stage q27 q29) => have q32 := (@Reel.reader._proof_1 z c q31 (one (ieval y q27)) :); have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q6) q16) q19) q28 :);
                                                    have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run (q16.run (q19.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) q33 :);
                                                    have q35 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q16.run (q19.run (q28.run i)))) q34 (@Rep.reidx _ _ _ c _
                                                    (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q7 q8 q16) q19) q28) :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q34 :);
                                                    have q37 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push
                                                    ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q31
                                                    (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q16.run (q19.run (q28.run i))))⟩, q7 (q16.run (q19.run (q28.run i)))⟩) (fun i => none) q35 q36 :); have q38 := (@Transfer.Prog.models_push q28.stage
                                                    ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q31 (fun i => ⟨PUnit.unit, q4 (q6.run
                                                    (q16.run (q19.run (q28.run i))))⟩) (fun i => none) q34 q36 :); have q39 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q7 q8 q16) q19) q28 :);
                                                    have q40 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q7 (q16.run (q19.run (q28.run i)))) q38 q39 :);
                                                    have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q40 (@Transfer.tr_std q28.stage ℝ 1) :); have q42 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q3 q6) q16) q19) q28 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q6.run (q16.run (q19.run (q28.run i)))))
                                                    (@Transfer.Prog.models_empty q28.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q35 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                                    (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Shot (q7 (q16.run (q19.run (q28.run i)))).Ω) q43 q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q13) _ y _
                                                    (fun i => q17 (q19.run (q28.run i))) q45 (Rep.reidx (@Rep.reidx _ _ _ y q17 q18 q19) q28) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q27 _ q29 q46 q30 :);
                                                    have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q13 y q27) _ q47 :); have q49 := (@Transfer.Prog.models_push q28.stage
                                                    ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q13 (Transfer.Prog.push
                                                    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                    ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
                                                    (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q31) c) 1) (ieval y q27) (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q6.run (q16.run (q19.run
                                                    (q28.run i))))⟩, none⟩, q7 (q16.run (q19.run (q28.run i)))⟩, 1⟩) (fun i => q17 (q19.run (q28.run i)) (q29 i)) q41 q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c
                                                    (ieval y q27) q31 1) _ q49 :); have q51 := (@Transfer.Prog.models_push q28.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V)
                                                    (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q31) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
                                                    (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                    (fixed Frame) Transfer.Prog.empty z.f) c) q31) (one (ieval y q27)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q6.run (q16.run (q19.run (q28.run i))))⟩, q7 (q16.run (q19.run (q28.run i)))⟩, none⟩)
                                                    (fun i => Tape.tap (q7 (q16.run (q19.run (q28.run i)))) 1 (q17 (q19.run (q28.run i)) (q29 i)).fn) q37 q50 :); (Transfer.Prog.rep_read _ _ _ _ _ q32 _ q51 :) :);
                                                    have q53 := (opack_rep _ Oracle.Read (fun i => Reel.reader (one (ieval y i))) _ _ (fun i i_1 w => Db.fare ((q4 (q6.run (q16.run (q19.run i)))).reader.table w) none (Tape.tap (q7 (q16.run
                                                    (q19.run i))) 1 (q17 (q19.run i) i_1).fn)) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q16) q19) q25 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
                                                    (Arr I Oracle.Read) _ r _ (fun i i_1 w => Db.fare ((q4 (q6.run (q16.run (q19.run i)))).reader.table w) none (Tape.tap (q7 (q16.run (q19.run i))) 1 (q17 (q19.run i) i_1).fn)) q26 q53 :);
                                                    have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q20 q54 q21 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Oracle.Read r i) _ q55 :);
                                                    have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q6.run (q16.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
                                                    (Rep.reidx q5 q6) q16) q19) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q16.run (q19.run i))) q57
                                                    (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q7 q8 q16) q19) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q57 :); have q60 := (@Transfer.Prog.models_push q19.stage
                                                    ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
                                                    (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q31 (fun i => ⟨⟨PUnit.unit, q4 (q6.run (q16.run
                                                    (q19.run i)))⟩, q7 (q16.run (q19.run i))⟩) (fun i => none) q58 q59 :); have q61 := (@Transfer.Prog.models_push q19.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q31 (fun i => ⟨PUnit.unit, q4 (q6.run (q16.run (q19.run i)))⟩) (fun i => none) q57 q59 :);
                                                    have q62 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q7 (q16.run (q19.run i))) q61 (Rep.reidx
                                                    (@Rep.reidx _ _ _ c q7 q8 q16) q19) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q62 (@Transfer.tr_std q19.stage ℝ 1) :);
                                                    have q64 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q13 _ (fun i => Shot (q7 (q16.run (q19.run i))).Ω) q22
                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I q13) _ y _ (fun i => q17 (q19.run i)) q64 (Rep.reidx q18 q19) :);
                                                    have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q20 q65 q21 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q13 y i) _ q66 :);
                                                    have q68 := (@Transfer.Prog.models_push q19.stage ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q13
                                                    (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                    ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
                                                    (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q31) c) 1) (ieval y i) (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q6.run (q16.run
                                                    (q19.run i)))⟩, none⟩, q7 (q16.run (q19.run i))⟩, 1⟩) (fun i => q17 (q19.run i) (q20 i)) q63 q67 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c
                                                    (ieval y i) q31 1) _ q68 :); have q70 := (@Transfer.Prog.models_push q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ =>
                                                    Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q31) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z)
                                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                    (fixed Frame) Transfer.Prog.empty z.f) c) q31) (one (ieval y i)) (fun i => ⟨⟨⟨PUnit.unit, q4 (q6.run (q16.run (q19.run i)))⟩, q7 (q16.run (q19.run i))⟩, none⟩) (fun i => Tape.tap (q7
                                                    (q16.run (q19.run i))) 1 (q17 (q19.run i) (q20 i)).fn) q60 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q31 (one (ieval y i))) _ q70 :);
                                                    have q72 := (Transfer.tr_eq _ _ (ieval r i) (Reel.reader (one (ieval y i))) _ _ q56 q71 :); have q75 := (fun (q73 : ShelfModel.Sample) => @q0 (q2 (q6.run (q16.run (q19.run q73)))) (q4
                                                    (q6.run (q16.run (q19.run q73)))) (q7 (q16.run (q19.run q73))) (q17 (q19.run q73)) (q20 q73) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q72 q75) :) :);
                                                    (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q6) q16) q77 :) :); (Transfer.discharge _ _ (Arr I q13) _ _ q15 q79 :) :); (Transfer.discharge _ _ (contexts z) _ _
                                                    (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q4 (@Transfer.Prog.models_empty q1) q5)) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q1 (Type 2) Frame) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q84 :)
                                                  exact Transfer.doneClose _ _ q86); rename_i qc1 qc0; clear c I qc1 qc0 many_le x y hc e r i; intro I capture c y i); rfl]
    exact (recOne ω (y i) hc).reads
  refine (x.recOne ω hc).reads.le (reads_sum r t) hc.on ?_
  (suffices q0 : ∀ (F : Frame), ∀ {x14 : Ctx (Catalog.Sym
     (Catalog.tokens F.C))}, ∀ {x15 : Type}, ∀ (x16 : x15 → Shot x14.Ω), ∀ (x17 : Shot x14.Ω), (∀ (a b : x14.Ω), (∀ (i : x15), (x16 i).fn a = (x16 i).fn b) → x17.fn a = x17.fn b) → ∀ [x19 : Finite x15], ∀ (w : Oracle.World), (Window F x14 w) → @LE.le ℝ _
     ((fun w => Db.fare (F.reader.table w) none (Tape.tap x14 1 x17.fn)) w) ((fun (w : Oracle.World) => @FMeasure.eval x15 (@FMeasure.count x15 (@Finset.univ x15 (@Fintype.ofFinite x15 (HFinset.univ._proof_1 (@Subtype.mk
     (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finite ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit x15) x19))))) fun (i : x15) => (fun (i : x15)
     (w : Oracle.World) => @Db.fare (@Catalog.Slot F.g (@Catalog.tokens F.g F.C)) (@Catalog.Sym F.g (@Catalog.tokens F.g F.C)) x14 F.K (@Reader.table F.toPalette F.extra F.book F.reader w) (@none F.K.V) (@Tape.tap (@Catalog.Slot F.g
     (@Catalog.tokens F.g F.C)) (@Catalog.Sym F.g (@Catalog.tokens F.g F.C)) (Clock.ports F.K (@none F.K.V)) x14 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Shot.Dest (@Ctx.Ω (@Catalog.Slot F.g
     (@Catalog.tokens F.g F.C)) (@Catalog.Sym F.g (@Catalog.tokens F.g F.C)) x14) (x16 i)) (@Shot.fn (@Ctx.Ω (@Catalog.Slot F.g (@Catalog.tokens F.g F.C)) (@Catalog.Sym F.g (@Catalog.tokens F.g F.C)) x14) (x16 i)))) i w) w) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _
      let q15 := scans c
      let q47 := cold z
      have q65 := @Oracle.blend._proof_1 I (HMeasure.count (HFinset.univ I)) r
      have q121 := fun (q1 : ShelfModel.Stage) => have q119 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q117 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q115 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q6.run i))).C))) (q8 : Rep q6.stage c q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
        (contexts z) _ c _ q7 q12 q8 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shot ρ.2.Ω) _ _ q13 :); have q113 := (fun (q9 : ShelfModel.Sample → Type) (q10 : Rep q6.stage I q9) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q9 (@Transfer.Prog.models_empty q6.stage) q10 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Shot (q7 i).Ω) q11 q14 :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q112 := (fun (q18 : Reidx q6.stage) (q19 : (i : ShelfModel.Sample) → q9 (q18.run i) → Shot (q7 (q18.run i)).Ω) (q20 : Rep q18.stage y q19) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q18.run i)) q21 (@Rep.reidx _ _ _ c q7 q8 q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shot ρ.2.Ω) _ _ q22 :); have q111 := (fun (q24 : Reidx q18.stage) (q25 : (i : ShelfModel.Sample) → Shot (q7 (q18.run (q24.run i))).Ω) (q26 : Rep q24.stage x q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q6) q18) q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q18.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q18.run (q24.run i))) q28 (Rep.reidx (@Rep.reidx _ _ _ c q7 q8 q18) q24) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q9 (q18.run (q24.run i))) q29 (Rep.reidx (Rep.reidx q10 q18) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Shot ρ.1.2.Ω) (Arr I q15) _ y _ (fun i => q19 (q24.run i)) q30 (@Rep.reidx _ _ _ y q19 q20 q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.1.2.Ω) q15 _ x _ q25 q31 q26 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (a b : ρ.1.1.1.2.Ω), (∀ (i : ρ.1.1.2), (ρ.1.2 i).fn a = (ρ.1.2 i).fn b) → ρ.2.fn a = ρ.2.fn b) _ _ q32 :); have q110 := (fun (q34 : Reidx q24.stage)
        (q35 : ∀ (i : ShelfModel.Sample) (a b : (q7 (q18.run (q24.run (q34.run i)))).Ω), (∀ (i_1 : q9 (q18.run (q24.run (q34.run i)))), (q19 (q24.run (q34.run i)) i_1).fn a = (q19 (q24.run (q34.run i)) i_1).fn b) → (q25
        (q34.run i)).fn a = (q25 (q34.run i)).fn b) => have q36 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q10 q18) q24) q34))) :); have q109 := (fun (q37 : Reidx q34.stage) (q38 : ∀ (i : ShelfModel.Sample), Finite (q9 (q18.run (q24.run (q34.run (q37.run i)))))) => have q104 := (fun
        (q39 : Obj.El Oracle.Worlds) (q40 : Reidx q37.stage) (q41 : ShelfModel.Sample → Oracle.World) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
        (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ q27 q34) q37) q40) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) q43 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _
        (@Rep.reidx _ _ _ c _ (Rep.reidx (@Rep.reidx _ _ _ c q7 q8 q18) q24) q34) q37) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ q39 _ q41 q44 q42 :); have q46 := (Transfer.Prog.tr_readProp _
        (fun ρ => Window ρ.1.1.2 ρ.1.2 ρ.2) _ _ q45 :); have q48 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (Reel.reader (one x)) q39 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q43 :);
        have q50 := (@Transfer.Prog.models_push q40.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run
        (q40.run i)))))))⟩, q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))⟩) (fun i => none) q44 q49 :); have q51 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q47 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))⟩) (fun i => none) q43 q49 :);
        have q52 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (Rep.reidx (@Rep.reidx _ _ _ c q7 q8 q18) q24) q34) q37) q40 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
        (contexts z) _ c _ (fun i => q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) q51 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q53 (@Transfer.tr_std q40.stage ℝ 1) :);
        have q55 := (Transfer.Prog.models_push _ (fun ρ => Shot ρ.1.2.Ω) q15 _ x _ (fun i => q25 (q34.run (q37.run (q40.run i)))) q54 (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x _ (@Rep.reidx _ q15 _ x q25 q26 q34) q37) q40) :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c x q47 1) _ q55 :); have q57 := (@Transfer.Prog.models_push q40.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q47) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47) (one x) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))⟩, q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))⟩, none⟩) (fun i => Tape.tap (q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) 1
        (q25 (q34.run (q37.run (q40.run i)))).fn) q50 q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z c q47 (one x)) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q40.stage) (@Transfer.tr_std q40.stage Type Oracle.World) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q59 (@Transfer.tr_std q40.stage Type ℝ) :); have q61 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds
        (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (Reel.reader
        (one x)) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))).reader.table w) none (Tape.tap (q7 (q18.run (q24.run (q34.run (q37.run
        (q40.run i)))))) 1 (q25 (q34.run (q37.run (q40.run i)))).fn)) q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q39 _ q41 q61 q42 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (ieval (Reel.reader (one x)) q39) _ (fun i => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))).reader.table (q41 i)) none (Tape.tap (q7 (q18.run (q24.run (q34.run (q37.run
        (q40.run i)))))) 1 (q25 (q34.run (q37.run (q40.run i)))).fn)) (@Transfer.Prog.models_empty q40.stage) (Transfer.Prog.rep_read _ _ _ _ _ q48 _ q62) :); have q64 := (@ieval._proof_1 Oracle.Worlds (fixed ℝ) (sumRead r) q39 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ I _
        (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q10 q18) q24) q34) q37) q40) :); have q68 := (fun (q67 : ShelfModel.Sample) => q38 (q40.run q67) :); have q69 := (@Transfer.Prog.models_assumeProof q40.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) qi1 (fun i => ⟨PUnit.unit, q9 (q18.run (q24.run (q34.run (q37.run
        (q40.run i)))))⟩) q68 q66 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ qi1) _ q69 :); have q71 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (HFinset.univ I) (fun i => ⟨PUnit.unit, q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))⟩) (fun (i : ShelfModel.Sample) =>
        @Finset.univ (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (Fintype.ofFinite (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))) q66 q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 I
        (HFinset.univ I)) _ q71 :); have q73 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty I) (HMeasure.count (HFinset.univ I)) (fun i => ⟨PUnit.unit, q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (q9 (q18.run (q24.run
        (q34.run (q37.run (q40.run i)))))) (@Finset.univ (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (Fintype.ofFinite (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i))))))))) q66 q72 :); have q87 := (Rep.reidx
        (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q19 q20 q24) q34) q37) q40 :); have q97 := (fun (q74 : Obj.El I) (q75 : Reidx q40.stage) (q76 : (i : ShelfModel.Sample) → q9 (q18.run (q24.run (q34.run (q37.run
        (q40.run (q75.run i))))))) (q77 : Rep q75.stage q74 q76) => have q78 := (@Reel.reader._proof_1 z c q47 (one (ieval y q74)) :); have q79 := (Rep.reidx (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _
        (@Rep.reidx _ _ _ z.f _ q27 q34) q37) q40) q75 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i)))))))))
        (@Transfer.Prog.models_empty q75.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ (fun i => q7 (q18.run (q24.run (q34.run (q37.run (q40.run
        (q75.run i))))))) q80 (@Rep.reidx _ _ _ c _ q52 q75) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (cold._proof_1 z) _ q80 :); have q83 := (@Transfer.Prog.models_push q75.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
        (fixed Frame) Transfer.Prog.empty z.f) c) q47 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))))⟩, q7 (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))⟩) (fun i =>
        none) q81 q82 :); have q84 := (Rep.reidx (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q10 q18) q24) q34) q37) q40) q75 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ I _ (fun i => q9 (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))) (@Transfer.Prog.models_empty q75.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
        (GermKit.U.standard (Type 1)) _ q15 _ (fun i => Shot (q7 (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))).Ω) q85 (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr I q15) _ y _ (fun i => q19 (q24.run (q34.run (q37.run (q40.run (q75.run i)))))) q86 (Rep.reidx q87 q75) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q74 _ q76 q88 q77 :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q15 y q74) _ q89 :); have q91 := (@Transfer.Prog.models_push q75.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q47 (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))))⟩) (fun i => none) q80 q82 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ c _ (fun i => q7 (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))) q91 (Rep.reidx q52 q75) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q92 (@Transfer.tr_std q75.stage ℝ 1) :); have q94 := (@Transfer.Prog.models_push q75.stage
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) q15 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q47) c) 1) (ieval y q74) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run
        (q40.run (q75.run i))))))))⟩, none⟩, q7 (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))⟩, 1⟩) (fun i => q19 (q24.run (q34.run (q37.run (q40.run (q75.run i))))) (q76 i)) q93 q90 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@tap._proof_1 z c (ieval y q74) q47 1) _ q94 :); have q96 := (@Transfer.Prog.models_push q75.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (tapes c q47) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
        (modes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q47) (one
        (ieval y q74)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))))⟩, q7 (q18.run (q24.run (q34.run (q37.run (q40.run (q75.run i))))))⟩, none⟩) (fun i => Tape.tap (q7 (q18.run
        (q24.run (q34.run (q37.run (q40.run (q75.run i))))))) 1 (q19 (q24.run (q34.run (q37.run (q40.run (q75.run i))))) (q76 i)).fn) q83 q95 :); (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q96 :) :); have q98 := (opack_rep _ Oracle.Read
        (fun i => Reel.reader (one (ieval y i))) _ _ (fun i i_1 w => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))).reader.table w) none (Tape.tap (q7 (q18.run (q24.run (q34.run (q37.run
        (q40.run i)))))) 1 (q19 (q24.run (q34.run (q37.run (q40.run i)))) i_1).fn)) (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (@Rep.reidx _ _ _ I _ (Rep.reidx (Rep.reidx q10 q18) q24) q34) q37) q40)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q60) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Oracle.World → ℝ) (Arr I Oracle.Read) _ r _ (fun i i_1 w => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run
        (q37.run (q40.run i)))))))).reader.table w) none (Tape.tap (q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) 1 (q19 (q24.run (q34.run (q37.run (q40.run i)))) i_1).fn)) q73 q98 :);
        have q100 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) (sumRead r) (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun (i : ShelfModel.Sample) => fun (w : Oracle.World) =>
        @FMeasure.eval (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (@FMeasure.count (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (@Finset.univ (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i))))))
        (Fintype.ofFinite (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i))))))))) (fun i_1 => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))).reader.table w) none (Tape.tap (q7 (q18.run (q24.run
        (q34.run (q37.run (q40.run i)))))) 1 (q19 (q24.run (q34.run (q37.run (q40.run i)))) i_1).fn))) q60 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q99) :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q39 _ q41 q100 q42 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (ieval (sumRead r) q39) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (q9 (q18.run (q24.run (q34.run (q37.run
        (q40.run i)))))) (@FMeasure.count (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (@Finset.univ (q9 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) (Fintype.ofFinite (q9 (q18.run (q24.run (q34.run (q37.run
        (q40.run i))))))))) (fun i_1 => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run (q40.run i)))))))).reader.table (q41 i)) none (Tape.tap (q7 (q18.run (q24.run (q34.run (q37.run (q40.run i)))))) 1 (q19 (q24.run
        (q34.run (q37.run (q40.run i)))) i_1).fn))) q63 (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q101) :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q102 :); (Transfer.tr_arrow (window c q39) _ _ _ q46 q103 :) :);
        have q105 := (Transfer.tr_all _ _ (fun w => window c w → ieval (Reel.reader (one x)) w ≤ ieval (sumRead r) w) (fun (i : ShelfModel.Sample) => fun (w : Oracle.World) => (Window (q2 (q4.run (q6.run (q18.run (q24.run (q34.run
        (q37.run i))))))) (q7 (q18.run (q24.run (q34.run (q37.run i))))) w) → @LE.le ℝ _ (Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run i))))))).reader.table w) none (Tape.tap (q7 (q18.run (q24.run (q34.run
        (q37.run i))))) 1 (q25 (q34.run (q37.run i))).fn)) (@FMeasure.eval (q9 (q18.run (q24.run (q34.run (q37.run i))))) (@FMeasure.count (q9 (q18.run (q24.run (q34.run (q37.run i))))) (@Finset.univ (q9 (q18.run (q24.run (q34.run
        (q37.run i))))) (Fintype.ofFinite (q9 (q18.run (q24.run (q34.run (q37.run i)))))))) (fun i_1 => Db.fare ((q2 (q4.run (q6.run (q18.run (q24.run (q34.run (q37.run i))))))).reader.table w) none (Tape.tap (q7 (q18.run (q24.run (q34.run
        (q37.run i))))) 1 (q19 (q24.run (q34.run (q37.run i))) i_1).fn)))) (@Transfer.tr_std q37.stage Type Oracle.World) q104 :); have q107 := (fun (q106 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q35 (q37.run q106)) (q38 q106) :);
        (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q105 q107) :) :); (Transfer.dischargeProof _ _ _ qi1 _ q36 q109 :) :); (Transfer.dischargeProof _ _ _ e _ q33 q110 :) :); (Transfer.discharge _ _ q15 _ _ q23 q111 :) :);
        (Transfer.discharge _ _ (Arr I q15) _ _ q17 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) Type) q113 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q115 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q117 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q119 :)
      exact Transfer.doneClose _ _ q121); rename_i qc1 qc0; clear c I qc1 qc0 many_le x y hc e r t; intro F c I y x e _)
  intro w hw
  let := Fintype.ofFinite I
  simp; exact local_many hw.db.toLocalCore y Finset.univ x (by simpa using e)

abbrev hs (x : Scan c) (_ : Stage.Sound c) := x.h ω

theorem legal_h : Legal (fun c => @hs z ω c) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Stage z), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Scan (x i)), Plot x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Stage.Sound (x i)), Plot x_2 → Plot fun i => hs ω (x_1 i) (x_2 i) from fun I => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex ‹Plot x› r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex ‹Plot x_1› r_1) x_2 ‹Plot x_2›
  refine fun P c hc x hx h hh => (?_ : Plot fun i => hs ω (x i) (h i))
  exact plot_reads (r := fun i => (one (x i)).reader) (by exact Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) × Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2))
                                                            (fun ρ => Oracle.World → ℝ) (fun ρ w => Db.fare (ρ.1.1.1.2.reader.table w) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
    (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) P) hc) (legal_auto (cold z) P))
    (Transfer.Prog.plot_read ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) × Shot ρ.1.2.Ω) (fun ρ => Tape ρ.1.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (fun ρ =>
    Tape.tap ρ.1.1.2 ρ.1.2 ρ.2.fn) (Transfer.Prog.plot_push ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × ℝ) (fun ρ => Shot ρ.1.2.Ω) (Transfer.Prog.plot_push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => ℝ) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
    (Catalog.tokens ρ.1.2.C))) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) (cold z)) P) hc)
    (legal_auto 1 P)) hx)))) (fun i => (recOne ω _ (h i)).reads)
