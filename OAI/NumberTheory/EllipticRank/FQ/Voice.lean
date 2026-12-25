-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Ore

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

open Flow

/-- Integral (or other) side signal. Its recoding recovers
the shape label. Encoding need not be additive, but decoding (`cast`) must. -/
structure Voice {g : Grid} (a : Shape g) where
  Band : Type
  [group : AddCommGroup Band]
  code : a.Label → Band
  cast : Band →+ a.Label
  cast_code (v) : cast (code v) = v

attribute [instance] Voice.group

variable {g : Grid} {a b : Shape g}

namespace Voice

abbrev std (a : Shape g) : Voice a where
  Band := a.Label
  code v := v
  cast := .id _
  cast_code _ := rfl

abbrev prod (r : Voice a) (s : Voice b) : Voice (a.prod b) where
  Band := r.Band × s.Band
  code v := (r.code (fun j => (v j).1), s.code (fun j => (v j).2))
  cast := {
    toFun x j := (r.cast x.1 j, s.cast x.2 j)
    map_zero' := by funext j; simp
    map_add' x y := by funext j; simp }
  cast_code v := by funext j; simp [cast_code]

end Voice

namespace Frame

variable (F : Frame) {a b : Shape F.g}

/-- Reader on difference of voices (to test admissibility). -/
def joint (x : Bundle F.C a) (r : Voice a) : Oracle.Reader :=
  F.reader.fresh ⟨x.ctx.prod x.ctx, none, 0, Test.exact 1 (fun u => r.code u.1 - r.code u.2)⟩

abbrev Cmd (r : Voice a) := (v : F.K.V) → Test (F.K.hot v) r.Band

/-- Eligible tests (to be imposed in hot reduction). Depths relative to
reduction depth: relative `0` means full depth. -/
def Valid {r : Voice a} (t : F.Cmd r) :=
  ∀ v, (t v).Additive ∧ (t v).Bounded 0 ∧ Qualified (F.book v) (t v)

/-- Exact tap on label via wiring. -/
def tap (r : Voice a) (f : a.Hom b) : F.Cmd r :=
  fun _ => Test.exact 0 (fun x j => f (r.cast x j))

open Classical in
/-- Tap at just some of the places. -/
def blind (r : Voice a) (mask : F.K.V → Prop) : F.Cmd r :=
  fun v => if mask v then Test.exact 0 r.cast else 0

/-- Joint command. -/
def stereo {r : Voice a} {s : Voice b} (t : F.Cmd r) (u : F.Cmd s) : F.Cmd (r.prod s) :=
  fun v => (t v).pull (X := (r.prod s).Band) Prod.fst + (u v).pull (X := (r.prod s).Band) Prod.snd

/-- Query to price a command on a primitive bundle. -/
def beam (x : Bundle F.C a) {r : Voice a} (t : F.Cmd r) (v : F.K.V) :
    Query F.C.Sym F.K :=
  ⟨x.ctx, some v, 0, ((t v).shift F.depth).pull r.code⟩

/-- Total grouped charge. -/
def meter (p : F.Label) (x : Bundle F.C a) {r : Voice a} (t : F.Cmd r) : Oracle.Reader :=
  fun w => ∑ v ∈ F.group p, F.K.wt v * F.reader.fresh (F.beam x t v) w

end Frame

attribute [local implicit_reducible] Knobs.prod

namespace Input
variable (z : Input) {a b : z.Reg}

def Voices (a : z.Reg) : NSA.Obj.{1} := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1))

def prodVoice (r : z.Voices a) (s : z.Voices b) : z.Voices (z.pair a b) :=
  ((Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Voice (Shape.prod
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Voice.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
    (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Voices z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g)
    (fun ρ => Voice (delta% (delta% ρ.1).2)) (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
    (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) r) s) (Voices z ⟨pairShape z a.val b.val, (by
       (set_option backward.isDefEq.respectTransparency false in
        exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z a b)))⟩) (by
       (set_option backward.isDefEq.respectTransparency false in
        let q7 := shapes z
        have q31 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z a b)
        have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q9 :); have q38 := (fun (q11 : Reidx q4.stage)
          (q12 : (i : ShelfModel.Sample) → Voice (q5 (q11.run i))) (q13 : Rep q11.stage r q12) => have q36 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run (q14.run i)))).g)
          (q16 : Rep q14.stage b.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q18 :); have q35 := (fun
          (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Voice (q15 (q20.run i))) (q22 : Rep q20.stage s q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q14) q20 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx
          (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run (q20.run i)))) q24 q25 :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run i)) q26 (@Rep.reidx _ q7 _ b.val q15 q16 q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
          (Voices z a) _ r _ (fun i => q12 (q14.run (q20.run i))) q27 (Rep.reidx (Rep.reidx q13 q14) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z b) _ s _ q21 q28 q22 :);
          have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q24 q25) (@Rep.reidx _ q7 _ b.val q15 q16 q20)) :);
          have q32 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) ((⟨pairShape z (a.val (p := fun
          (a : Obj.El q7) => Active z a)) (b.val (p := fun (a : Obj.El q7) => Active z a)), q31⟩ : { a : Obj.El q7 // Active z a }).val (p := fun (a : Obj.El q7) => Active z a)) (fun i => ⟨PUnit.unit, q2 (q4.run (q11.run (q14.run
          (q20.run i))))⟩) (fun i => Shape.prod (q5 (q11.run (q14.run (q20.run i)))) (q15 (q20.run i))) q24 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q32 :); have q34 := (@Transfer.Prog.fits q20.stage
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Voice (Shape.prod ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Voice.prod ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Voices z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
          Voice ρ.1.2) (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) r) s) (Voices z ⟨pairShape z a.val b.val, q31⟩) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5
          (q11.run (q14.run (q20.run i)))⟩, q15 (q20.run i)⟩, q12 (q14.run (q20.run i))⟩, q21 i⟩) q29 q33 :); (Transfer.doneBase q20.stage _ q34 :) :); (Transfer.discharge _ _ (Voices z b) _ _ q19 q35 :) :); (Transfer.discharge _ _ q7 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q36 :) :); (Transfer.discharge _ _
          (Voices z a) _ _ q10 q38 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q41 :)
        exact Transfer.doneClose _ _ q43))) : z.Voices ⟨z.pairShape a.val b.val, (z.pair a b).property⟩)

def Cmd (r : z.Voices a) : NSA.Obj.{1} := Transfer.Prog.readType ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r)

variable {r : z.Voices a}
instance : Zero (z.Cmd r) := ⟨(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => 0) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r) (Cmd z r) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                     (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                     (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :);
                                     have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                     (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
                                     (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q11 q14 q12 :);
                                     have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ =>
                                     Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                                     Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) (Cmd z r) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5
                                     (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (Voices z a) _ _ q9 q18 :) :); (Transfer.discharge _ _ (shapes z) _ _
                                     (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q21 :)
                                   exact Transfer.doneClose _ _ q23)))⟩
instance : Add (z.Cmd r) := ⟨fun t u => Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) × Frame.Cmd
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% ρ.1).2)) (Cmd z r) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Cmd z r) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r) t) u) (Cmd z r) (by
                                            (set_option backward.isDefEq.respectTransparency false in
                                             have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                               (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                               (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :);
                                               have q38 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                               (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                                               Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2)
                                               (Voices z a) _ r _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q15 :); have q37 := (fun (q17 : Reidx q10.stage)
                                               (q18 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run (q17.run i)))) (q11 (q17.run i))) (q19 : Rep q17.stage t q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                               (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :);
                                               have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q17.run i))) q20 (@Rep.reidx _ _ _ a.val _
                                               (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11 (q17.run i)) q21 (Rep.reidx q12 q17) :);
                                               have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q22 :); have q36 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run
                                               (q17.run (q24.run i))))) (q11 (q17.run (q24.run i)))) (q26 : Rep q24.stage u q25) => have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q24 :);
                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q17.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) q27 :);
                                               have q29 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) q24 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i =>
                                               q5 (q10.run (q17.run (q24.run i)))) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11 (q17.run (q24.run i))) q30 (Rep.reidx
                                               (Rep.reidx q12 q17) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) _ t _ (fun i => q18 (q24.run i)) q31 (@Rep.reidx _ _ _ t q18 q19 q24) :);
                                               have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (Cmd z r) _ u _ q25 q32 q26 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                               Frame.Cmd ρ.1.1.2 ρ.2) _ _ q31 :); have q35 := (@Transfer.Prog.fits q24.stage
                                               ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) × Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.1.2) (fun ρ => ρ.1.2 + ρ.2)
                                               (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (Cmd z r) (Transfer.Prog.push
                                               ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2)
                                               (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                               (fixed Frame) Transfer.Prog.empty z.f) a.val) r) t) u) (Cmd z r) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run (q24.run i))))⟩, q5 (q10.run (q17.run (q24.run i)))⟩, q11 (q17.run
                                               (q24.run i))⟩, q18 (q24.run i)⟩, q25 i⟩) q33 q34 :); (Transfer.doneBase q24.stage _ q35 :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q23 q36 :) :); (Transfer.discharge _ _
                                               (Cmd z r) _ _ q16 q37 :) :); (Transfer.discharge _ _ (Voices z a) _ _ q9 q38 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                               (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q41 :)
                                             exact Transfer.doneClose _ _ q43))⟩

def Valid (t : z.Cmd r) := Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => Frame.Valid
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2))
  (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r) t)

/-- Lower command depths. -/
def waitCmd (t : z.Cmd r) (d : ℝˢ) : z.Cmd r :=
  Transfer.Prog.read ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) × ℝ) (fun ρ =>
    (v : (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K.V) → Test ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K.hot v) (delta% (delta% (delta% ρ.1).1).2).Band) (fun ρ v => Test.shift ((delta% (delta% ρ.1).2) v)
    (-(delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g)
    (fun ρ => Voice (delta% ρ.2)) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
    (delta% a.1)) r) t) d) (Cmd z r) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q37 := fun (q1 : ShelfModel.Stage) => have q35 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q33 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q32 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q11 q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q15 :); have q31 := (fun (q17 : Reidx q10.stage)
         (q18 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q10.run (q17.run i)))) (q11 (q17.run i))) (q19 : Rep q17.stage t q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
         (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run
         (q17.run i))) q22 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11 (q17.run i)) q23 (Rep.reidx q12 q17) :);
         have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) _ t _ q18 q24 q19 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q24 :); have q29 := (fun
         (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q17.stage d q20) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ q20 q25 q21 :); have q28 := (@Transfer.Prog.fits q17.stage
         ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) × ℝ) (fun ρ => (v : ρ.1.1.1.1.2.K.V) → Test (ρ.1.1.1.1.2.K.hot v) ρ.1.1.2.Band) (fun ρ v => Test.shift (ρ.1.2 v) (-ρ.2))
         (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × Frame.Cmd ρ.1.1.2 ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ =>
         Frame.Cmd ρ.1.1.2 ρ.2) (Cmd z r) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) t) d) (Cmd z r) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q17.run i)))⟩, q5 (q10.run (q17.run i))⟩, q11
         (q17.run i)⟩, q18 i⟩, q20 i⟩) q26 q27 :); (Transfer.doneBase q17.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage Type ℝ) q29 :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q16 q31 :) :);
         (Transfer.discharge _ _ (Voices z a) _ _ q9 q32 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q35 :)
       exact Transfer.doneClose _ _ q37))

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape in
set_option maxHeartbeats 4000000 in
def stereo {s : z.Voices b} (t : z.Cmd r) (u : z.Cmd s) :
    z.Cmd (z.prodVoice r s) :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) × Frame.Cmd
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2)) × Frame.Cmd (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Frame.Cmd
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (Voice.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Frame.stereo
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape
    (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) × Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Frame.Cmd
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% ρ.1).2)) (Cmd z s) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Voice
    (delta% (delta% ρ.1).2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2)) (Cmd z r) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Voices z b) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Voice (delta% (delta% ρ.1).2)) (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ =>
    Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
    (delta% a.1)) (delta% b.1)) r) s) t) u) (Cmd z (prodVoice z r s)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q7 := shapes z
       have q77 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z a b)
       have q89 := fun (q49 : ShelfModel.Stage) => have q87 := (fun (q50 : ShelfModel.Sample → Frame) (q51 : Rep q49 z.f q50) => have q85 := (fun (q52 : Reidx q49) (q53 : (i : ShelfModel.Sample) → Shape (q50 (q52.run i)).g)
         (q54 : Rep q52.stage a.val q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q50 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q51 q52) :);
         have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q53 q55 q54 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q56 :); have q84 := (fun (q58 : Reidx q52.stage)
         (q59 : (i : ShelfModel.Sample) → Voice (q53 (q58.run i))) (q60 : Rep q58.stage r q59) => have q82 := (fun (q61 : Reidx q58.stage) (q62 : (i : ShelfModel.Sample) → Shape (q50 (q52.run (q58.run (q61.run i)))).g)
         (q63 : Rep q61.stage b.val q62) => have q64 := (Rep.reidx (Rep.reidx (Rep.reidx q51 q52) q58) q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q50 (q52.run (q58.run (q61.run i))))
         (@Transfer.Prog.models_empty q61.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q62 q65 q63 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q66 :);
         have q81 := (fun (q68 : Reidx q61.stage) (q69 : (i : ShelfModel.Sample) → Voice (q62 (q68.run i))) (q70 : Rep q68.stage s q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q50
         (q52.run (q58.run (q61.run (q68.run i))))) (@Transfer.Prog.models_empty q68.stage) (Rep.reidx q64 q68) :); have q72 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q53 q54 q58) q61) q68 :);
         have q73 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q53 (q58.run (q61.run (q68.run i)))) q71 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q62
         (q68.run i)) q73 (@Rep.reidx _ q7 _ b.val q62 q63 q68) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z a) _ r _ (fun i => q59 (q61.run (q68.run i))) q74 (Rep.reidx (Rep.reidx q60 q61) q68) :);
         have q76 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z b) _ s _ q69 q75 q70 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((⟨pairShape z (a.val (p := fun (a : Obj.El q7) => Active z a))
         (b.val (p := fun (a : Obj.El q7) => Active z a)), q77⟩ : { a : Obj.El q7 // Active z a }).val (p := fun (a : Obj.El q7) => Active z a)) _ (fun i => Shape.prod (q53 (q58.run (q61.run (q68.run i)))) (q62 (q68.run i))) q71
         (@Transfer.Prog.rep_read _ _ _ _ _ q7 (pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q71 q72) (@Rep.reidx _ q7 _ b.val q62 q63 q68))) :);
         have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q78 :); have q80 := (@Transfer.Prog.fits q68.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) × Voice ρ.1.2)
         (fun ρ => Voice (Shape.prod ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Voice.prod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Voices z b)
         (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Voice ρ.1.2) (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) r) s) (Voices z ⟨pairShape z a.val b.val, q77⟩) (fun i =>
         ⟨⟨⟨⟨⟨PUnit.unit, q50 (q52.run (q58.run (q61.run (q68.run i))))⟩, q53 (q58.run (q61.run (q68.run i)))⟩, q62 (q68.run i)⟩, q59 (q61.run (q68.run i))⟩, q69 i⟩) q76 q79 :); (Transfer.doneBase q68.stage _ q80 :) :);
         (Transfer.discharge _ _ (Voices z b) _ _ q67 q81 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
         (@Rep.reidx _ _ _ z.f _ (Rep.reidx q51 q52) q58))) q82 :) :); (Transfer.discharge _ _ (Voices z a) _ _ q57 q84 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q49 _ _ _ _ (@Transfer.Prog.models_push q49
         (PUnit.{1}) _ _ _ z.f _ q50 (@Transfer.Prog.models_empty q49) q51)) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 2) Frame) q87 :)
       have q104 := fun (q1 : ShelfModel.Stage) => have q102 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q100 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q9 :); have q99 := (fun (q11 : Reidx q4.stage)
         (q12 : (i : ShelfModel.Sample) → Voice (q5 (q11.run i))) (q13 : Rep q11.stage r q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run i)))
         (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q4) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run i)) q14 (@Rep.reidx _ q7 _ a.val q5 q6 q11) :);
         have q16 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ q12 q15 q13 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q16 :); have q98 := (fun (q18 : Reidx q11.stage)
         (q19 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q11.run (q18.run i)))) (q12 (q18.run i))) (q20 : Rep q18.stage t q19) => have q96 := (fun (q21 : Reidx q18.stage) (q22 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run
         (q18.run (q21.run i))))).g) (q23 : Rep q21.stage b.val q22) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q11) q18) q21 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
         (fun i => q2 (q4.run (q11.run (q18.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q22 q25 q23 :);
         have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q26 :); have q95 := (fun (q28 : Reidx q21.stage) (q29 : (i : ShelfModel.Sample) → Voice (q22 (q28.run i))) (q30 : Rep q28.stage s q29) =>
         have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q18.run (q21.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ q24 q28) :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q22 (q28.run i)) q31 (Rep.reidx q23 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z b) _ s _ q29 q32 q30 :);
         have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q33 :); have q38 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q18) q21) q28 :);
         have q94 := (fun (q35 : Reidx q28.stage) (q36 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run (q11.run (q18.run (q21.run (q28.run (q35.run i))))))) (q29 (q35.run i))) (q37 : Rep q35.stage u q36) =>
         have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q18.run (q21.run (q28.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _
         (@Rep.reidx _ _ _ z.f _ q24 q28) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q18.run (q21.run (q28.run (q35.run i)))))) q39 (Rep.reidx q38 q35) :);
         have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q22 (q28.run (q35.run i))) q40 (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q23 q28) q35) :); have q42 := (Rep.reidx (@Rep.reidx _ _ _ r _
         (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q12 q13 q18) q21) q28) q35 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z a) _ r _ (fun i => q12 (q18.run (q21.run (q28.run (q35.run i))))) q41 q42 :);
         have q44 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z b) _ s _ (fun i => q29 (q35.run i)) q43 (Rep.reidx q30 q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.2)
         (Cmd z r) _ t _ (fun i => q19 (q21.run (q28.run (q35.run i)))) q44 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q19 q20 q21) q28) q35) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
         Frame.Cmd ρ.1.1.1.1.1.2 ρ.1.2) (Cmd z s) _ u _ q36 q45 q37 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _
         (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q39 (Rep.reidx q38 q35)) (@Rep.reidx _ q7 _ b.val _ (Rep.reidx q23 q28) q35)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((pair z a b).val) _ (fun i =>
         Shape.prod (q5 (q11.run (q18.run (q21.run (q28.run (q35.run i)))))) (q22 (q28.run (q35.run i)))) q39 q47 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q44 :);
         have q91 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Voices z (pair z a b)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
         (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (pair z a b).val) (prodVoice z r s) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run (q21.run (q28.run (q35.run i))))))⟩, Shape.prod (q5
         (q11.run (q18.run (q21.run (q28.run (q35.run i)))))) (q22 (q28.run (q35.run i)))⟩) (fun i => Voice.prod (q12 (q18.run (q21.run (q28.run (q35.run i))))) (q29 (q35.run i))) q48 q90 :); have q92 := (Transfer.Prog.rep_readType _
         (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits q35.stage
         ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) × Voice ρ.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.1.2) × Frame.Cmd ρ.1.1.1.1.1.2 ρ.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.1.1.2
         (Voice.prod ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Frame.stereo ρ.1.1.1.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) × Voice ρ.1.2) × Frame.Cmd ρ.1.1.1.1.2 ρ.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.1.2 ρ.1.2) (Cmd z s) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.2) (Cmd z r) (Transfer.Prog.push
         ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Voices z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
         Voice ρ.1.2) (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
         Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) r) s) t) u) (Cmd z (prodVoice z r s)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q18.run (q21.run (q28.run (q35.run i))))))⟩, q5 (q11.run (q18.run (q21.run (q28.run
         (q35.run i)))))⟩, q22 (q28.run (q35.run i))⟩, q12 (q18.run (q21.run (q28.run (q35.run i))))⟩, q29 (q35.run i)⟩, q19 (q21.run (q28.run (q35.run i)))⟩, q36 i⟩) q46 q92 :); (Transfer.doneBase q35.stage _ q93 :) :);
         (Transfer.discharge _ _ (Cmd z s) _ _ q34 q94 :) :); (Transfer.discharge _ _ (Voices z b) _ _ q27 q95 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q11) q18))) q96 :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q17 q98 :) :); (Transfer.discharge _ _
         (Voices z a) _ _ q10 q99 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q100 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q102 :)
       exact Transfer.doneClose _ _ q104))

def tap (r : z.Voices a) (f : z.Map a b) : z.Cmd r := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) × Shape.Hom
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Frame.tap (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Voice (delta% (delta% ρ.1).2))
  (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) r) f) (Cmd z r) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have q41 := fun (q1 : ShelfModel.Stage) => have q39 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q37 := (fun (q4 : Reidx q1)
                                                             (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
                                                             q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :);
                                                             have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q36 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i)))
                                                             (q12 : Rep q10.stage r q11) => have q34 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q10.run (q13.run i)))).g)
                                                             (q15 : Rep q13.stage b.val q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run i))))
                                                             (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _
                                                             (fun i => q5 (q10.run (q13.run i))) q16 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g)
                                                             (shapes z) _ b.val _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q18 :); have q33 := (fun (q20 : Reidx q13.stage)
                                                             (q21 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q10.run (q13.run (q20.run i)))) (q14 (q20.run i))) (q22 : Rep q20.stage f q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                             (Rep.reidx q3 q4) q10) q13) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run (q20.run i)))))
                                                             (@Transfer.Prog.models_empty q20.stage) q23 :); have q25 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) q20 :);
                                                             have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run (q20.run i)))) q24 q25 :);
                                                             have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ (fun i => q14 (q20.run i)) q26 (@Rep.reidx _ _ _ b.val q14 q15 q20) :);
                                                             have q28 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Voices z a) _ r _ (fun i => q11 (q13.run (q20.run i))) q27 (Rep.reidx (Rep.reidx q12 q13) q20) :);
                                                             have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Map z a b) _ f _ q21 q28 q22 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2)
                                                             (Voices z a) _ r _ (fun i => q11 (q13.run (q20.run i))) q26 (Rep.reidx (Rep.reidx q12 q13) q20) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                             Frame.Cmd ρ.1.1.2 ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q20.stage
                                                             ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.1.2) (fun ρ =>
                                                             Frame.tap ρ.1.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2)
                                                             (Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Voice ρ.1.2) (Voices z a) (Transfer.Prog.push
                                                             ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z)
                                                             (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) r) f) (Cmd z r) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q13.run
                                                             (q20.run i))))⟩, q5 (q10.run (q13.run (q20.run i)))⟩, q14 (q20.run i)⟩, q11 (q13.run (q20.run i))⟩, q21 i⟩) q29 q31 :); (Transfer.doneBase q20.stage _ q32 :) :);
                                                             (Transfer.discharge _ _ (Map z a b) _ _ q19 q33 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                             (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q34 :) :); (Transfer.discharge _ _ (Voices z a) _ _ q9 q36 :) :);
                                                             (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                             (@Transfer.Prog.models_empty q1) q3)) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q39 :)
                                                           exact Transfer.doneClose _ _ q41))
def blind (r : z.Voices a) (mask : IPred z.loc) : z.Cmd r :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2)) × ((delta% (delta% (delta% ρ.1).1).2).K.V → Prop)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% ρ.1).2)) (fun ρ => Frame.blind (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Voice (delta% ρ.2))
    (fun ρ => (delta% (delta% (delta% ρ.1).1).2).K.V → Prop) (IPred (loc z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Voice (delta% ρ.2)) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
    (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) r) mask) (Cmd z r) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q8 :); have q27 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Voice (q5 (q10.run i))) (q12 : Rep q10.stage r q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (loc z) _ (fun i => (q2 (q4.run (q10.run i))).K.V)
         (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q13 (@Transfer.tr_std q10.stage Type Prop) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q14 :); have q25 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → (q2 (q4.run (q10.run (q16.run i)))).K.V → Prop) (q18 : Rep q16.stage mask q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
         Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g)
         (shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Voices z a) _ r _ (fun i => q11
         (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V → Prop) (IPred (loc z)) _ mask _ q17 q21 q18 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
         Frame.Cmd ρ.1.1.2 ρ.2) _ _ q21 :); have q24 := (@Transfer.Prog.fits q16.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × (ρ.1.1.2.K.V → Prop)) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ =>
         Frame.blind ρ.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => ρ.1.1.2.K.V → Prop) (IPred (loc z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
         (fun ρ => Voice ρ.2) (Voices z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) r) mask) (Cmd z r)
         (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run (q16.run i)))⟩, q5 (q10.run (q16.run i))⟩, q11 (q16.run i)⟩, q17 i⟩) q22 q23 :); (Transfer.doneBase q16.stage _ q24 :) :); (Transfer.discharge _ _ (IPred (loc z)) _ _ q15 q25 :) :);
         (Transfer.discharge _ _ (Voices z a) _ _ q9 q27 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q30 :)
       exact Transfer.doneClose _ _ q32))

def flip (mask : IPred z.loc) : IPred z.loc := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × ((delta% ρ.2).K.V → Prop)) (fun ρ => (delta% (delta% ρ.1).2).K.V → Prop) (fun ρ v => ¬(delta% ρ.2) v) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).K.V → Prop) (IPred (loc z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) mask) (IPred (loc z)) (by
                                                   (set_option backward.isDefEq.respectTransparency false in
                                                    have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                      (fixed Frame) _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) (GermKit.U.standard Type) _ (loc z) _ (fun i => (q2 i).K.V) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q6 (@Transfer.tr_std q1 Type Prop) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                      have q18 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → (q2 (q9.run i)).K.V → Prop) (q11 : Rep q9.stage mask q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ (loc z) _ (fun i => (q2 (q9.run i)).K.V) (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                      (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q9))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                      (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q12 (@Transfer.tr_std q9.stage Type Prop) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
                                                      have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                                      have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V → Prop) (IPred (loc z)) _ mask _ q10 q15 q11 :); have q17 := (@Transfer.Prog.fits q9.stage
                                                      ((ρ : (_ : PUnit.{1}) × Frame) × (ρ.2.K.V → Prop)) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ v => ¬ρ.2 v) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V → Prop) (IPred (loc z))
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) mask) (IPred (loc z)) (fun i => ⟨⟨PUnit.unit, q2 (q9.run i)⟩, q10 i⟩) q16 q14 :);
                                                      (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (IPred (loc z)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
                                                    exact Transfer.doneClose _ _ q22))

def meter (p : z.P) (x : z.Ore a) (t : z.Cmd r) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × (delta% (delta% ρ.1).2).Label) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Voice
    (delta% (delta% (delta% ρ.1).1).2)) × Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2)) (fun ρ => Oracle.Reader) (fun ρ => Frame.meter (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × (delta% (delta% ρ.1).2).Label) × Bundle
    (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Voice (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Frame.Cmd (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2)) (Cmd z r) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × (delta% (delta% ρ.1).2).Label) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Voice (delta% (delta% (delta% ρ.1).1).2)) (Voices z a)
    (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × (delta% (delta% ρ.1).2).Label) (fun ρ => Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (Ore z a) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => (delta% (delta% ρ.1).2).Label) (P z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
    Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) p) x) r) t) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q47 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Label) (q6 : Rep q4.stage p q5) =>
         have q45 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q7.run i))).g) (q9 : Rep q7.stage a.val q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
         (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q8 q10 q9 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q11 :); have q44 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q7.run (q13.run i)))).C (q8 (q13.run i)))
         (q15 : Rep q13.stage x q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q4) q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q8 (q13.run i)) q16 (@Rep.reidx _ _ _ a.val q8 q9 q13) :); have q18 := (Transfer.Prog.rep_readType _
         (fun ρ => Voice ρ.2) _ _ q17 :); have q43 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Voice (q8 (q13.run (q19.run i)))) (q21 : Rep q19.stage r q20) => have q22 := (Rep.reidx (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q4) q7) q13) q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q22 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q8 (q13.run (q19.run i))) q23 (Rep.reidx (@Rep.reidx _ _ _ a.val q8 q9 q13) q19) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
         Voice ρ.2) (Voices z a) _ r _ q20 q24 q21 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q25 :); have q42 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Frame.Cmd (q2 (q4.run
         (q7.run (q13.run (q19.run (q27.run i)))))) (q20 (q27.run i))) (q29 : Rep q27.stage t q28) => have q30 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q5 q6 q7) q13) q19) q27 :);
         have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q13.run (q19.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ z.f _ q22 q27) :);
         have q32 := (Rep.reidx (Rep.reidx (@Rep.reidx _ _ _ a.val q8 q9 q13) q19) q27 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q8 (q13.run (q19.run (q27.run i)))) q31 q32 :);
         have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.Label) (P z) _ p _ (fun i => q5 (q7.run (q13.run (q19.run (q27.run i))))) q33 q30 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2)
         (Ore z a) _ x _ (fun i => q14 (q19.run (q27.run i))) q34 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q14 q15 q19) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.2) (Voices z a) _ r _ (fun i => q20
         (q27.run i)) q35 (Rep.reidx q21 q27) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd ρ.1.1.1.1.2 ρ.2) (Cmd z r) _ t _ q28 q36 q29 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage Type Oracle.World) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q38 (@Transfer.tr_std q27.stage Type ℝ) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.fits _ (fun ρ =>
         Oracle.Reader) (fun ρ => Frame.meter ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.2) _ Oracle.Read _ q37 q40 :); (Transfer.doneBase q27.stage _ q41 :) :); (Transfer.discharge _ _ (Cmd z r) _ _ q26 q42 :) :); (Transfer.discharge _ _
         (Voices z a) _ _ q18 q43 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q12 q44 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q45 :) :); (Transfer.discharge _ _ (P z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
         (@Transfer.Prog.models_empty q1) q3)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q49 :)
       exact Transfer.doneClose _ _ q51))

def joint (x : z.Ore a) (r : z.Voices a) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) × Voice (delta% (delta% ρ.1).2)) (fun ρ => Oracle.Reader) (fun ρ => Frame.joint
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => Voice
    (delta% (delta% ρ.1).2)) (Voices z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
    Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) r) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q28 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Voice (q5 (q10.run (q16.run i)))) (q18 : Rep q16.stage r q17) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q16) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q16.run i))) q19 (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q16) :);
         have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Ore z a) _ x _ (fun i => q11 (q16.run i)) q20 (Rep.reidx q12 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
         (Voices z a) _ r _ q17 q21 q18 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q16.stage)
         (@Transfer.tr_std q16.stage Type Oracle.World) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q23 (@Transfer.tr_std q16.stage Type ℝ) :);
         have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q26 := (Transfer.Prog.fits _ (fun ρ => Oracle.Reader) (fun ρ => Frame.joint ρ.1.1.1.2 ρ.1.2 ρ.2) _ Oracle.Read _ q22 q25 :);
         (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _ (Voices z a) _ _ q15 q27 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q9 q28 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
       exact Transfer.doneClose _ _ q33))

/-- Eligible voice on a fine bundle: the signed self-sum has
entropy no more than that of the bundle. Must hold across oracle
variations in order to allow simultaneous presentations. -/
def Clear (x : z.Ore a) (r : z.Voices a) :=
  z.Fine x ∧ ∀ ω : Oracle.Eye, ω.eval (z.joint x r) ≤ₐ[z.G.v] z.normOre x
