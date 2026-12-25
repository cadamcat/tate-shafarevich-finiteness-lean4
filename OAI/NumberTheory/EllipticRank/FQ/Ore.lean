-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Wire

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {g : Grid} {C : Catalog g} {a b : Shape g}

/-- Extracting a sublot by wiring. The extraction is at the signal
level (one layer). -/
def Projects (x : Bundle C a) (y : Bundle C b) (f : a.Hom b) : Prop :=
  ∃ i : y.l.I ↪ x.l.I,
    ∃ h : ∀ j, x.l.slot (i j) = y.l.slot j,
      ∀ v j, cast (congrArg (fun k => (C.shape k).Sig) (h j)) (x.coords v (i j)) =
        y.coords (f v) j

variable (F : Frame)

namespace Frame

/-- Supplied rate. -/
def normOre {a : Shape F.g} (x : Bundle F.C a) :=
  x.l.total (fun k => F.rate (.key k))

/-- Posted cost. -/
def feeOre {a : Shape F.g} (x : Bundle F.C a) :=
  x.l.total (fun k => F.cost (.key k))

/-- Reader on image entropy. -/
def feeMap {a b : Shape F.g} (x : Bundle F.C a) (f : a.Hom b) : Oracle.Reader :=
  F.reader.fresh ⟨x.ctx, none, 0, Flow.Test.exact 1 (fun z i => f (z i))⟩

end Frame

namespace Input
variable (z : Input)

/-- Primitive bundles. -/
def Ore (a : z.Reg) : NSA.Obj.{1} :=
  Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1))

variable {a b : z.Reg}

def countOre (x : z.Ore a) : ℝˢ := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Nat.cast (SlotList.size (delta% ρ.2).l))
  (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (fixed ℝ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2
                                          (q4.run i)).g) (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                          (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage x q11) =>
                                          have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
                                          have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _
                                          (fun ρ => Bundle ρ.1.2.C ρ.2) (Ore z a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (SlotList.size ρ.2.l)) _ (fixed ℝ) _ q15
                                          (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (shapes z) _ _
                                          (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
                                        exact Transfer.doneClose _ _ q22))

def Fine (x : z.Ore a) := z.G.Mod (z.countOre x)

def prodOre (x : z.Ore a) (y : z.Ore b) : z.Ore (z.pair a b) :=
  ((Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Bundle
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Bundle (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).C (Shape.prod (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Bundle.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle
    (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Bundle (delta% (delta% (delta% (delta% ρ.1).1).1).2).C (delta% (delta% ρ.1).2)) (Ore z b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape
    (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (Ore z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape
    (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1))
    (delta% b.1)) x) y) (Ore z ⟨pairShape z a.val b.val, (by
       (set_option backward.isDefEq.respectTransparency false in
        exact @Subtype.property (Obj.El (shapes z)) (fun a => Active z a) (pair z a b)))⟩) (by
       (set_option backward.isDefEq.respectTransparency false in
        let q7 := shapes z
        have q31 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z a b)
        have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q39 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q9 :); have q38 := (fun (q11 : Reidx q4.stage)
          (q12 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run i))).C (q5 (q11.run i))) (q13 : Rep q11.stage x q12) => have q36 := (fun (q14 : Reidx q11.stage) (q15 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q11.run
          (q14.run i)))).g) (q16 : Rep q14.stage b.val q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q11) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q15 q17 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q18 :);
          have q35 := (fun (q20 : Reidx q14.stage) (q21 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q11.run (q14.run (q20.run i))))).C (q15 (q20.run i))) (q22 : Rep q20.stage y q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q11) q14) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q11.run (q14.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :);
          have q25 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q11) q14) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q11.run (q14.run
          (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q15 (q20.run i)) q26 (@Rep.reidx _ q7 _ b.val q15 q16 q20) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle ρ.1.1.2.C ρ.1.2) (Ore z a) _ x _ (fun i => q12 (q14.run (q20.run i))) q27 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q12 q13 q14) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2)
          (Ore z b) _ y _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q24 q25)
          (@Rep.reidx _ q7 _ b.val q15 q16 q20)) :); have q32 := (@Transfer.Prog.models_push q20.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          ((⟨pairShape z (a.val (p := fun (a : Obj.El q7) => Active z a)) (b.val (p := fun (a : Obj.El q7) => Active z a)), q31⟩ : { a : Obj.El q7 // Active z a }).val (p := fun (a : Obj.El q7) => Active z a)) (fun i => ⟨PUnit.unit, q2
          (q4.run (q11.run (q14.run (q20.run i))))⟩) (fun i => Shape.prod (q5 (q11.run (q14.run (q20.run i)))) (q15 (q20.run i))) q24 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q32 :);
          have q34 := (@Transfer.Prog.fits q20.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.1.2.C
          (Shape.prod ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Bundle.prod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Ore z b)
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Ore z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q7
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) y) (Ore z ⟨pairShape z a.val b.val, q31⟩) (fun i =>
          ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q11.run (q14.run (q20.run i))))⟩, q5 (q11.run (q14.run (q20.run i)))⟩, q15 (q20.run i)⟩, q12 (q14.run (q20.run i))⟩, q21 i⟩) q29 q33 :); (Transfer.doneBase q20.stage _ q34 :) :);
          (Transfer.discharge _ _ (Ore z b) _ _ q19 q35 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q11))) q36 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q10 q38 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q41 :)
        exact Transfer.doneClose _ _ q43))) : z.Ore ⟨z.pairShape a.val b.val, (z.pair a b).property⟩)

set_option allowUnsafeReducibility true in
attribute [local reducible] Input.pair Input.pairShape in
theorem fine_prodOre {x : z.Ore a} {y : z.Ore b}
    (hx : z.Fine x) (hy : z.Fine y) : z.Fine (z.prodOre x y) := by
  have : z.countOre (z.prodOre x y) = z.countOre x + z.countOre y := by
    (suffices q0 : ∀ (capture : Frame) (capture_1 capture_2 : Shape capture.g) {x : Bundle capture.C capture_1} {y : Bundle capture.C capture_2}, Nat.cast (SlotList.size (Bundle.prod x y).l) = HAdd.hAdd (α := ℝ) (Nat.cast
       (SlotList.size x.l)) (Nat.cast (SlotList.size y.l)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q7 := shapes z
        let q17 := Ore z a
        let q24 := Ore z b
        let q37 := Ore z (pair z a b)
        have q47 := fun (q25 : ShelfModel.Stage) => have q45 := (fun (q26 : ShelfModel.Sample → Frame) (q27 : Rep q25 z.f q26) => have q43 := (fun (q28 : Reidx q25) (q29 : (i : ShelfModel.Sample) → Shape (q26 (q28.run i)).g)
          (q30 : Rep q28.stage (pair z a b).val q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q27 q28) :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((pair z a b).val) _ q29 q31 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q32 :); have q42 := (fun (q34 : Reidx q28.stage)
          (q35 : (i : ShelfModel.Sample) → Bundle (q26 (q28.run (q34.run i))).C (q29 (q34.run i))) (q36 : Rep q34.stage (prodOre z x y) q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q26
          (q28.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q27 q28) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((pair z a b).val) _ (fun i => q29 (q34.run i)) q38
          (@Rep.reidx _ q7 _ _ q29 q30 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q37 _ (prodOre z x y) _ q35 q39 q36 :); have q41 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast
          (SlotList.size ρ.2.l)) _ (fixed ℝ) _ q40 (@Transfer.tr_std q34.stage Type ℝ) :); (Transfer.doneBase q34.stage _ q41 :) :); (Transfer.discharge _ _ q37 _ _ q33 q42 :) :); (Transfer.discharge _ _ q7 _ _
          (@Transfer.Prog.rep_readType q25 _ _ _ _ (@Transfer.Prog.models_push q25 (PUnit.{1}) _ _ _ z.f _ q26 (@Transfer.Prog.models_empty q25) q27)) q43 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25 (Type 2) Frame) q45 :)
        have q83 := @Subtype.property (Obj.El q7) (fun a => Active z a) (pair z a b)
        have q95 := fun (q55 : ShelfModel.Stage) => have q93 := (fun (q56 : ShelfModel.Sample → Frame) (q57 : Rep q55 z.f q56) => have q91 := (fun (q58 : Reidx q55) (q59 : (i : ShelfModel.Sample) → Shape (q56 (q58.run i)).g)
          (q60 : Rep q58.stage a.val q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q56 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q57 q58) :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q59 q61 q60 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q62 :); have q90 := (fun (q64 : Reidx q58.stage)
          (q65 : (i : ShelfModel.Sample) → Bundle (q56 (q58.run (q64.run i))).C (q59 (q64.run i))) (q66 : Rep q64.stage x q65) => have q88 := (fun (q67 : Reidx q64.stage) (q68 : (i : ShelfModel.Sample) → Shape (q56 (q58.run (q64.run
          (q67.run i)))).g) (q69 : Rep q67.stage b.val q68) => have q70 := (Rep.reidx (Rep.reidx (Rep.reidx q57 q58) q64) q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q56 (q58.run
          (q64.run (q67.run i)))) (@Transfer.Prog.models_empty q67.stage) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q68 q71 q69 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Bundle ρ.1.2.C ρ.2) _ _ q72 :); have q87 := (fun (q74 : Reidx q67.stage) (q75 : (i : ShelfModel.Sample) → Bundle (q56 (q58.run (q64.run (q67.run (q74.run i))))).C (q68 (q74.run i))) (q76 : Rep q74.stage y q75) =>
          have q77 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q56 (q58.run (q64.run (q67.run (q74.run i))))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q70 q74) :); have q78 := (Rep.reidx
          (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q59 q60 q64) q67) q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q59 (q64.run (q67.run (q74.run i)))) q77 q78 :);
          have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q68 (q74.run i)) q79 (@Rep.reidx _ q7 _ b.val q68 q69 q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle ρ.1.1.2.C ρ.1.2) q17 _ x _ (fun i => q65 (q67.run (q74.run i))) q80 (@Rep.reidx _ q17 _ x _ (@Rep.reidx _ q17 _ x q65 q66 q67) q74) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle ρ.1.1.1.2.C ρ.1.2) q24 _ y _ q75 q81 q76 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((⟨pairShape z (a.val (p := fun (a : Obj.El q7) => Active z a)) (b.val (p := fun (a : Obj.El q7) =>
          Active z a)), q83⟩ : { a : Obj.El q7 // Active z a }).val (p := fun (a : Obj.El q7) => Active z a)) _ (fun i => Shape.prod (q59 (q64.run (q67.run (q74.run i)))) (q68 (q74.run i))) q77 (@Transfer.Prog.rep_read _ _ _ _ _ q7
          (pairShape._proof_1 z a.val b.val) _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ _ _ _ q77 q78) (@Rep.reidx _ q7 _ b.val q68 q69 q74))) :); have q85 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q84 :); have q86 := (@Transfer.Prog.fits q74.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ =>
          Bundle ρ.1.1.1.1.2.C (Shape.prod ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Bundle.prod ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ =>
          Bundle ρ.1.1.1.2.C ρ.1.2) q24 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
          (fun ρ => Shape ρ.1.2.g) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) a.val) b.val) x) y) (Ore z
          ⟨pairShape z a.val b.val, q83⟩) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q56 (q58.run (q64.run (q67.run (q74.run i))))⟩, q59 (q64.run (q67.run (q74.run i)))⟩, q68 (q74.run i)⟩, q65 (q67.run (q74.run i))⟩, q75 i⟩) q82 q85 :);
          (Transfer.doneBase q74.stage _ q86 :) :); (Transfer.discharge _ _ q24 _ _ q73 q87 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q57 q58) q64))) q88 :) :); (Transfer.discharge _ _ q17 _ _ q63 q90 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q55 _ _ _ _
          (@Transfer.Prog.models_push q55 (PUnit.{1}) _ _ _ z.f _ q56 (@Transfer.Prog.models_empty q55) q57)) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 2) Frame) q93 :)
        have q104 := @instAddHy._proof_1 ℝ Real.instAdd (countOre z x) (countOre z y)
        have q126 := fun (q105 : ShelfModel.Stage) => have q124 := (fun (q106 : ShelfModel.Sample → Frame) (q107 : Rep q105 z.f q106) => have q122 := (fun (q108 : Reidx q105) (q109 : (i : ShelfModel.Sample) → Shape (q106 (q108.run i)).g)
          (q110 : Rep q108.stage a.val q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q106 (q108.run i)) (@Transfer.Prog.models_empty q108.stage) (Rep.reidx q107 q108) :);
          have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ q109 q111 q110 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q112 :); have q121 := (fun (q114 : Reidx q108.stage)
          (q115 : (i : ShelfModel.Sample) → Bundle (q106 (q108.run (q114.run i))).C (q109 (q114.run i))) (q116 : Rep q114.stage x q115) => have q117 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q106
          (q108.run (q114.run i))) (@Transfer.Prog.models_empty q114.stage) (Rep.reidx (Rep.reidx q107 q108) q114) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q109 (q114.run i)) q117
          (@Rep.reidx _ q7 _ a.val q109 q110 q114) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q17 _ x _ q115 q118 q116 :); have q120 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast
          (SlotList.size ρ.2.l)) _ (fixed ℝ) _ q119 (@Transfer.tr_std q114.stage Type ℝ) :); (Transfer.doneBase q114.stage _ q120 :) :); (Transfer.discharge _ _ q17 _ _ q113 q121 :) :); (Transfer.discharge _ _ q7 _ _
          (@Transfer.Prog.rep_readType q105 _ _ _ _ (@Transfer.Prog.models_push q105 (PUnit.{1}) _ _ _ z.f _ q106 (@Transfer.Prog.models_empty q105) q107)) q122 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q105 (Type 2) Frame) q124 :)
        have q150 := fun (q129 : ShelfModel.Stage) => have q148 := (fun (q130 : ShelfModel.Sample → Frame) (q131 : Rep q129 z.f q130) => have q146 := (fun (q132 : Reidx q129) (q133 : (i : ShelfModel.Sample) → Shape (q130 (q132.run i)).g)
          (q134 : Rep q132.stage b.val q133) => have q135 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q130 (q132.run i)) (@Transfer.Prog.models_empty q132.stage) (Rep.reidx q131 q132) :);
          have q136 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ q133 q135 q134 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q136 :); have q145 := (fun (q138 : Reidx q132.stage)
          (q139 : (i : ShelfModel.Sample) → Bundle (q130 (q132.run (q138.run i))).C (q133 (q138.run i))) (q140 : Rep q138.stage y q139) => have q141 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q130
          (q132.run (q138.run i))) (@Transfer.Prog.models_empty q138.stage) (Rep.reidx (Rep.reidx q131 q132) q138) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q133 (q138.run i)) q141
          (@Rep.reidx _ q7 _ b.val q133 q134 q138) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) q24 _ y _ q139 q142 q140 :); have q144 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast
          (SlotList.size ρ.2.l)) _ (fixed ℝ) _ q143 (@Transfer.tr_std q138.stage Type ℝ) :); (Transfer.doneBase q138.stage _ q144 :) :); (Transfer.discharge _ _ q24 _ _ q137 q145 :) :); (Transfer.discharge _ _ q7 _ _
          (@Transfer.Prog.rep_readType q129 _ _ _ _ (@Transfer.Prog.models_push q129 (PUnit.{1}) _ _ _ z.f _ q130 (@Transfer.Prog.models_empty q129) q131)) q146 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q129 (Type 2) Frame) q148 :)
        have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q162 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
          (q6 : Rep q4.stage a.val q5) => have q160 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q8.run i))).g) (q10 : Rep q8.stage b.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5
          (q8.run i)) q11 (@Rep.reidx _ q7 _ a.val q5 q6 q8) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :); have q159 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Bundle (q2
          (q4.run (q8.run (q14.run i)))).C (q5 (q8.run (q14.run i)))) (q16 : Rep q14.stage x q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ b.val _ (fun i => q9 (q14.run i)) q18
          (@Rep.reidx _ q7 _ b.val q9 q10 q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q19 :); have q158 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q8.run
          (q14.run (q21.run i))))).C (q9 (q14.run (q21.run i)))) (q23 : Rep q21.stage y q22) => have q48 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q14) q21 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) q48 :); have q50 := (Rep.reidx (@Rep.reidx _ q7 _ a.val _ (@Rep.reidx _ q7 _ a.val q5 q6 q8) q14) q21 :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q14.run (q21.run i)))) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9
          (q14.run (q21.run i))) q51 (@Rep.reidx _ q7 _ b.val _ (@Rep.reidx _ q7 _ b.val q9 q10 q14) q21) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (pairShape._proof_1 z a.val b.val) _ q52 :);
          have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q7 _ ((pair z a b).val) _ (fun i => Shape.prod (q5 (q8.run (q14.run (q21.run i)))) (q9 (q14.run (q21.run i)))) q49 q53 :); have q96 := (Transfer.Prog.models_push _
          (fun ρ => Shape ρ.2.g) q7 _ a.val _ (fun i => q5 (q8.run (q14.run (q21.run i)))) q49 q50 :); have q97 := (Rep.reidx (@Rep.reidx _ q7 _ b.val q9 q10 q14) q21 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q7 _ b.val _ (fun i => q9 (q14.run (q21.run i))) q96 q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) q17 _ x _ (fun i => q15 (q21.run i)) q98 (Rep.reidx q16 q21) :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) q24 _ y _ q22 q99 q23 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q100 :);
          have q102 := (@Transfer.Prog.models_push q21.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) q37 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q7
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (pair z a b).val) (prodOre z x y) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q8.run (q14.run (q21.run i))))⟩, Shape.prod (q5 (q8.run (q14.run
          (q21.run i)))) (q9 (q14.run (q21.run i)))⟩) (fun i => Bundle.prod (q15 (q21.run i)) (q22 i)) q54 q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q47) _ q102 :);
          have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q126) _ (@Transfer.Prog.models_push _ _ _ q17 _ x _ _ q96 (Rep.reidx q16 q21)) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _
          (countOre z x) _ (fun i => Nat.cast (SlotList.size (q15 (q21.run i)).l)) (@Transfer.Prog.models_empty q21.stage) q127 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q150) _
          (@Transfer.Prog.models_push _ _ _ q24 _ y _ q22 (@Transfer.Prog.models_push _ _ _ q7 _ b.val _ _ q49 q97) q23) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (countOre z y) _ (fun i => Nat.cast
          (SlotList.size (q22 i).l)) q128 q151 :); have q153 := (Transfer.tr_eq _ _ (countOre z (prodOre z x y)) _ _ _ q103 (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q152) :); have q156 := (fun (q154 : ShelfModel.Sample) => @q0 (q2 (q4.run
          (q8.run (q14.run (q21.run q154))))) (q5 (q8.run (q14.run (q21.run q154)))) (q9 (q14.run (q21.run q154))) (q15 (q21.run q154)) (q22 q154) :); (Transfer.doneBase q21.stage _ (Transfer.finish _ _ q153 q156) :) :);
          (Transfer.discharge _ _ q24 _ _ q20 q158 :) :); (Transfer.discharge _ _ q17 _ _ q13 q159 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q160 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
          (@Transfer.Prog.models_empty q1) q3)) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q164 :)
        exact Transfer.doneClose _ _ q166); clear x y hx hy; intro capture capture capture x y); simp [SlotList.size, Bundle.prod, SlotList.prod, SlotList.ofFamily]
  (set_option backward.isDefEq.respectTransparency false in
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q7 := fun (q2 : Tropic.Good q4 false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q2)
   let q9 := Tropic.Step.two q4
   let q10 := countOre z (prodOre z x y)
   have q11 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) 3 (countOre z x) 11 rfl rfl
   have q12 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) 2 (countOre z y) 11 rfl rfl
   have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) 4 (countOre z x + countOre z y) 11 rfl rfl
   have q14 := @Eq.refl (Obj.El (fixed ℝ)) (countOre z x + countOre z y)
   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14)
   have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) _ _ q13 q10 _ (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) (@Tropic.Op.subRow q4 q10 _))
   have q17 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
   have q23 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) 5 (Tropic.Op.sub q4 q10 (countOre z x + countOre z y)) 11 rfl rfl
   have q24 := Tropic.Op.eqSub q4 q10 (countOre z x + countOre z y)
   have q25 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) q24 this
   have q30 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) 0 q5 11 rfl rfl
   have q33 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) 1 q10 11 rfl rfl
   have q34 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h =>
     countOre z x + countOre z y) fun h => Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q36 := fun (q1 : ¬Fine z (prodOre z x y)) => have q21 := (fun (q18 : Tropic.Cmp q4 q9 q10 (countOre z x)) => have q19 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ _ _ q11 q5 _ (@Tropic.spot_intro q4 _ 0 q5 11 rfl rfl) hx
     (@Tropic.Step.cmp_link q4 q9 q10 _ q18 (@Tropic.Step.cmp_z q4 _ q10 q5 q1)) (@Tropic.Mag.rootMark q4 _)) _ (@Tropic.Mag.weak q4 _ _ q9 q10 _ (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) _ _ q11 q18 (@Tropic.Step.cmp_z q4 _ q10 q5 q1)
     (@Tropic.Mag.twoMark q4 _)) :); have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q5 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) q1 q7 _ q19 (@Tropic.checked q4 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q20 :) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q21) :); have q28 := (fun (q8 : ¬Tropic.Cmp q4 q9 q10 (countOre z y)) =>
     have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q8) (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q23 q25) :); (Tropic.Lin.finish q4
     ({ base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => q10) fun h => countOre z y)) (Tropic.fork q4 3 (fun h => countOre z x) (Tropic.fork q4 4 (fun h => countOre z x + countOre z y) fun h =>
     Tropic.Op.sub q4 q10 (countOre z x + countOre z y))) }) false q10 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 5))))
     (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) (Tropic.Step.cmp_z q4 (Scale.v z.G) q10 q5 q1) :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.cmp_z q4
     (Scale.v z.G) q10 q5 q1) :); have q31 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q30 hy q29 (Tropic.Mag.rootMark q4 (Scale.v z.G)) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _ (@Tropic.Mag.weak q4 _ _ q9 q10 _
     (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl) _ _ q12 (Classical.byContradiction q28) (Tropic.Step.cmp_z q4 (Scale.v z.G) q10 q5 q1) (@Tropic.Mag.twoMark q4 _)) :);
     have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q33 q1 q7 _ q32 q34 :); (Tropic.Mag.finish _ _ q35 :)
   exact Classical.byContradiction q36)

def normOre (x : z.Ore a) : ℝˢ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Frame.normOre (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Ore z a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Frame.normOre ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q15
         (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
       exact Transfer.doneClose _ _ q22))

def feeOre (x : z.Ore a) : ℝˢ :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Frame.feeOre (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Bundle (delta% (delta% ρ.1).2).C (delta% ρ.2)) (Ore z a) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) x) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q18 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q17 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
         (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ a.val q5 q6 q10) :);
         have q15 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.2.C ρ.2) (Ore z a) _ x _ q11 q14 q12 :); have q16 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Frame.feeOre ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q15
         (@Transfer.tr_std q10.stage Type ℝ) :); (Transfer.doneBase q10.stage _ q16 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q9 q17 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q20 :)
       exact Transfer.doneClose _ _ q22))

def feeMap (x : z.Ore a) (f : z.Map a b) : Oracle.Read :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) × Shape.Hom
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Oracle.Reader) (fun ρ => Frame.feeMap (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) × Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2)) (Map z a b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) × Shape (delta% (delta% ρ.1).2).g) (fun ρ => Bundle (delta% (delta% (delta% ρ.1).1).2).C (delta% (delta% ρ.1).2))
    (Ore z a) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape (delta% ρ.2).g) (fun ρ => Shape (delta% (delta% ρ.1).2).g) (shapes z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape (delta% ρ.2).g) (shapes z)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (delta% a.1)) (delta% b.1)) x) f) Oracle.Read (by
      (set_option backward.isDefEq.respectTransparency false in
       have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Shape (q2 (q4.run i)).g)
         (q6 : Rep q4.stage a.val q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q8 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q8 :); have q37 := (fun (q10 : Reidx q4.stage)
         (q11 : (i : ShelfModel.Sample) → Bundle (q2 (q4.run (q10.run i))).C (q5 (q10.run i))) (q12 : Rep q10.stage x q11) => have q35 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Shape (q2 (q4.run (q10.run
         (q13.run i)))).g) (q15 : Rep q13.stage b.val q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
         (Rep.reidx (Rep.reidx q3 q4) q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run i))) q16 (@Rep.reidx _ _ _ a.val _
         (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ q14 q17 q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q18 :);
         have q34 := (fun (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Shape.Hom (q5 (q10.run (q13.run (q20.run i)))) (q14 (q20.run i))) (q22 : Rep q20.stage f q21) => have q23 := (Rep.reidx (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q4) q10) q13) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q23 :);
         have q25 := (Rep.reidx (@Rep.reidx _ _ _ a.val _ (@Rep.reidx _ _ _ a.val q5 q6 q10) q13) q20 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (shapes z) _ a.val _ (fun i => q5 (q10.run (q13.run
         (q20.run i)))) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (shapes z) _ b.val _ (fun i => q14 (q20.run i)) q26 (@Rep.reidx _ _ _ b.val q14 q15 q20) :); have q28 := (Transfer.Prog.models_push _
         (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Ore z a) _ x _ (fun i => q11 (q13.run (q20.run i))) q27 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q11 q12 q13) q20) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2)
         (Map z a b) _ f _ q21 q28 q22 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World) (@Transfer.Prog.models_empty q20.stage)
         (@Transfer.tr_std q20.stage Type Oracle.World) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q30 (@Transfer.tr_std q20.stage Type ℝ) :);
         have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.fits _ (fun ρ => Oracle.Reader) (fun ρ => Frame.feeMap ρ.1.1.1.1.2 ρ.1.2 ρ.2) _ Oracle.Read _ q29 q32 :);
         (Transfer.doneBase q20.stage _ q33 :) :); (Transfer.discharge _ _ (Map z a b) _ _ q19 q34 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10))) q35 :) :); (Transfer.discharge _ _ (Ore z a) _ _ q9 q37 :) :); (Transfer.discharge _ _ (shapes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q40 :)
       exact Transfer.doneClose _ _ q42))
