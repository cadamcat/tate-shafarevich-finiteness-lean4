-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.FQ.Press.Sink

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

variable {z : Input} (ω : Oracle.Eye)

def songs (x : Bed z) (v : Mode z) : Obj.{1} :=
  Transfer.Prog.readType ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K
    (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x)

/-- Test on encoding group. -/
abbrev Song (x : Bed z) (v : Mode z) : Type 1 := songs x v

namespace Song
variable {x y : Bed z} {v : Mode z}

instance : Zero (Song x v) := ⟨(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens
  (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x)
  (songs x v) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                      (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C)))
                                      (q9 : Rep q7.stage x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                      (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :);
                                      have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                      (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
                                      Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z)
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) (songs x v) (fun i =>
                                      ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (modes z) _ _
                                      (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                    exact Transfer.doneClose _ _ q21)))⟩
set_option maxHeartbeats 4000000 in
instance : Add (Song x v) := ⟨fun t u => Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (fun ρ => Test (Clock.ports
  (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2).A) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A)
  (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option
  (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (songs x v) (Transfer.Prog.push
  ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z)
  (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t) u) (songs x v) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              let q17 := songs x v
                                              have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q38 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                                (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q36 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C)))
                                                (q9 : Rep q7.stage x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :);
                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                                (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q35 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run i)))).K (q5 (q7.run
                                                (q14.run i)))) (q8 (q14.run i)).A) (q16 : Rep q14.stage t q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
                                                (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5
                                                (q7.run (q14.run i))) q18 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                (beds z) _ x _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q20 :); have q34 := (fun
                                                (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run (q22.run i))))).K (q5 (q7.run (q14.run (q22.run i))))) (q8 (q14.run (q22.run i))).A)
                                                (q24 : Rep q22.stage u q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                (fun i => q2 (q4.run (q7.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) q22 :);
                                                have q28 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q22.run i)))) q26 q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8 (q14.run (q22.run i))) q28 (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22) :); have q30 := (Transfer.Prog.models_push _
                                                (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q17 _ t _ (fun i => q15 (q22.run i)) q29 (@Rep.reidx _ q17 _ t q15 q16 q22) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Test
                                                (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q17 _ u _ q23 q30 q24 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q29 :);
                                                have q33 := (@Transfer.Prog.fits q22.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
                                                (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => ρ.1.2 + ρ.2)
                                                (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test
                                                (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q17 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
                                                (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z)
                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) u) q17
                                                (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q22.run i))))⟩, q5 (q7.run (q14.run (q22.run i)))⟩, q8 (q14.run (q22.run i))⟩, q15 (q22.run i)⟩, q23 i⟩) q31 q32 :);
                                                (Transfer.doneBase q22.stage _ q33 :) :); (Transfer.discharge _ _ q17 _ _ q21 q34 :) :); (Transfer.discharge _ _ q17 _ _ q13 q35 :) :); (Transfer.discharge _ _ (beds z) _ _
                                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q36 :) :);
                                                (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q38 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q40 :)
                                              exact Transfer.doneClose _ _ q42))⟩
set_option maxHeartbeats 4000000 in
instance : LE (Song x v) := ⟨fun t u => Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (fun ρ =>
  (delta% (delta% ρ.1).2) ≤ (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (songs x v)
  (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))
  (delta% ρ.2).A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t) u)⟩

set_option maxHeartbeats 4000000 in
def pull (t : Song y v) (f : Link x y) : Song x v := Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Slab (Catalog.Sym
  (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) × Slab.Hom (delta% (delta% ρ.1).2)
  (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2).A)
  (fun ρ => Test.pull (delta% (delta% ρ.1).2) (DFunLike.coe (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Slab
  (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) × Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (fun ρ => Slab.Hom
  (delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) (links x y) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Slab
  (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2).A) (songs y v)
  (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)))
  (beds z) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) y) x) t) f) (songs x v) (by
                                                         (set_option backward.isDefEq.respectTransparency false in
                                                          let q10 := beds z
                                                          have q49 := fun (q1 : ShelfModel.Stage) => have q47 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q45 := (fun (q4 : Reidx q1)
                                                            (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q43 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                                            (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage y q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
                                                            (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _
                                                            (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                                                            (Catalog.tokens ρ.1.2.C))) q10 _ y _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q13 :); have q42 := (fun
                                                            (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q15.run i)))).K (q5 (q7.run (q15.run i)))) (q8 (q15.run i)).A)
                                                            (q17 : Rep q15.stage t q16) => have q40 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run (q15.run
                                                            (q18.run i))))).C))) (q20 : Rep q18.stage x q19) => have q21 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q18 :); have q22 := (Transfer.Prog.models_push _
                                                            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage) q21 :);
                                                            have q23 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 _ x _ q19 q22 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                                            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ y _ (fun i => q8 (q15.run (q18.run i))) q23 (@Rep.reidx _ q10 _ y _ (@Rep.reidx _ q10 _ y q8 q9 q15) q18) :);
                                                            have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q24 :); have q39 := (fun (q26 : Reidx q18.stage) (q27 : (i : ShelfModel.Sample) → Slab.Hom (q19
                                                            (q26.run i)) (q8 (q15.run (q18.run (q26.run i))))) (q28 : Rep q26.stage f q27) => have q29 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
                                                            (@Rep.reidx _ _ _ v q5 q6 q7) q15) q18) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q18.run
                                                            (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.f _ q21 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _
                                                            (fun i => q5 (q7.run (q15.run (q18.run (q26.run i))))) q30 q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ y _
                                                            (fun i => q8 (q15.run (q18.run (q26.run i)))) q31 (@Rep.reidx _ q10 _ y _ (@Rep.reidx _ q10 _ y _ (@Rep.reidx _ q10 _ y q8 q9 q15) q18) q26) :);
                                                            have q33 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q10 _ x _ (fun i => q19 (q26.run i)) q32 (@Rep.reidx _ q10 _ x q19 q20 q26) :);
                                                            have q34 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) _ t _ (fun i => q16 (q18.run (q26.run i))) q33 (@Rep.reidx _ _ _ t _
                                                            (@Rep.reidx _ _ _ t q16 q17 q18) q26) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links x y) _ f _ q27 q34 q28 :);
                                                            have q36 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q19 (q26.run i)) q31 (@Rep.reidx _ q10 _ x q19 q20 q26) :);
                                                            have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q36 :); have q38 := (@Transfer.Prog.fits q26.stage
                                                            ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test
                                                            (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2
                                                            (DFunLike.coe ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym
                                                            (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links x y) (Transfer.Prog.push
                                                            ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test
                                                            (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                            (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym
                                                            (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                            (fixed Frame) Transfer.Prog.empty z.f) v) y) x) t) f) (songs x v) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q18.run (q26.run i)))))⟩, q5 (q7.run (q15.run (q18.run
                                                            (q26.run i))))⟩, q8 (q15.run (q18.run (q26.run i)))⟩, q19 (q26.run i)⟩, q16 (q18.run (q26.run i))⟩, q27 i⟩) q35 q37 :); (Transfer.doneBase q26.stage _ q38 :) :);
                                                            (Transfer.discharge _ _ (links x y) _ _ q25 q39 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx q3 q4) q7) q15))) q40 :) :); (Transfer.discharge _ _
                                                            (songs y v) _ _ q14 q42 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                            (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q43 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q45 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q47 :)
                                                          exact Transfer.doneClose _ _ q49))

def play (t : Song x v) : Reel x.stage v := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (fun ρ => Tape (delta% (delta% ρ.1).2).c (Clock.ports (delta% (delta% (delta% (delta% ρ.1).1).1).2).K (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Slab.play
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens
  (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t)
  (tapes (Bed.stage x) v) (by
                                                (set_option backward.isDefEq.respectTransparency false in
                                                 let q22 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f
                                                 have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab
                                                   (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q28 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q7.run i))).K.V)
                                                   (q9 : Rep q7.stage v q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage)
                                                   (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q8 q10 q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab
                                                   (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ x q5 q6 q7) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                                   (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q27 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run i)))).K (q8
                                                   (q14.run i))) (q5 (q7.run (q14.run i))).A) (q16 : Rep q14.stage t q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run
                                                   (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
                                                   (modes z) _ v _ (fun i => q8 (q14.run i)) q17 (@Rep.reidx _ _ _ v q8 q9 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                   (beds z) _ x _ (fun i => q5 (q7.run (q14.run i))) q18 (Rep.reidx (@Rep.reidx _ _ _ x q5 q6 q7) q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Test
                                                   (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _
                                                   (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q17 (Rep.reidx (@Rep.reidx _ _ _ x q5 q6 q7) q14)) :); have q23 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
                                                   (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) q22 (Bed.stage x) (fun i => ⟨PUnit.unit, q2 (q4.run (q7.run (q14.run i)))⟩) (fun i => (q5 (q7.run (q14.run i))).c) q17 q21 :);
                                                   have q24 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q8 (q14.run i)) q23 (@Rep.reidx _ _ _ v q8 q9 q14) :);
                                                   have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q24 :); have q26 := (@Transfer.Prog.fits q14.stage
                                                   ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c
                                                   (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                   (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                   (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) q22 v) x) t) (tapes (Bed.stage x) v) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run
                                                   (q14.run i)))⟩, q8 (q14.run i)⟩, q5 (q7.run (q14.run i))⟩, q15 i⟩) q20 q25 :); (Transfer.doneBase q14.stage _ q26 :) :); (Transfer.discharge _ _ (songs x v) _ _ q13 q27 :) :);
                                                   (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                                                   (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q28 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                   (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
                                                 exact Transfer.doneClose _ _ q34))

def reader (t : Song x v) :=
  t.play.reader - (0 : Song x v).play.reader

def gross (t : Song x v) := t.play.fare ω

/-- Price on top of starts (net of empty-test gross). -/
def price (t : Song x v) := t.gross ω - (0 : Song x v).gross ω

def Clear (t : Song x v) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2))
    (delta% ρ.2).A) (fun ρ => Test.Additive (delta% ρ.2) ∧ Qualified (admits (delta% (delta% (delta% (delta% ρ.1).1).1).2).book (delta% (delta% (delta% ρ.1).1).2)) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A)
    (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
    (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t)
def Bound (t : Song x v) (H : ℝˢ) := Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports
  (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) × ℝ) (fun ρ => Test.Bounded (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab
  (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) × Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) × Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Test (Clock.ports (delta% (delta% (delta% ρ.1).1).2).K (delta% (delta% ρ.1).2)) (delta% ρ.2).A)
  (songs x v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option (delta% ρ.2).K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option
  (delta% ρ.2).K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) x) t) H)

/-- Working-size, additive, qualified. -/
structure Good (t : Song x v) : Prop where
  ready : x.Ready
  clear : t.Clear
  bounded : ∃ H, z.G.Mod H ∧ t.Bound H

variable {t u : Song x v}

theorem Good.play (h : t.Good) : t.play.Good := by
  refine ⟨h.ready.sound, ?_, ?_⟩
  · (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A}, Test.Additive t ∧ Qualified (admits capture.book v) t → Qualified
       (admits capture.book v) (Slab.play x t).t from (by
        set_option backward.isDefEq.respectTransparency false in
        have q63 := fun (q30 : ShelfModel.Stage) => have q61 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q59 := (fun (q33 : Reidx q30) (q34 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q31
          (q33.run i)).C))) (q35 : Rep q33.stage x q34) => have q57 := (fun (q36 : Reidx q33.stage) (q37 : (i : ShelfModel.Sample) → Option (q31 (q33.run (q36.run i))).K.V) (q38 : Rep q36.stage v q37) =>
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx q32 q33) q36) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q37 q39 q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q34
          (q36.run i)) q40 (@Rep.reidx _ _ _ x q34 q35 q36) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q41 :); have q56 := (fun (q43 : Reidx q36.stage)
          (q44 : (i : ShelfModel.Sample) → Test (Clock.ports (q31 (q33.run (q36.run (q43.run i)))).K (q37 (q43.run i))) (q34 (q36.run (q43.run i))).A) (q45 : Rep q43.stage t q44) => have q46 := (Rep.reidx (Rep.reidx
          (Rep.reidx q32 q33) q36) q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run (q36.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) q46 :);
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q37 (q43.run i)) q47 (@Rep.reidx _ _ _ v q37 q38 q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q34 (q36.run (q43.run i))) q48 (Rep.reidx (@Rep.reidx _ _ _ x q34 q35 q36) q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (songs x v) _ t _ q44 q49 q45 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q47 (Rep.reidx (@Rep.reidx _ _ _ x q34 q35 q36) q43)) :);
          have q52 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (Bed.stage x) (fun i => ⟨PUnit.unit, q31 (q33.run (q36.run (q43.run i)))⟩) (fun i => (q34 (q36.run (q43.run i))).c) q47 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q37
          (q43.run i)) q52 (Rep.reidx q38 q43) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q53 :); have q55 := (@Transfer.Prog.fits q43.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ =>
          Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) (tapes (Bed.stage x) v) (fun i => ⟨⟨⟨⟨PUnit.unit, q31 (q33.run (q36.run (q43.run i)))⟩, q37 (q43.run i)⟩, q34 (q36.run
          (q43.run i))⟩, q44 i⟩) q50 q54 :); (Transfer.doneBase q43.stage _ q55 :) :); (Transfer.discharge _ _ (songs x v) _ _ q42 q56 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q30 _ _ z.f q31 q32 q33))) q57 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q30 _ _ _ _
          (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ z.f _ q31 (@Transfer.Prog.models_empty q30) q32)) q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q61 :)
        have q78 := fun (q1 : ShelfModel.Stage) => have q76 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q74 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q72 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :);
          have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q71 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run
          (q14.run i)))).K (q5 (q7.run (q14.run i)))) (q8 (q14.run i)).A) (q16 : Rep q14.stage t q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run i))) q17
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :);
          have q20 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q15 q19 q16 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q20 :); have q69 := (fun (q22 : Reidx q14.stage) (q23 : ∀ (i : ShelfModel.Sample), Test.Additive (q15 (q22.run i)) ∧ Qualified (admits (q2 (q4.run (q7.run (q14.run (q22.run i))))).book (q5
          (q7.run (q14.run (q22.run i))))) (q15 (q22.run i))) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
          (q4.run (q7.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q24 :); have q26 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) q22 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q14.run (q22.run i)))) q25 q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q25
          (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22)) :); have q29 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage x) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q7.run
          (q14.run (q22.run i))))⟩, q5 (q7.run (q14.run (q22.run i)))⟩) (fun i => (q8 (q14.run (q22.run i))).c) q27 q28 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q63) _
          (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q27 (@Rep.reidx _ _ _ x _ (Rep.reidx q9 q14) q22)) (@Rep.reidx _ _ _ t q15 q16 q22)) :); have q65 := (@Transfer.Prog.models_push q22.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes (Bed.stage x) v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage x)) (Song.play t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q14.run (q22.run i))))⟩, q5 (q7.run (q14.run (q22.run i)))⟩, (q8
          (q14.run (q22.run i))).c⟩) (fun i => Slab.play (q8 (q14.run (q22.run i))) (q15 (q22.run i))) q29 q64 :); have q66 := (Transfer.Prog.tr_readProp _ (fun ρ => Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2.t) _ _ q65 :);
          have q68 := (Transfer.finish (Reel.Clean (Song.play t)) _ q66 (fun (q67 : ShelfModel.Sample) => q0 _ (q23 q67)) :); (Transfer.doneBase q22.stage _ q68 :) :); (Transfer.dischargeProof _ _ _ (clear h) _ q21 q69 :) :);
          (Transfer.discharge _ _ (songs x v) _ _ q13 q71 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q72 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q74 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q76 :)
        exact Transfer.doneClose _ _ q78); clear x v t play h; intro capture v x t c); exact c.2.pull
  · obtain ⟨a,ma,hx⟩ := h.ready.bounds
    obtain ⟨b,mb,bt⟩ := h.bounded
    refine ⟨max a b,ma.max mb,?_⟩
    (suffices q0 : ∀ (capture : Frame) {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} (a : ℝ), Slab.Clamp x a → ∀ {v : Option capture.K.V} {t : Test (Clock.ports capture.K v) x.A} (b : ℝ), Test.Bounded t b → Block.Clamp (Tape.block
       (Slab.play x t)) (max a b) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q74 := fun (q41 : ShelfModel.Stage) => have q72 := (fun (q42 : ShelfModel.Sample → Frame) (q43 : Rep q41 z.f q42) => have q70 := (fun (q44 : Reidx q41) (q45 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q42
          (q44.run i)).C))) (q46 : Rep q44.stage x q45) => have q68 := (fun (q47 : Reidx q44.stage) (q48 : (i : ShelfModel.Sample) → Option (q42 (q44.run (q47.run i))).K.V) (q49 : Rep q47.stage v q48) =>
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q42 (q44.run (q47.run i))) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx (Rep.reidx q43 q44) q47) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q48 q50 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q45
          (q47.run i)) q51 (@Rep.reidx _ _ _ x q45 q46 q47) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q52 :); have q67 := (fun (q54 : Reidx q47.stage)
          (q55 : (i : ShelfModel.Sample) → Test (Clock.ports (q42 (q44.run (q47.run (q54.run i)))).K (q48 (q54.run i))) (q45 (q47.run (q54.run i))).A) (q56 : Rep q54.stage t q55) => have q57 := (Rep.reidx (Rep.reidx
          (Rep.reidx q43 q44) q47) q54 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q42 (q44.run (q47.run (q54.run i)))) (@Transfer.Prog.models_empty q54.stage) q57 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q48 (q54.run i)) q58 (@Rep.reidx _ _ _ v q48 q49 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q45 (q47.run (q54.run i))) q59 (Rep.reidx (@Rep.reidx _ _ _ x q45 q46 q47) q54) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A)
          (songs x v) _ t _ q55 q60 q56 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q58 (Rep.reidx (@Rep.reidx _ _ _ x q45 q46 q47) q54)) :);
          have q63 := (@Transfer.Prog.models_push q54.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f)
          (Bed.stage x) (fun i => ⟨PUnit.unit, q42 (q44.run (q47.run (q54.run i)))⟩) (fun i => (q45 (q47.run (q54.run i))).c) q58 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) (modes z) _ v _ (fun i => q48
          (q54.run i)) q63 (Rep.reidx q49 q54) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q64 :); have q66 := (@Transfer.Prog.fits q54.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ =>
          Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) (tapes (Bed.stage x) v) (fun i => ⟨⟨⟨⟨PUnit.unit, q42 (q44.run (q47.run (q54.run i)))⟩, q48 (q54.run i)⟩, q45 (q47.run
          (q54.run i))⟩, q55 i⟩) q61 q65 :); (Transfer.doneBase q54.stage _ q66 :) :); (Transfer.discharge _ _ (songs x v) _ _ q53 q67 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q41 _ _ z.f q42 q43 q44))) q68 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q41 _ _ _ _
          (@Transfer.Prog.models_push q41 (PUnit.{1}) _ _ _ z.f _ q42 (@Transfer.Prog.models_empty q41) q43)) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 (Type 2) Frame) q72 :)
        have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q96 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
          (q4.run i)).C))) (q6 : Rep q4.stage x q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) (beds z) _ x _ q5 q9 q6 :); have q94 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage a q7) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => Slab.Clamp ρ.1.2 ρ.2) _ _ q11 :); have q93 := (fun (q13 : Reidx q4.stage)
          (q14 : ∀ (i : ShelfModel.Sample), Slab.Clamp (q5 (q13.run i)) (q7 (q13.run i))) => have q91 := (fun (q15 : Reidx q13.stage) (q16 : (i : ShelfModel.Sample) → Option (q2 (q4.run (q13.run (q15.run i)))).K.V)
          (q17 : Rep q15.stage v q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q13.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q13) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ q16 q18 q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
          (beds z) _ x _ (fun i => q5 (q13.run (q15.run i))) q19 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q5 q6 q13) q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q20 :);
          have q90 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q13.run (q15.run (q22.run i))))).K (q16 (q22.run i))) (q5 (q13.run (q15.run (q22.run i)))).A) (q24 : Rep q22.stage t q23) =>
          have q27 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q13) q15) q22 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q13.run (q15.run (q22.run i)))))
          (@Transfer.Prog.models_empty q22.stage) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q16 (q22.run i)) q28 (Rep.reidx q17 q22) :); have q30 := (Rep.reidx (@Rep.reidx _ _ _ x _
          (@Rep.reidx _ _ _ x q5 q6 q13) q15) q22 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ (fun i => q5 (q13.run (q15.run (q22.run i)))) q29 q30 :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q23 q31 q24 :); have q88 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q22.stage b q25) =>
          have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ q25 q32 q26 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ q33 :); have q87 := (fun (q35 : Reidx q22.stage)
          (q36 : ∀ (i : ShelfModel.Sample), Test.Bounded (q23 (q35.run i)) (q25 (q35.run i))) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q27 q35)) (@Rep.reidx _ _ _ x _ q30 q35)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q13.run (q15.run (q22.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _ q27 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V)
          (modes z) _ v _ (fun i => q16 (q22.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q17 q22) q35) :); have q40 := (@Transfer.Prog.models_push q35.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage x)
          (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q13.run (q15.run (q22.run (q35.run i)))))⟩, q16 (q22.run (q35.run i))⟩) (fun i => (q5 (q13.run (q15.run (q22.run (q35.run i))))).c) q39 q37 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q74) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ _ _ x _ _ q39 (@Rep.reidx _ _ _ x _ q30 q35)) (@Rep.reidx _ _ _ t q23 q24 q35)) :);
          have q76 := (@Transfer.Prog.models_push q35.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (tapes (Bed.stage x) v)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (Bed.stage x)) (Song.play t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q13.run (q15.run (q22.run (q35.run i)))))⟩, q16 (q22.run (q35.run i))⟩, (q5
          (q13.run (q15.run (q22.run (q35.run i))))).c⟩) (fun i => Slab.play (q5 (q13.run (q15.run (q22.run (q35.run i))))) (q23 (q35.run i))) q40 q75 :); have q77 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q13) q15) q22) q35 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q7 (q13.run (q15.run (q22.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ b _ (fun i => q25 (q35.run i)) q78 (Rep.reidx q26 q35) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a b) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ (max a b) _ (fun i => max (q7 (q13.run (q15.run (q22.run (q35.run i))))) (q25 (q35.run i))) q76 q80 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => Block.Clamp (Tape.block ρ.1.2) ρ.2) _ _ q81 :);
          have q85 := (fun (q83 : ShelfModel.Sample) => q0 _ _ (q14 (q15.run (q22.run (q35.run q83)))) _ (q36 q83) :); have q86 := (Transfer.finish (Reel.Clamp (Song.play t) (max a b)) _ q82 q85 :); (Transfer.doneBase q35.stage _ q86 :) :);
          (Transfer.dischargeProof _ _ _ bt _ q34 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage Type ℝ) q88 :) :); (Transfer.discharge _ _ (songs x v) _ _ q21 q90 :) :); (Transfer.discharge _ _ (modes z) _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q13))) q91 :) :);
          (Transfer.dischargeProof _ _ _ hx _ q12 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q94 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q98 :)
        exact Transfer.doneClose _ _ q100); clear x v t play h a ma hx b mb bt; intro capture x a hx v t b bt)
    exact ⟨hx.mono (le_max_left ..),
      Test.bounded_pull.mpr (bt.mono (le_max_right ..))⟩

theorem good_zero (hx : x.Ready) (v) : Good (0 : Song x v) :=
  ⟨hx, by (suffices q0 : ∀ (capture : Frame), ∀ (x6 : Option capture.K.V), ∀ {x7 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, @And (@Test.Additive (Clock.ports capture.K x6) x7.A _ 0) (@Qualified (Clock.ports capture.K x6) x7.A
             (admits capture.book x6) 0) from (by
              set_option backward.isDefEq.respectTransparency false in
              have q33 := fun (q13 : ShelfModel.Stage) => have q31 := (fun (q14 : ShelfModel.Sample → Frame) (q15 : Rep q13 z.f q14) => have q29 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → Option (q14 (q16.run i)).K.V)
                (q18 : Rep q16.stage v q17) => have q27 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q14 (q16.run (q19.run i))).C))) (q21 : Rep q19.stage x q20) =>
                have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q14 (q16.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx q15 q16) q19) :);
                have q23 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q17 (q19.run i)) q22 (@Rep.reidx _ _ _ v q17 q18 q19) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q20 q23 q21 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q24 :); have q26 := (@Transfer.Prog.fits q19.stage
                ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push
                ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z)
                (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) (songs x v) (fun i => ⟨⟨⟨PUnit.unit, q14 (q16.run (q19.run i))⟩, q17 (q19.run i)⟩, q20 i⟩) q24 q25 :);
                (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
                (@Rep.reidx q13 _ _ z.f q14 q15 q16))) q27 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _ (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ z.f _ q14
                (@Transfer.Prog.models_empty q13) q15)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Frame) q31 :)
              have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q43 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
                (q6 : Rep q4.stage v q5) => have q41 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
                have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q12 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Test
                (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ 0 _ (fun i => 0) q12 q34 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q35 :);
                have q39 := (fun (q37 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q37))) (q5 (q7.run q37)) (q8 q37) :); (Transfer.doneBase q7.stage _ (Transfer.finish (@Clear z x v 0) _ q36 q39) :) :); (Transfer.discharge _ _
                (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q41 :) :); (Transfer.discharge _ _ (modes z) _ _
                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q43 :) :);
                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q45 :)
              exact Transfer.doneClose _ _ q47); clear x good_zero hx v; intro capture v x); simp,
   0, z.G.mod_zero, by (suffices q0 : ∀ (capture : Frame), ∀ (x6 : Option capture.K.V), ∀ {x7 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, @Test.Bounded (Clock.ports capture.K x6) x7.A 0 0 from (by
                           set_option backward.isDefEq.respectTransparency false in
                           have q33 := fun (q13 : ShelfModel.Stage) => have q31 := (fun (q14 : ShelfModel.Sample → Frame) (q15 : Rep q13 z.f q14) => have q29 := (fun (q16 : Reidx q13) (q17 : (i : ShelfModel.Sample) → Option (q14
                             (q16.run i)).K.V) (q18 : Rep q16.stage v q17) => have q27 := (fun (q19 : Reidx q16.stage) (q20 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q14 (q16.run (q19.run i))).C)))
                             (q21 : Rep q19.stage x q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q14 (q16.run (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx
                             (Rep.reidx q15 q16) q19) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q17 (q19.run i)) q22 (@Rep.reidx _ _ _ v q17 q18 q19) :);
                             have q24 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q20 q23 q21 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                             (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q24 :); have q26 := (@Transfer.Prog.fits q19.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
                             (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push
                             ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) (songs x v) (fun i => ⟨⟨⟨PUnit.unit, q14 (q16.run
                             (q19.run i))⟩, q17 (q19.run i)⟩, q20 i⟩) q24 q25 :); (Transfer.doneBase q19.stage _ q26 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q13 _ _ z.f q14 q15 q16))) q27 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q13 _ _ _ _
                             (@Transfer.Prog.models_push q13 (PUnit.{1}) _ _ _ z.f _ q14 (@Transfer.Prog.models_empty q13) q15)) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Frame) q31 :)
                           have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q44 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
                             (q6 : Rep q4.stage v q5) => have q42 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
                             have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                             have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab
                             (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ q12 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Test
                             (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ 0 _ (fun i => 0) q12 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q35 (@Transfer.tr_std q7.stage ℝ 0) :);
                             have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ q36 :); have q40 := (fun (q38 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run q38))) (q5 (q7.run q38)) (q8 q38) :);
                             (Transfer.doneBase q7.stage _ (Transfer.finish (@Bound z x v 0 0) _ q37 q40) :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                             (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q42 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q46 :)
                           exact Transfer.doneClose _ _ q48); clear x good_zero hx v; intro capture v x); simp⟩

theorem Good.add (h : t.Good) (k : u.Good) : (t+u).Good := by
  obtain ⟨a,p,r⟩ := h.bounded
  obtain ⟨b,q,s⟩ := k.bounded
  refine ⟨h.ready, ?_, max a b,p.max q,?_⟩
  · (suffices qqq0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A}, Test.Additive t ∧ Qualified
       (admits capture.book v) t → ∀ {u : Test (Clock.ports capture.K v) x.A}, Test.Additive u ∧ Qualified (admits capture.book v) u → Test.Additive (t + u) ∧ Qualified (admits capture.book v) (t + u) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq7 := modes z
        let qq11 := beds z
        let qq19 := songs x v
        have qq87 := fun (qq47 : ShelfModel.Stage) => have qq85 := (fun (qq48 : ShelfModel.Sample → Frame) (qq49 : Rep qq47 z.f qq48) => have qq83 := (fun (qq50 : Reidx qq47) (qq51 : (i : ShelfModel.Sample) → Option (qq48 (qq50.run i)).K.V)
          (qq52 : Rep qq50.stage v qq51) => have qq81 := (fun (qq53 : Reidx qq50.stage) (qq54 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq48 (qq50.run (qq53.run i))).C))) (qq55 : Rep qq53.stage x qq54) =>
          have qq56 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq48 (qq50.run (qq53.run i))) (@Transfer.Prog.models_empty qq53.stage) (Rep.reidx (Rep.reidx qq49 qq50) qq53) :);
          have qq57 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq51 (qq53.run i)) qq56 (@Rep.reidx _ qq7 _ v qq51 qq52 qq53) :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) qq11 _ x _ qq54 qq57 qq55 :); have qq59 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq58 :); have qq80 := (fun (qq60 : Reidx qq53.stage)
          (qq61 : (i : ShelfModel.Sample) → Test (Clock.ports (qq48 (qq50.run (qq53.run (qq60.run i)))).K (qq51 (qq53.run (qq60.run i)))) (qq54 (qq60.run i)).A) (qq62 : Rep qq60.stage t qq61) => have qq63 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq49 qq50) qq53) qq60 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq48 (qq50.run (qq53.run (qq60.run i)))) (@Transfer.Prog.models_empty qq60.stage) qq63 :);
          have qq65 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq51 (qq53.run (qq60.run i))) qq64 (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq51 qq52 qq53) qq60) :);
          have qq66 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq54 (qq60.run i)) qq65 (Rep.reidx qq55 qq60) :); have qq67 := (Transfer.Prog.rep_readType _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq66 :); have qq79 := (fun (qq68 : Reidx qq60.stage) (qq69 : (i : ShelfModel.Sample) → Test (Clock.ports (qq48 (qq50.run (qq53.run (qq60.run (qq68.run i))))).K (qq51 (qq53.run (qq60.run
          (qq68.run i))))) (qq54 (qq60.run (qq68.run i))).A) (qq70 : Rep qq68.stage u qq69) => have qq71 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq48 (qq50.run (qq53.run (qq60.run (qq68.run i)))))
          (@Transfer.Prog.models_empty qq68.stage) (Rep.reidx qq63 qq68) :); have qq72 := (Rep.reidx (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq51 qq52 qq53) qq60) qq68 :); have qq73 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) qq7 _ v _ (fun i => qq51 (qq53.run (qq60.run (qq68.run i)))) qq71 qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq54 (qq60.run
          (qq68.run i))) qq73 (@Rep.reidx _ qq11 _ x _ (Rep.reidx qq55 qq60) qq68) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ t _ (fun i => qq61 (qq68.run i)) qq74
          (@Rep.reidx _ qq19 _ t qq61 qq62 qq68) :); have qq76 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) qq19 _ u _ qq69 qq75 qq70 :); have qq77 := (Transfer.Prog.rep_readType _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq74 :); have qq78 := (@Transfer.Prog.fits qq68.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) qq19
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) u) qq19 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq48 (qq50.run (qq53.run (qq60.run (qq68.run i))))⟩, qq51 (qq53.run (qq60.run (qq68.run i)))⟩, qq54 (qq60.run (qq68.run i))⟩, qq61
          (qq68.run i)⟩, qq69 i⟩) qq76 qq77 :); (Transfer.doneBase qq68.stage _ qq78 :) :); (Transfer.discharge _ _ qq19 _ _ qq67 qq79 :) :); (Transfer.discharge _ _ qq19 _ _ qq59 qq80 :) :); (Transfer.discharge _ _ qq11 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq47 _ _ z.f qq48 qq49 qq50))) qq81 :) :); (Transfer.discharge _ _ qq7 _ _
          (@Transfer.Prog.rep_readType qq47 _ _ _ _ (@Transfer.Prog.models_push qq47 (PUnit.{1}) _ _ _ z.f _ qq48 (@Transfer.Prog.models_empty qq47) qq49)) qq83 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq47 (Type 2) Frame) qq85 :)
        have qq109 := fun (qq1 : ShelfModel.Stage) => have qq107 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq105 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Option (qq2 (qq4.run i)).K.V)
          (qq6 : Rep qq4.stage v qq5) => have qq103 := (fun (qq8 : Reidx qq4.stage) (qq9 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq8.run i))).C))) (qq10 : Rep qq8.stage x qq9) =>
          have qq12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run i))) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq8) :);
          have qq13 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run i)) qq12 (@Rep.reidx _ qq7 _ v qq5 qq6 qq8) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) qq11 _ x _ qq9 qq13 qq10 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq14 :); have qq102 := (fun (qq16 : Reidx qq8.stage)
          (qq17 : (i : ShelfModel.Sample) → Test (Clock.ports (qq2 (qq4.run (qq8.run (qq16.run i)))).K (qq5 (qq8.run (qq16.run i)))) (qq9 (qq16.run i)).A) (qq18 : Rep qq16.stage t qq17) => have qq20 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq3 qq4) qq8) qq16 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run (qq16.run i)))) (@Transfer.Prog.models_empty qq16.stage) qq20 :);
          have qq22 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run i))) qq21 (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq5 qq6 qq8) qq16) :);
          have qq23 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run i)) qq22 (Rep.reidx qq10 qq16) :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ t _ qq17 qq23 qq18 :); have qq25 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ qq24 :); have qq100 := (fun
          (qq26 : Reidx qq16.stage) (qq27 : ∀ (i : ShelfModel.Sample), Test.Additive (qq17 (qq26.run i)) ∧ Qualified (admits (qq2 (qq4.run (qq8.run (qq16.run (qq26.run i))))).book (qq5 (qq8.run (qq16.run (qq26.run i))))) (qq17
          (qq26.run i))) => have qq28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run (qq16.run (qq26.run i))))) (@Transfer.Prog.models_empty qq26.stage) (Rep.reidx qq20 qq26) :);
          have qq29 := (Rep.reidx (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq5 qq6 qq8) qq16) qq26 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run
          (qq26.run i)))) qq28 qq29 :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run (qq26.run i))) qq30 (@Rep.reidx _ qq11 _ x _
          (Rep.reidx qq10 qq16) qq26) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq31 :); have qq99 := (fun (qq33 : Reidx qq26.stage) (qq34 : (i : ShelfModel.Sample) → Test
          (Clock.ports (qq2 (qq4.run (qq8.run (qq16.run (qq26.run (qq33.run i)))))).K (qq5 (qq8.run (qq16.run (qq26.run (qq33.run i)))))) (qq9 (qq16.run (qq26.run (qq33.run i)))).A) (qq35 : Rep qq33.stage u qq34) =>
          have qq36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run (qq16.run (qq26.run (qq33.run i)))))) (@Transfer.Prog.models_empty qq33.stage) (@Rep.reidx _ _ _ z.f _
          (Rep.reidx qq20 qq26) qq33) :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run (qq26.run (qq33.run i))))) qq36 (Rep.reidx qq29 qq33) :); have qq38 := (Rep.reidx
          (@Rep.reidx _ qq11 _ x _ (Rep.reidx qq10 qq16) qq26) qq33 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run (qq26.run
          (qq33.run i)))) qq37 qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ u _ qq34 qq39 qq35 :); have qq41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Test.Additive ρ.2 ∧ Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ qq40 :); have qq97 := (fun (qq42 : Reidx qq33.stage) (qq43 : ∀ (i : ShelfModel.Sample), Test.Additive (qq34 (qq42.run i)) ∧ Qualified (admits (qq2 (qq4.run
          (qq8.run (qq16.run (qq26.run (qq33.run (qq42.run i))))))).book (qq5 (qq8.run (qq16.run (qq26.run (qq33.run (qq42.run i))))))) (qq34 (qq42.run i))) => have qq44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
          (fun i => qq2 (qq4.run (qq8.run (qq16.run (qq26.run (qq33.run (qq42.run i))))))) (@Transfer.Prog.models_empty qq42.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq20 qq26) qq33) qq42) :);
          have qq45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run (qq26.run (qq33.run (qq42.run i)))))) qq44 (Rep.reidx (Rep.reidx qq29 qq33) qq42) :);
          have qq46 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run (qq26.run (qq33.run (qq42.run i))))) qq45 (@Rep.reidx _ qq11 _ x _ qq38 qq42) :);
          have qq88 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ t _ (fun i => qq17 (qq26.run (qq33.run (qq42.run i)))) qq46 (@Rep.reidx _ qq19 _ t _ (@Rep.reidx _ qq19 _ t _
          (@Rep.reidx _ qq19 _ t qq17 qq18 qq26) qq33) qq42) :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) qq19 _ u _ (fun i => qq34 (qq42.run i)) qq88
          (@Rep.reidx _ qq19 _ u qq34 qq35 qq42) :); have qq90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq87) _ qq89 :); have qq91 := (Transfer.Prog.models_push _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ (t + u) _ (fun i => qq17 (qq26.run (qq33.run (qq42.run i))) + qq34 (qq42.run i)) qq46 qq90 :); have qq92 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ qq91 :); have qq95 := (fun (qq93 : ShelfModel.Sample) => qqq0 _ (qq27 (qq33.run (qq42.run qq93))) (qq43 qq93) :); (Transfer.doneBase qq42.stage _ (Transfer.finish (Clear
          (t + u)) _ qq92 qq95) :) :); (Transfer.dischargeProof _ _ _ (clear k) _ qq41 qq97 :) :); (Transfer.discharge _ _ qq19 _ _ qq32 qq99 :) :); (Transfer.dischargeProof _ _ _ (clear h) _ qq25 qq100 :) :);
          (Transfer.discharge _ _ qq19 _ _ qq15 qq102 :) :); (Transfer.discharge _ _ qq11 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx qq1 _ _ z.f qq2 qq3 qq4))) qq103 :) :); (Transfer.discharge _ _ qq7 _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ z.f _ qq2
          (@Transfer.Prog.models_empty qq1) qq3)) qq105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq107 :)
        exact Transfer.doneClose _ _ qq109); clear x v t u add h k r s; intro capture v x t i u j); exact ⟨i.1.add j.1,i.2.add j.2⟩
  · (suffices qqq0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym
       (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A} (a : ℝ), Test.Bounded t a → ∀ {u : Test (Clock.ports capture.K v) x.A} (b : ℝ), Test.Bounded u b → Test.Bounded (t + u) (max a b) from (by
        set_option backward.isDefEq.respectTransparency false in
        let qq7 := modes z
        let qq11 := beds z
        let qq19 := songs x v
        have qq93 := fun (qq53 : ShelfModel.Stage) => have qq91 := (fun (qq54 : ShelfModel.Sample → Frame) (qq55 : Rep qq53 z.f qq54) => have qq89 := (fun (qq56 : Reidx qq53) (qq57 : (i : ShelfModel.Sample) → Option (qq54 (qq56.run i)).K.V)
          (qq58 : Rep qq56.stage v qq57) => have qq87 := (fun (qq59 : Reidx qq56.stage) (qq60 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq54 (qq56.run (qq59.run i))).C))) (qq61 : Rep qq59.stage x qq60) =>
          have qq62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq54 (qq56.run (qq59.run i))) (@Transfer.Prog.models_empty qq59.stage) (Rep.reidx (Rep.reidx qq55 qq56) qq59) :);
          have qq63 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq57 (qq59.run i)) qq62 (@Rep.reidx _ qq7 _ v qq57 qq58 qq59) :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) qq11 _ x _ qq60 qq63 qq61 :); have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq64 :); have qq86 := (fun (qq66 : Reidx qq59.stage)
          (qq67 : (i : ShelfModel.Sample) → Test (Clock.ports (qq54 (qq56.run (qq59.run (qq66.run i)))).K (qq57 (qq59.run (qq66.run i)))) (qq60 (qq66.run i)).A) (qq68 : Rep qq66.stage t qq67) => have qq69 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq55 qq56) qq59) qq66 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq54 (qq56.run (qq59.run (qq66.run i)))) (@Transfer.Prog.models_empty qq66.stage) qq69 :);
          have qq71 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq57 (qq59.run (qq66.run i))) qq70 (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq57 qq58 qq59) qq66) :);
          have qq72 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq60 (qq66.run i)) qq71 (Rep.reidx qq61 qq66) :); have qq73 := (Transfer.Prog.rep_readType _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq72 :); have qq85 := (fun (qq74 : Reidx qq66.stage) (qq75 : (i : ShelfModel.Sample) → Test (Clock.ports (qq54 (qq56.run (qq59.run (qq66.run (qq74.run i))))).K (qq57 (qq59.run (qq66.run
          (qq74.run i))))) (qq60 (qq66.run (qq74.run i))).A) (qq76 : Rep qq74.stage u qq75) => have qq77 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq54 (qq56.run (qq59.run (qq66.run (qq74.run i)))))
          (@Transfer.Prog.models_empty qq74.stage) (Rep.reidx qq69 qq74) :); have qq78 := (Rep.reidx (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq57 qq58 qq59) qq66) qq74 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ =>
          Option ρ.2.K.V) qq7 _ v _ (fun i => qq57 (qq59.run (qq66.run (qq74.run i)))) qq77 qq78 :); have qq80 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq60 (qq66.run
          (qq74.run i))) qq79 (@Rep.reidx _ qq11 _ x _ (Rep.reidx qq61 qq66) qq74) :); have qq81 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ t _ (fun i => qq67 (qq74.run i)) qq80
          (@Rep.reidx _ qq19 _ t qq67 qq68 qq74) :); have qq82 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) qq19 _ u _ qq75 qq81 qq76 :); have qq83 := (Transfer.Prog.rep_readType _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq80 :); have qq84 := (@Transfer.Prog.fits qq74.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) qq19
          (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) qq7 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) t) u) qq19 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, qq54 (qq56.run (qq59.run (qq66.run (qq74.run i))))⟩, qq57 (qq59.run (qq66.run (qq74.run i)))⟩, qq60 (qq66.run (qq74.run i))⟩, qq67
          (qq74.run i)⟩, qq75 i⟩) qq82 qq83 :); (Transfer.doneBase qq74.stage _ qq84 :) :); (Transfer.discharge _ _ qq19 _ _ qq73 qq85 :) :); (Transfer.discharge _ _ qq19 _ _ qq65 qq86 :) :); (Transfer.discharge _ _ qq11 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq53 _ _ z.f qq54 qq55 qq56))) qq87 :) :); (Transfer.discharge _ _ qq7 _ _
          (@Transfer.Prog.rep_readType qq53 _ _ _ _ (@Transfer.Prog.models_push qq53 (PUnit.{1}) _ _ _ z.f _ qq54 (@Transfer.Prog.models_empty qq53) qq55)) qq89 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq53 (Type 2) Frame) qq91 :)
        have qq122 := fun (qq1 : ShelfModel.Stage) => have qq120 := (fun (qq2 : ShelfModel.Sample → Frame) (qq3 : Rep qq1 z.f qq2) => have qq118 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Option (qq2 (qq4.run i)).K.V)
          (qq6 : Rep qq4.stage v qq5) => have qq116 := (fun (qq8 : Reidx qq4.stage) (qq9 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (qq2 (qq4.run (qq8.run i))).C))) (qq10 : Rep qq8.stage x qq9) =>
          have qq12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run i))) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx (Rep.reidx qq3 qq4) qq8) :);
          have qq13 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run i)) qq12 (@Rep.reidx _ qq7 _ v qq5 qq6 qq8) :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) qq11 _ x _ qq9 qq13 qq10 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq14 :); have qq115 := (fun (qq16 : Reidx qq8.stage)
          (qq17 : (i : ShelfModel.Sample) → Test (Clock.ports (qq2 (qq4.run (qq8.run (qq16.run i)))).K (qq5 (qq8.run (qq16.run i)))) (qq9 (qq16.run i)).A) (qq18 : Rep qq16.stage t qq17) => have qq22 := (Rep.reidx (Rep.reidx
          (Rep.reidx qq3 qq4) qq8) qq16 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run (qq16.run i)))) (@Transfer.Prog.models_empty qq16.stage) qq22 :);
          have qq24 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run i))) qq23 (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq5 qq6 qq8) qq16) :);
          have qq25 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run i)) qq24 (Rep.reidx qq10 qq16) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ t _ qq17 qq25 qq18 :); have qq113 := (fun (qq20 : ShelfModel.Sample → ℝ) (qq21 : Rep qq16.stage a qq20) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ a _ qq20 qq26 qq21 :); have qq28 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ qq27 :); have qq112 := (fun (qq29 : Reidx qq16.stage) (qq30 : ∀ (i : ShelfModel.Sample), Test.Bounded (qq17
          (qq29.run i)) (qq20 (qq29.run i))) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run (qq16.run (qq29.run i))))) (@Transfer.Prog.models_empty qq29.stage)
          (Rep.reidx qq22 qq29) :); have qq32 := (Rep.reidx (@Rep.reidx _ qq7 _ v _ (@Rep.reidx _ qq7 _ v qq5 qq6 qq8) qq16) qq29 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run
          (qq16.run (qq29.run i)))) qq31 qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run (qq29.run i))) qq33 (@Rep.reidx _ qq11 _ x _
          (Rep.reidx qq10 qq16) qq29) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ qq34 :); have qq111 := (fun (qq36 : Reidx qq29.stage) (qq37 : (i : ShelfModel.Sample) → Test
          (Clock.ports (qq2 (qq4.run (qq8.run (qq16.run (qq29.run (qq36.run i)))))).K (qq5 (qq8.run (qq16.run (qq29.run (qq36.run i)))))) (qq9 (qq16.run (qq29.run (qq36.run i)))).A) (qq38 : Rep qq36.stage u qq37) =>
          have qq41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => qq2 (qq4.run (qq8.run (qq16.run (qq29.run (qq36.run i)))))) (@Transfer.Prog.models_empty qq36.stage) (@Rep.reidx _ _ _ z.f _
          (Rep.reidx qq22 qq29) qq36) :); have qq42 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run (qq29.run (qq36.run i))))) qq41 (Rep.reidx qq32 qq36) :); have qq43 := (Rep.reidx
          (@Rep.reidx _ qq11 _ x _ (Rep.reidx qq10 qq16) qq29) qq36 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run (qq29.run
          (qq36.run i)))) qq42 qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ u _ qq37 qq44 qq38 :); have qq109 := (fun (qq39 : ShelfModel.Sample → ℝ)
          (qq40 : Rep qq36.stage b qq39) => have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ b _ qq39 qq45 qq40 :); have qq47 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ qq46 :);
          have qq108 := (fun (qq48 : Reidx qq36.stage) (qq49 : ∀ (i : ShelfModel.Sample), Test.Bounded (qq37 (qq48.run i)) (qq39 (qq48.run i))) => have qq50 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i =>
          qq2 (qq4.run (qq8.run (qq16.run (qq29.run (qq36.run (qq48.run i))))))) (@Transfer.Prog.models_empty qq48.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx qq22 qq29) qq36) qq48) :);
          have qq51 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) qq7 _ v _ (fun i => qq5 (qq8.run (qq16.run (qq29.run (qq36.run (qq48.run i)))))) qq50 (Rep.reidx (Rep.reidx qq32 qq36) qq48) :);
          have qq52 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) qq11 _ x _ (fun i => qq9 (qq16.run (qq29.run (qq36.run (qq48.run i))))) qq51 (@Rep.reidx _ qq11 _ x _ qq43 qq48) :);
          have qq94 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ t _ (fun i => qq17 (qq29.run (qq36.run (qq48.run i)))) qq52 (@Rep.reidx _ qq19 _ t _ (@Rep.reidx _ qq19 _ t _
          (@Rep.reidx _ qq19 _ t qq17 qq18 qq29) qq36) qq48) :); have qq95 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) qq19 _ u _ (fun i => qq37 (qq48.run i)) qq94
          (@Rep.reidx _ qq19 _ u qq37 qq38 qq48) :); have qq96 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq93) _ qq95 :); have qq97 := (Transfer.Prog.models_push _ (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) qq19 _ (t + u) _ (fun i => qq17 (qq29.run (qq36.run (qq48.run i))) + qq37 (qq48.run i)) qq52 qq96 :); have qq98 := (Rep.reidx (Rep.reidx (Rep.reidx qq21 qq29) qq36) qq48 :);
          have qq99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => qq20 (qq29.run (qq36.run (qq48.run i)))) (@Transfer.Prog.models_empty qq48.stage) qq98 :); have qq100 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
          (fixed ℝ) _ b _ (fun i => qq39 (qq48.run i)) qq99 (Rep.reidx qq40 qq48) :); have qq101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax a b) _ qq100 :); have qq102 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) (fixed ℝ) _ (max a b) _ (fun i => max (qq20 (qq29.run (qq36.run (qq48.run i)))) (qq39 (qq48.run i))) qq97 qq101 :); have qq103 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ qq102 :); have qq106 := (fun
          (qq104 : ShelfModel.Sample) => qqq0 _ _ (qq30 (qq36.run (qq48.run qq104))) _ (qq49 qq104) :); have qq107 := (Transfer.finish (Bound (t + u) (max a b)) _ qq103 qq106 :); (Transfer.doneBase qq48.stage _ qq107 :) :);
          (Transfer.dischargeProof _ _ _ s _ qq47 qq108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq36.stage Type ℝ) qq109 :) :); (Transfer.discharge _ _ qq19 _ _ qq35 qq111 :) :);
          (Transfer.dischargeProof _ _ _ r _ qq28 qq112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq16.stage Type ℝ) qq113 :) :); (Transfer.discharge _ _ qq19 _ _ qq15 qq115 :) :); (Transfer.discharge _ _ qq11 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ z.f qq2 qq3 qq4))) qq116 :) :); (Transfer.discharge _ _ qq7 _ _
          (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ z.f _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) qq118 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Frame) qq120 :)
        exact Transfer.doneClose _ _ qq122); clear x v t u add h k a p r b q s; intro capture v x t a r u b s)
    exact Test.bounded_add.mpr ⟨r.mono (le_max_left ..),s.mono (le_max_right ..)⟩

theorem Good.pull (h : t.Good) (f : Link y x) (hy : y.Ready) : (t.pull f).Good := by
  obtain ⟨a,p,r⟩ := h.bounded
  refine ⟨hy, ?_, a,p,?_⟩
  · (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A}, Test.Additive t ∧ Qualified (admits capture.book v) t → ∀ {y : Slab (Catalog.Sym
       (Catalog.tokens capture.C))} (f : Slab.Hom y x), Test.Additive (Test.pull t (DFunLike.coe f)) ∧ Qualified (admits capture.book v) (Test.pull t (DFunLike.coe f)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := beds z
        have q86 := fun (q39 : ShelfModel.Stage) => have q84 := (fun (q40 : ShelfModel.Sample → Frame) (q41 : Rep q39 z.f q40) => have q82 := (fun (q42 : Reidx q39) (q43 : (i : ShelfModel.Sample) → Option (q40 (q42.run i)).K.V)
          (q44 : Rep q42.stage v q43) => have q80 := (fun (q45 : Reidx q42.stage) (q46 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q40 (q42.run (q45.run i))).C))) (q47 : Rep q45.stage x q46) =>
          have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q40 (q42.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q41 q42) q45) :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q43 (q45.run i)) q48 (@Rep.reidx _ _ _ v q43 q44 q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ x _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q50 :); have q79 := (fun (q52 : Reidx q45.stage)
          (q53 : (i : ShelfModel.Sample) → Test (Clock.ports (q40 (q42.run (q45.run (q52.run i)))).K (q43 (q45.run (q52.run i)))) (q46 (q52.run i)).A) (q54 : Rep q52.stage t q53) => have q58 := (Rep.reidx (Rep.reidx
          (Rep.reidx q41 q42) q45) q52 :); have q77 := (fun (q55 : Reidx q52.stage) (q56 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q40 (q42.run (q45.run (q52.run (q55.run i))))).C))) (q57 : Rep q55.stage y q56) =>
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q40 (q42.run (q45.run (q52.run (q55.run i))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q58 q55) :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 _ y _ q56 q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _
          (fun i => q46 (q52.run (q55.run i))) q60 (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x q46 q47 q52) q55) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q61 :); have q76 := (fun
          (q63 : Reidx q55.stage) (q64 : (i : ShelfModel.Sample) → Slab.Hom (q56 (q63.run i)) (q46 (q52.run (q55.run (q63.run i))))) (q65 : Rep q63.stage f q64) => have q66 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q43 q44 q45) q52) q55) q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q40 (q42.run (q45.run (q52.run (q55.run (q63.run i))))))
          (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q58 q55) q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q43 (q45.run (q52.run (q55.run
          (q63.run i))))) q67 q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q46 (q52.run (q55.run (q63.run i)))) q68 (@Rep.reidx _ q10 _ x _
          (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x q46 q47 q52) q55) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q10 _ y _ (fun i => q56 (q63.run i)) q69
          (@Rep.reidx _ q10 _ y q56 q57 q63) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ (fun i => q53 (q55.run (q63.run i))) q70 (@Rep.reidx _ _ _ t _
          (@Rep.reidx _ _ _ t q53 q54 q55) q63) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ q64 q71 q65 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ y _ (fun i => q56 (q63.run i)) q68 (@Rep.reidx _ q10 _ y q56 q57 q63) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q73 :);
          have q75 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test
          (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2 (DFunLike.coe ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ =>
          Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.1.2.C))) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) y) t) f) (songs y v) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q40 (q42.run (q45.run (q52.run (q55.run (q63.run i)))))⟩, q43
          (q45.run (q52.run (q55.run (q63.run i))))⟩, q46 (q52.run (q55.run (q63.run i)))⟩, q56 (q63.run i)⟩, q53 (q55.run (q63.run i))⟩, q64 i⟩) q72 q74 :); (Transfer.doneBase q63.stage _ q75 :) :); (Transfer.discharge _ _
          (links y x) _ _ q62 q76 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
          (Rep.reidx q41 q42) q45) q52))) q77 :) :); (Transfer.discharge _ _ (songs x v) _ _ q51 q79 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q39 _ _ z.f q40 q41 q42))) q80 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q39 _ _ _ _ (@Transfer.Prog.models_push q39 (PUnit.{1}) _ _ _ z.f _ q40
          (@Transfer.Prog.models_empty q39) q41)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 2) Frame) q84 :)
        have q110 := fun (q1 : ShelfModel.Stage) => have q108 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q106 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q104 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q13 :); have q103 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run
          (q15.run i)))).K (q5 (q7.run (q15.run i)))) (q8 (q15.run i)).A) (q17 : Rep q15.stage t q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q18
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run i)) q19 (Rep.reidx q9 q15) :);
          have q21 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q16 q20 q17 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Additive ρ.2 ∧ Qualified
          (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q21 :); have q101 := (fun (q23 : Reidx q15.stage) (q24 : ∀ (i : ShelfModel.Sample), Test.Additive (q16 (q23.run i)) ∧ Qualified (admits (q2 (q4.run (q7.run (q15.run (q23.run i))))).book (q5
          (q7.run (q15.run (q23.run i))))) (q16 (q23.run i))) => have q99 := (fun (q25 : Reidx q23.stage) (q26 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run (q15.run (q23.run (q25.run i)))))).C)))
          (q27 : Rep q25.stage y q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q23.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage)
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q23) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 _ y _ q26 q28 q27 :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run (q23.run (q25.run i)))) q29 (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x _
          (Rep.reidx q9 q15) q23) q25) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q30 :); have q36 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q5 q6 q7) q15) q23) q25 :); have q98 := (fun (q32 : Reidx q25.stage) (q33 : (i : ShelfModel.Sample) → Slab.Hom (q26 (q32.run i)) (q8 (q15.run (q23.run (q25.run (q32.run i)))))) (q34 : Rep q32.stage f q33) =>
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q23.run (q25.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.f _
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q23) q25) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run
          (q23.run (q25.run (q32.run i)))))) q35 (Rep.reidx q36 q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ y _ (fun i => q26 (q32.run i)) q37
          (@Rep.reidx _ q10 _ y q26 q27 q32) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run (q23.run (q25.run (q32.run i))))) q37 (@Rep.reidx _ q10 _ x _
          (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q23) q25) q32) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q10 _ y _ (fun i => q26 (q32.run i)) q87
          (@Rep.reidx _ q10 _ y q26 q27 q32) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ (fun i => q16 (q23.run (q25.run (q32.run i)))) q88 (@Rep.reidx _ _ _ t _
          (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q16 q17 q23) q25) q32) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ q33 q89 q34 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q86) _ q90 :); have q92 := (@Transfer.Prog.models_push q32.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs y v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) y) (Song.pull t f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q23.run (q25.run
          (q32.run i))))))⟩, q5 (q7.run (q15.run (q23.run (q25.run (q32.run i)))))⟩, q26 (q32.run i)⟩) (fun i => Test.pull (q16 (q23.run (q25.run (q32.run i)))) (DFunLike.coe (q33 i))) q38 q91 :); have q93 := (Transfer.Prog.tr_readProp _
          (fun ρ => Test.Additive ρ.2 ∧ Qualified (admits ρ.1.1.1.2.book ρ.1.1.2) ρ.2) _ _ q92 :); have q96 := (fun (q94 : ShelfModel.Sample) => @q0 _ _ _ _ (q24 (q25.run (q32.run q94))) (q26 (q32.run q94)) (q33 q94) :);
          have q97 := (Transfer.finish (Clear (Song.pull t f)) _ q93 q96 :); (Transfer.doneBase q32.stage _ q97 :) :); (Transfer.discharge _ _ (links y x) _ _ q31 q98 :) :); (Transfer.discharge _ _ q10 _ _
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q23))) q99 :) :);
          (Transfer.dischargeProof _ _ _ (clear h) _ q22 q101 :) :); (Transfer.discharge _ _ (songs x v) _ _ q14 q103 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q104 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q106 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q108 :)
        exact Transfer.doneClose _ _ q110); clear x y v t pull h f hy r; intro capture v x t i y f); exact ⟨i.1.pull f,i.2.pull⟩
  · (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A} (a : ℝ), Test.Bounded t a → ∀ {y : Slab (Catalog.Sym
       (Catalog.tokens capture.C))} (f : Slab.Hom y x), Test.Bounded (Test.pull t (DFunLike.coe f)) a from (by
        set_option backward.isDefEq.respectTransparency false in
        let q10 := beds z
        have q89 := fun (q42 : ShelfModel.Stage) => have q87 := (fun (q43 : ShelfModel.Sample → Frame) (q44 : Rep q42 z.f q43) => have q85 := (fun (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → Option (q43 (q45.run i)).K.V)
          (q47 : Rep q45.stage v q46) => have q83 := (fun (q48 : Reidx q45.stage) (q49 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q43 (q45.run (q48.run i))).C))) (q50 : Rep q48.stage x q49) =>
          have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q44 q45) q48) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q46 (q48.run i)) q51 (@Rep.reidx _ _ _ v q46 q47 q48) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ x _ q49 q52 q50 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q53 :); have q82 := (fun (q55 : Reidx q48.stage)
          (q56 : (i : ShelfModel.Sample) → Test (Clock.ports (q43 (q45.run (q48.run (q55.run i)))).K (q46 (q48.run (q55.run i)))) (q49 (q55.run i)).A) (q57 : Rep q55.stage t q56) => have q61 := (Rep.reidx (Rep.reidx
          (Rep.reidx q44 q45) q48) q55 :); have q80 := (fun (q58 : Reidx q55.stage) (q59 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q43 (q45.run (q48.run (q55.run (q58.run i))))).C))) (q60 : Rep q58.stage y q59) =>
          have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q48.run (q55.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q61 q58) :);
          have q63 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 _ y _ q59 q62 q60 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _
          (fun i => q49 (q55.run (q58.run i))) q63 (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x q49 q50 q55) q58) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q64 :); have q79 := (fun
          (q66 : Reidx q58.stage) (q67 : (i : ShelfModel.Sample) → Slab.Hom (q59 (q66.run i)) (q49 (q55.run (q58.run (q66.run i))))) (q68 : Rep q66.stage f q67) => have q69 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q46 q47 q48) q55) q58) q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q43 (q45.run (q48.run (q55.run (q58.run (q66.run i))))))
          (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q61 q58) q66) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q46 (q48.run (q55.run (q58.run
          (q66.run i))))) q70 q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q49 (q55.run (q58.run (q66.run i)))) q71 (@Rep.reidx _ q10 _ x _
          (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x q49 q50 q55) q58) q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q10 _ y _ (fun i => q59 (q66.run i)) q72
          (@Rep.reidx _ q10 _ y q59 q60 q66) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ (fun i => q56 (q58.run (q66.run i))) q73 (@Rep.reidx _ _ _ t _
          (@Rep.reidx _ _ _ t q56 q57 q58) q66) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ q67 q74 q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.2.C))) q10 _ y _ (fun i => q59 (q66.run i)) q71 (@Rep.reidx _ q10 _ y q59 q60 q66) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q76 :);
          have q78 := (@Transfer.Prog.fits q66.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test
          (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2 (DFunLike.coe ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ =>
          Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.1.1.2.C))) q10 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) y) t) f) (songs y v) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q43 (q45.run (q48.run (q55.run (q58.run (q66.run i)))))⟩, q46
          (q48.run (q55.run (q58.run (q66.run i))))⟩, q49 (q55.run (q58.run (q66.run i)))⟩, q59 (q66.run i)⟩, q56 (q58.run (q66.run i))⟩, q67 i⟩) q75 q77 :); (Transfer.doneBase q66.stage _ q78 :) :); (Transfer.discharge _ _
          (links y x) _ _ q65 q79 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx
          (Rep.reidx q44 q45) q48) q55))) q80 :) :); (Transfer.discharge _ _ (songs x v) _ _ q54 q82 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q42 _ _ z.f q43 q44 q45))) q83 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42 (PUnit.{1}) _ _ _ z.f _ q43
          (@Transfer.Prog.models_empty q42) q44)) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Frame) q87 :)
        have q116 := fun (q1 : ShelfModel.Stage) => have q114 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q112 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2 (q4.run i)).K.V)
          (q6 : Rep q4.stage v q5) => have q110 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C))) (q9 : Rep q7.stage x q8) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.models_push _
          (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q11 (@Rep.reidx _ _ _ v q5 q6 q7) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q13 :); have q109 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run
          (q15.run i)))).K (q5 (q7.run (q15.run i)))) (q8 (q15.run i)).A) (q17 : Rep q15.stage t q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run i))))
          (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run i))) q20
          (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run i)) q21 (Rep.reidx q9 q15) :);
          have q23 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q16 q22 q17 :); have q107 := (fun (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q15.stage a q18) =>
          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ q18 q23 q19 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Test.Bounded ρ.1.2 ρ.2) _ _ q24 :); have q106 := (fun (q26 : Reidx q15.stage)
          (q27 : ∀ (i : ShelfModel.Sample), Test.Bounded (q16 (q26.run i)) (q18 (q26.run i))) => have q104 := (fun (q28 : Reidx q26.stage) (q29 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run (q15.run
          (q26.run (q28.run i)))))).C))) (q30 : Rep q28.stage y q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q26.run (q28.run i))))))
          (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q26) q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
          (Catalog.tokens ρ.2.C))) q10 _ y _ q29 q31 q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run (q26.run (q28.run i)))) q32 (@Rep.reidx _ q10 _ x _
          (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q26) q28) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q33 :); have q39 := (Rep.reidx (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v _
          (@Rep.reidx _ _ _ v q5 q6 q7) q15) q26) q28 :); have q103 := (fun (q35 : Reidx q28.stage) (q36 : (i : ShelfModel.Sample) → Slab.Hom (q29 (q35.run i)) (q8 (q15.run (q26.run (q28.run (q35.run i)))))) (q37 : Rep q35.stage f q36) =>
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q15.run (q26.run (q28.run (q35.run i))))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ z.f _
          (@Rep.reidx _ _ _ z.f _ (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q26) q28) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run (q15.run
          (q26.run (q28.run (q35.run i)))))) q38 (Rep.reidx q39 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ y _ (fun i => q29 (q35.run i)) q40
          (@Rep.reidx _ q10 _ y q29 q30 q35) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 _ x _ (fun i => q8 (q15.run (q26.run (q28.run (q35.run i))))) q40 (@Rep.reidx _ q10 _ x _
          (@Rep.reidx _ q10 _ x _ (@Rep.reidx _ q10 _ x _ (Rep.reidx q9 q15) q26) q28) q35) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q10 _ y _ (fun i => q29 (q35.run i)) q90
          (@Rep.reidx _ q10 _ y q29 q30 q35) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ (fun i => q16 (q26.run (q28.run (q35.run i)))) q91 (@Rep.reidx _ _ _ t _
          (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q16 q17 q26) q28) q35) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links y x) _ f _ q36 q92 q37 :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q89) _ q93 :); have q95 := (@Transfer.Prog.models_push q35.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
          (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs y v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
          (fun ρ => Option ρ.2.K.V) (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) y) (Song.pull t f) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run (q15.run (q26.run (q28.run
          (q35.run i))))))⟩, q5 (q7.run (q15.run (q26.run (q28.run (q35.run i)))))⟩, q29 (q35.run i)⟩) (fun i => Test.pull (q16 (q26.run (q28.run (q35.run i)))) (DFunLike.coe (q36 i))) q41 q94 :); have q96 := (Rep.reidx (Rep.reidx
          (Rep.reidx q19 q26) q28) q35 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ a _ (fun i => q18 (q26.run (q28.run (q35.run i)))) q95 q96 :); have q98 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Test.Bounded ρ.1.2 ρ.2) _ _ q97 :); have q101 := (fun (q99 : ShelfModel.Sample) => @q0 _ _ _ _ _ (q27 (q28.run (q35.run q99))) (q29 (q35.run q99)) (q36 q99) :); have q102 := (Transfer.finish (Bound
          (Song.pull t f) a) _ q98 q101 :); (Transfer.doneBase q35.stage _ q102 :) :); (Transfer.discharge _ _ (links y x) _ _ q34 q103 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q15) q26))) q104 :) :); (Transfer.dischargeProof _ _ _ r _ q25 q106 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℝ) q107 :) :); (Transfer.discharge _ _ (songs x v) _ _ q14 q109 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q110 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q114 :)
        exact Transfer.doneClose _ _ q116); clear x y v t pull h f hy a p r; intro capture v x t a r y f); exact Test.bounded_pull.mpr r

theorem Good.record (h : t.Good) : Record ω t.play (t.gross ω) :=
  h.play.record _

theorem Good.reads (h : t.Good) : Reads z ω t.reader (t.price ω) :=
  (h.record ω).reads.sub ((good_zero h.ready v).record ω).reads

@[simp] theorem price_zero : (0 : Song x v).price ω = 0 := sub_self _

theorem Good.mono (h : t.Good) (k : u.Good) (l : t ≤ u) :
    t.price ω ≤ u.price ω := by
  unfold price
  refine sub_le_sub ((h.record ω).mono (k.record ω) ?_) le_rfl
  (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t u : Test (Clock.ports capture.K v) x.A}, t ≤ u → Tape.scene (Slab.play x t) ≤ Tape.scene (Slab.play x u) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q8 := modes z
      let q12 := beds z
      let q20 := songs x v
      let q67 := tapes (Bed.stage x) v
      have q76 := fun (q42 : ShelfModel.Stage) => have q74 := (fun (q43 : ShelfModel.Sample → Frame) (q44 : Rep q42 z.f q43) => have q72 := (fun (q45 : Reidx q42) (q46 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q43
        (q45.run i)).C))) (q47 : Rep q45.stage x q46) => have q70 := (fun (q48 : Reidx q45.stage) (q49 : (i : ShelfModel.Sample) → Option (q43 (q45.run (q48.run i))).K.V) (q50 : Rep q48.stage v q49) =>
        have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q43 (q45.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q44 q45) q48) :); have q52 := (Transfer.Prog.models_push _
        (fun ρ => Option ρ.2.K.V) q8 _ v _ q49 q51 q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q46 (q48.run i)) q52 (@Rep.reidx _ q12 _ x q46 q47 q48) :);
        have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q53 :); have q69 := (fun (q55 : Reidx q48.stage) (q56 : (i : ShelfModel.Sample) → Test (Clock.ports (q43 (q45.run (q48.run
        (q55.run i)))).K (q49 (q55.run i))) (q46 (q48.run (q55.run i))).A) (q57 : Rep q55.stage t q56) => have q58 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q45) q48) q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q43 (q45.run (q48.run (q55.run i)))) (@Transfer.Prog.models_empty q55.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q49 (q55.run i)) q59
        (@Rep.reidx _ q8 _ v q49 q50 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q46 (q48.run (q55.run i))) q60 (Rep.reidx
        (@Rep.reidx _ q12 _ x q46 q47 q48) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q20 _ t _ q56 q61 q57 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ q12 _ x _ _ q59 (Rep.reidx (@Rep.reidx _ q12 _ x q46 q47 q48) q55)) :); have q64 := (@Transfer.Prog.models_push q55.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, q43 (q45.run (q48.run (q55.run i)))⟩) (fun i => (q46 (q48.run
        (q55.run i))).c) q59 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q8 _ v _ (fun i => q49 (q55.run i)) q64 (Rep.reidx q50 q55) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q65 :); have q68 := (@Transfer.Prog.fits q55.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) t) q67 (fun i => ⟨⟨⟨⟨PUnit.unit, q43 (q45.run (q48.run (q55.run i)))⟩, q49 (q55.run i)⟩, q46
        (q48.run (q55.run i))⟩, q56 i⟩) q62 q66 :); (Transfer.doneBase q55.stage _ q68 :) :); (Transfer.discharge _ _ q20 _ _ q54 q69 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q42 q4 _ z.f q43 q44 q45))) q70 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q42 _ _ _ _ (@Transfer.Prog.models_push q42
        (PUnit.{1}) _ q4 _ z.f _ q43 (@Transfer.Prog.models_empty q42) q44)) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Frame) q74 :)
      have q114 := fun (q81 : ShelfModel.Stage) => have q112 := (fun (q82 : ShelfModel.Sample → Frame) (q83 : Rep q81 z.f q82) => have q110 := (fun (q84 : Reidx q81) (q85 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q82
        (q84.run i)).C))) (q86 : Rep q84.stage x q85) => have q108 := (fun (q87 : Reidx q84.stage) (q88 : (i : ShelfModel.Sample) → Option (q82 (q84.run (q87.run i))).K.V) (q89 : Rep q87.stage v q88) =>
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q82 (q84.run (q87.run i))) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q83 q84) q87) :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => Option ρ.2.K.V) q8 _ v _ q88 q90 q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q85 (q87.run i)) q91 (@Rep.reidx _ q12 _ x q85 q86 q87) :);
        have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q92 :); have q107 := (fun (q94 : Reidx q87.stage) (q95 : (i : ShelfModel.Sample) → Test (Clock.ports (q82 (q84.run (q87.run
        (q94.run i)))).K (q88 (q94.run i))) (q85 (q87.run (q94.run i))).A) (q96 : Rep q94.stage u q95) => have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q83 q84) q87) q94 :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q82 (q84.run (q87.run (q94.run i)))) (@Transfer.Prog.models_empty q94.stage) q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q88 (q94.run i)) q98
        (@Rep.reidx _ q8 _ v q88 q89 q94) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q85 (q87.run (q94.run i))) q99 (Rep.reidx
        (@Rep.reidx _ q12 _ x q85 q86 q87) q94) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q20 _ u _ q95 q100 q96 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ q12 _ x _ _ q98 (Rep.reidx (@Rep.reidx _ q12 _ x q85 q86 q87) q94)) :); have q103 := (@Transfer.Prog.models_push q94.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, q82 (q84.run (q87.run (q94.run i)))⟩) (fun i => (q85 (q87.run
        (q94.run i))).c) q98 q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q8 _ v _ (fun i => q88 (q94.run i)) q103 (Rep.reidx q89 q94) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q104 :); have q106 := (@Transfer.Prog.fits q94.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q20 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) u) q67 (fun i => ⟨⟨⟨⟨PUnit.unit, q82 (q84.run (q87.run (q94.run i)))⟩, q88 (q94.run i)⟩, q85
        (q87.run (q94.run i))⟩, q95 i⟩) q101 q105 :); (Transfer.doneBase q94.stage _ q106 :) :); (Transfer.discharge _ _ q20 _ _ q93 q107 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q81 q4 _ z.f q82 q83 q84))) q108 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType q81 _ _ _ _
        (@Transfer.Prog.models_push q81 (PUnit.{1}) _ q4 _ z.f _ q82 (@Transfer.Prog.models_empty q81) q83)) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type 2) Frame) q112 :)
      have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q126 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Option (q2 (q5.run i)).K.V)
        (q7 : Rep q5.stage v q6) => have q124 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q9.run i))).C))) (q11 : Rep q9.stage x q10) =>
        have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) q8 _ v _ (fun i => q6 (q9.run i)) q13 (@Rep.reidx _ q8 _ v q6 q7 q9) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q15 :); have q123 := (fun (q17 : Reidx q9.stage) (q18 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q5.run (q9.run
        (q17.run i)))).K (q6 (q9.run (q17.run i)))) (q10 (q17.run i)).A) (q19 : Rep q17.stage t q18) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q17.run i))) q21 (@Rep.reidx _ q8 _ v _
        (@Rep.reidx _ q8 _ v q6 q7 q9) q17) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q10 (q17.run i)) q22 (Rep.reidx q11 q17) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q23 :); have q122 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q5.run (q9.run (q17.run
        (q25.run i))))).K (q6 (q9.run (q17.run (q25.run i))))) (q10 (q17.run (q25.run i))).A) (q27 : Rep q25.stage u q26) => have q28 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q17) q25 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q17.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Rep.reidx (@Rep.reidx _ q8 _ v _
        (@Rep.reidx _ q8 _ v q6 q7 q9) q17) q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q17.run (q25.run i)))) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Slab
        (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q10 (q17.run (q25.run i))) q31 (@Rep.reidx _ q12 _ x _ (Rep.reidx q11 q17) q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q20 _ t _ (fun i => q18 (q25.run i)) q32 (@Rep.reidx _ q20 _ t q18 q19 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Test
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q20 _ u _ q26 q33 q27 :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q34 :); have q121 := (fun (q36 : Reidx q25.stage) (q37 : ∀ (i : ShelfModel.Sample), q18
        (q25.run (q36.run i)) ≤ q26 (q36.run i)) => have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ q12 _ x _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ q28 q36)) (@Rep.reidx _ q12 _ x _ (@Rep.reidx _ q12 _ x _ (Rep.reidx q11 q17) q25) q36)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2
        (q5.run (q9.run (q17.run (q25.run (q36.run i)))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.f _ q28 q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q6 (q9.run
        (q17.run (q25.run (q36.run i))))) q39 (Rep.reidx q30 q36) :); have q41 := (@Transfer.Prog.models_push q36.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q17.run (q25.run
        (q36.run i)))))⟩, q6 (q9.run (q17.run (q25.run (q36.run i))))⟩) (fun i => (q10 (q17.run (q25.run (q36.run i)))).c) q40 q38 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _
        (fun i => q10 (q17.run (q25.run (q36.run i)))) q40 (@Rep.reidx _ q12 _ x _ (@Rep.reidx _ q12 _ x _ (Rep.reidx q11 q17) q25) q36) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q20 _ t _ (fun i => q18 (q25.run (q36.run i))) q77 (Rep.reidx (@Rep.reidx _ q20 _ t q18 q19 q25) q36) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q76) _ q78 :);
        have q80 := (@Transfer.Prog.models_push q36.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) q67 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x)) (Song.play t) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q17.run (q25.run (q36.run i)))))⟩, q6 (q9.run (q17.run (q25.run (q36.run i))))⟩, (q10 (q17.run (q25.run
        (q36.run i)))).c⟩) (fun i => Slab.play (q10 (q17.run (q25.run (q36.run i)))) (q18 (q25.run (q36.run i)))) q41 q79 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q114) _
        (@Transfer.Prog.models_push _ _ _ q20 _ u _ _ q77 (@Rep.reidx _ q20 _ u q26 q27 q36)) :); have q116 := (@Transfer.Prog.models_push q36.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) × Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) q67 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) (fun ρ => Tape ρ.2 (Clock.ports ρ.1.1.2.K ρ.1.2)) q67 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x)) (Song.play t)) (Song.play u) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
        (q5.run (q9.run (q17.run (q25.run (q36.run i)))))⟩, q6 (q9.run (q17.run (q25.run (q36.run i))))⟩, (q10 (q17.run (q25.run (q36.run i)))).c⟩, Slab.play (q10 (q17.run (q25.run (q36.run i)))) (q18 (q25.run (q36.run i)))⟩) (fun i =>
        Slab.play (q10 (q17.run (q25.run (q36.run i)))) (q26 (q36.run i))) q80 q115 :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => Tape.scene ρ.1.2 ≤ Tape.scene ρ.2) _ _ q116 :); have q119 := (fun (q118 : ShelfModel.Sample) => q0 _
        (q37 q118) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q117 q119) :) :); (Transfer.dischargeProof _ _ _ l _ q35 q121 :) :); (Transfer.discharge _ _ q20 _ _ q24 q122 :) :); (Transfer.discharge _ _ q20 _ _ q16 q123 :) :);
        (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q124 :) :);
        (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q128 :)
      exact Transfer.doneClose _ _ q130); clear x v t u mono h k l; intro capture v x t u l)
  rw [Slab.scene_play,Slab.scene_play]
  exact add_le_add le_rfl (Test.pull_mono l _)

theorem Good.nn (h : t.Good) : 0 ≤ t.price ω := by
  rw [← price_zero (x:=x) (v:=v) ω]
  exact (good_zero h.ready _).mono ω h (by (suffices q0 : ∀ (capture : Frame) {v : Option capture.K.V} {x : Slab (Catalog.Sym (Catalog.tokens capture.C))} {t : Test (Clock.ports capture.K v) x.A}, 0 ≤ t from (by
                                               set_option backward.isDefEq.respectTransparency false in
                                               have q40 := fun (q20 : ShelfModel.Stage) => have q38 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q20 z.f q21) => have q36 := (fun (q23 : Reidx q20)
                                                 (q24 : (i : ShelfModel.Sample) → Option (q21 (q23.run i)).K.V) (q25 : Rep q23.stage v q24) => have q34 := (fun (q26 : Reidx q23.stage) (q27 : (i : ShelfModel.Sample) → Slab (Catalog.Sym
                                                 (Catalog.tokens (q21 (q23.run (q26.run i))).C))) (q28 : Rep q26.stage x q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q23.run
                                                 (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q22 q23) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q24
                                                 (q26.run i)) q29 (@Rep.reidx _ _ _ v q24 q25 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q27 q30 q28 :);
                                                 have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q31 :); have q33 := (@Transfer.Prog.fits q26.stage
                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push
                                                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
                                                 (modes z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) x) (songs x v) (fun i => ⟨⟨⟨PUnit.unit, q21 (q23.run (q26.run i))⟩, q24
                                                 (q26.run i)⟩, q27 i⟩) q31 q32 :); (Transfer.doneBase q26.stage _ q33 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                 (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q20 _ _ z.f q21 q22 q23))) q34 :) :); (Transfer.discharge _ _ (modes z) _ _ (@Transfer.Prog.rep_readType q20 _ _ _ _
                                                 (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ z.f _ q21 (@Transfer.Prog.models_empty q20) q22)) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Frame) q38 :)
                                               have q56 := fun (q1 : ShelfModel.Stage) => have q54 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q52 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Option (q2
                                                 (q4.run i)).K.V) (q6 : Rep q4.stage v q5) => have q50 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q4.run (q7.run i))).C)))
                                                 (q9 : Rep q7.stage x q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                                 (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ v q5 q6 q7) :);
                                                 have q12 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (beds z) _ x _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                                                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q12 :); have q49 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q4.run (q7.run (q14.run i)))).K (q5 (q7.run
                                                 (q14.run i)))) (q8 (q14.run i)).A) (q16 : Rep q14.stage t q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run (q14.run i))))
                                                 (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) (modes z) _ v _ (fun i => q5
                                                 (q7.run (q14.run i))) q17 (@Rep.reidx _ _ _ v _ (@Rep.reidx _ _ _ v q5 q6 q7) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
                                                 (beds z) _ x _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q19 :);
                                                 have q42 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ 0 _ (fun i => 0) q19 q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Test
                                                 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ q15 q42 q16 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q47 := (fun
                                                 (q45 : ShelfModel.Sample) => @q0 (q2 (q4.run (q7.run (q14.run q45)))) (q5 (q7.run (q14.run q45))) (q8 (q14.run q45)) (q15 q45) :); (Transfer.doneBase q14.stage _
                                                 (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ (songs x v) _ _ q13 q49 :) :); (Transfer.discharge _ _ (beds z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q50 :) :); (Transfer.discharge _ _ (modes z) _ _
                                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q52 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q54 :)
                                               exact Transfer.doneClose _ _ q56); clear x v t nn h; intro capture v x t); simp)

def prod (t : Song x v) (s : Song y v) : Song (x.prod y) v :=
  t.pull (.fst x y) + s.pull (.snd x y)

theorem Good.prod (h : t.Good) {s : Song y v} (k : s.Good) : (t.prod s).Good :=
  let r := h.ready.prod k.ready
  (h.pull _ r).add (k.pull _ r)

set_option maxHeartbeats 4000000 in
theorem gross_prod (h : t.Good) {s : Song y v} (k : s.Good) :
    (t.prod s).gross ω = t.gross ω + s.gross ω := by
  refine ((h.prod k).record ω).same_read ((h.record ω).prod (k.record ω)) ?_
  (suffices q0 : ∀ (capture : Frame) {x y : Slab (W := Catalog.Slot (g := capture.g) (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C))} {v : Option capture.K.V} {t : Test (Clock.ports capture.K v) (x.A (α := Catalog.Sym
     (Catalog.tokens capture.C)))} {s : Test (Clock.ports capture.K v) (y.A (α := Catalog.Sym (Catalog.tokens capture.C)))} (w : Oracle.World), Eq (α := ℝ) ((fun (w : Oracle.World) => Db.fare (α := Catalog.Sym (Catalog.tokens capture.C))
     (capture.reader.table (E := capture.extra) (book := capture.book) w) v (Slab.play (α := Catalog.Sym (Catalog.tokens capture.C)) (Slab.prod (α := Catalog.Sym (Catalog.tokens capture.C)) x y) (HAdd.hAdd (α := Test
     (Clock.ports capture.K v) ((Slab.prod (α := Catalog.Sym (Catalog.tokens capture.C)) x y).A (α := Catalog.Sym (Catalog.tokens capture.C)))) (Test.pull t (DFunLike.coe (F := Slab.Hom (α := Catalog.Sym (Catalog.tokens capture.C))
     (Slab.prod (α := Catalog.Sym (Catalog.tokens capture.C)) x y) x) (β := fun (x_1 : (Slab.prod (α := Catalog.Sym (Catalog.tokens capture.C)) x y).A (α := Catalog.Sym (Catalog.tokens capture.C))) => x.A (α := Catalog.Sym
     (Catalog.tokens capture.C))) (AddMonoidHom.fst (x.A (α := Catalog.Sym (Catalog.tokens capture.C))) (y.A (α := Catalog.Sym (Catalog.tokens capture.C)))))) (Test.pull s (DFunLike.coe (F := Slab.Hom (α := Catalog.Sym
     (Catalog.tokens capture.C)) (Slab.prod (α := Catalog.Sym (Catalog.tokens capture.C)) x y) y) (β := fun (x : (Slab.prod (α := Catalog.Sym (Catalog.tokens capture.C)) x y).A (α := Catalog.Sym (Catalog.tokens capture.C))) => y.A
     (α := Catalog.Sym (Catalog.tokens capture.C))) (AddMonoidHom.snd (x.A (α := Catalog.Sym (Catalog.tokens capture.C))) (y.A (α := Catalog.Sym (Catalog.tokens capture.C))))))))) w) ((fun (w : Oracle.World) => Db.fare (α := Catalog.Sym
     (Catalog.tokens capture.C)) (capture.reader.table (E := capture.extra) (book := capture.book) w) v (Tape.prod (α := Catalog.Sym (Catalog.tokens capture.C)) (Slab.play (α := Catalog.Sym (Catalog.tokens capture.C)) x t) (Slab.play
     (α := Catalog.Sym (Catalog.tokens capture.C)) y s))) w) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Frame
      let q8 := beds z
      let q17 := modes z
      let q37 := Bed.prod x y
      let q38 := Bed.stage q37
      let q39 := prod t s
      let q40 := Reel.reader (play q39)
      let q48 := contexts z
      let q67 := songs q37 v
      have q86 := fun (q51 : ShelfModel.Stage) => have q84 := (fun (q52 : ShelfModel.Sample → Frame) (q53 : Rep q51 z.f q52) => have q82 := (fun (q54 : Reidx q51) (q55 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q52
        (q54.run i)).C))) (q56 : Rep q54.stage q37 q55) => have q80 := (fun (q57 : Reidx q54.stage) (q58 : (i : ShelfModel.Sample) → Option (q52 (q54.run (q57.run i))).K.V) (q59 : Rep q57.stage v q58) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q52 (q54.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q53 q54) q57) :); have q61 := (Transfer.Prog.models_push _
        (fun ρ => Option ρ.2.K.V) q17 _ v _ q58 q60 q59 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ (fun i => q55 (q57.run i)) q61 (@Rep.reidx _ q8 _ q37 q55 q56 q57) :);
        have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q62 :); have q79 := (fun (q64 : Reidx q57.stage) (q65 : (i : ShelfModel.Sample) → Test (Clock.ports (q52 (q54.run (q57.run
        (q64.run i)))).K (q58 (q64.run i))) (q55 (q57.run (q64.run i))).A) (q66 : Rep q64.stage q39 q65) => have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q53 q54) q57) q64 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q52 (q54.run (q57.run (q64.run i)))) (@Transfer.Prog.models_empty q64.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q58 (q64.run i)) q69
        (@Rep.reidx _ q17 _ v q58 q59 q64) :); have q71 := (Rep.reidx (@Rep.reidx _ q8 _ q37 q55 q56 q57) q64 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ (fun i => q55
        (q57.run (q64.run i))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67 _ q39 _ q65 q72 q66 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z q37) _
        (@Transfer.Prog.models_push _ _ _ q8 _ q37 _ _ q69 q71) :); have q75 := (@Transfer.Prog.models_push q64.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q52 (q54.run (q57.run (q64.run i)))⟩) (fun i => (q55 (q57.run (q64.run i))).c) q69 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q17 _ v _
        (fun i => q58 (q64.run i)) q75 (Rep.reidx q59 q64) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q76 :); have q78 := (@Transfer.Prog.fits q64.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ =>
        Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) v) q37) q39) (tapes q38 v) (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q54.run (q57.run (q64.run i)))⟩, q58 (q64.run i)⟩, q55 (q57.run (q64.run i))⟩, q65 i⟩) q73 q77 :);
        (Transfer.doneBase q64.stage _ q78 :) :); (Transfer.discharge _ _ q67 _ _ q63 q79 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q51 q4 _ z.f q52 q53 q54))) q80 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q51 _ _ _ _ (@Transfer.Prog.models_push q51 (PUnit.{1}) _ q4 _ z.f _ q52
        (@Transfer.Prog.models_empty q51) q53)) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Frame) q84 :)
      have q129 := fun (q89 : ShelfModel.Stage) => have q127 := (fun (q90 : ShelfModel.Sample → Frame) (q91 : Rep q89 z.f q90) => have q125 := (fun (q92 : Reidx q89) (q93 : (i : ShelfModel.Sample) → Option (q90 (q92.run i)).K.V)
        (q94 : Rep q92.stage v q93) => have q123 := (fun (q95 : Reidx q92.stage) (q96 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q90 (q92.run (q95.run i))).C))) (q97 : Rep q95.stage q37 q96) =>
        have q98 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q90 (q92.run (q95.run i))) (@Transfer.Prog.models_empty q95.stage) (Rep.reidx (Rep.reidx q91 q92) q95) :); have q99 := (Transfer.Prog.models_push _
        (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q93 (q95.run i)) q98 (@Rep.reidx _ q17 _ v q93 q94 q95) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ q96 q99 q97 :);
        have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q100 :); have q122 := (fun (q102 : Reidx q95.stage) (q103 : (i : ShelfModel.Sample) → Test (Clock.ports (q90 (q92.run (q95.run
        (q102.run i)))).K (q93 (q95.run (q102.run i)))) (q96 (q102.run i)).A) (q104 : Rep q102.stage (pull t (Link.fst x y)) q103) => have q105 := (Rep.reidx (Rep.reidx (Rep.reidx q91 q92) q95) q102 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q90 (q92.run (q95.run (q102.run i)))) (@Transfer.Prog.models_empty q102.stage) q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) q17 _ v _ (fun i => q93 (q95.run (q102.run i))) q106 (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v q93 q94 q95) q102) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ (fun i => q96 (q102.run i)) q107 (Rep.reidx q97 q102) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q108 :); have q121 := (fun
        (q110 : Reidx q102.stage) (q111 : (i : ShelfModel.Sample) → Test (Clock.ports (q90 (q92.run (q95.run (q102.run (q110.run i))))).K (q93 (q95.run (q102.run (q110.run i))))) (q96 (q102.run (q110.run i))).A) (q112 : Rep q110.stage
        (pull s (Link.snd x y)) q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q90 (q92.run (q95.run (q102.run (q110.run i))))) (@Transfer.Prog.models_empty q110.stage) (Rep.reidx q105 q110) :);
        have q114 := (Rep.reidx (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v q93 q94 q95) q102) q110 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q93 (q95.run (q102.run
        (q110.run i)))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ (fun i => q96 (q102.run (q110.run i))) q115 (@Rep.reidx _ q8 _ q37 _
        (Rep.reidx q97 q102) q110) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67 _ (pull t (Link.fst x y)) _ (fun i => q103 (q110.run i)) q116 (@Rep.reidx _ q67 _ _ q103 q104 q110) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q67 _ (pull s (Link.snd x y)) _ q111 q117 q112 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q116 :); have q120 := (@Transfer.Prog.fits q110.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q67 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) q37) (pull t
        (Link.fst x y))) (pull s (Link.snd x y))) q67 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q90 (q92.run (q95.run (q102.run (q110.run i))))⟩, q93 (q95.run (q102.run (q110.run i)))⟩, q96 (q102.run (q110.run i))⟩, q103
        (q110.run i)⟩, q111 i⟩) q118 q119 :); (Transfer.doneBase q110.stage _ q120 :) :); (Transfer.discharge _ _ q67 _ _ q109 q121 :) :); (Transfer.discharge _ _ q67 _ _ q101 q122 :) :); (Transfer.discharge _ _ q8 _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q89 q4 _ z.f q90 q91 q92))) q123 :) :); (Transfer.discharge _ _ q17 _ _
        (@Transfer.Prog.rep_readType q89 _ _ _ _ (@Transfer.Prog.models_push q89 (PUnit.{1}) _ q4 _ z.f _ q90 (@Transfer.Prog.models_empty q89) q91)) q125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 (Type 2) Frame) q127 :)
      have q178 := fun (q130 : ShelfModel.Stage) => have q176 := (fun (q131 : ShelfModel.Sample → Frame) (q132 : Rep q130 z.f q131) => have q174 := (fun (q133 : Reidx q130) (q134 : (i : ShelfModel.Sample) → Option (q131 (q133.run i)).K.V)
        (q135 : Rep q133.stage v q134) => have q172 := (fun (q136 : Reidx q133.stage) (q137 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q131 (q133.run (q136.run i))).C))) (q138 : Rep q136.stage x q137) =>
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run (q136.run i))) (@Transfer.Prog.models_empty q136.stage) (Rep.reidx (Rep.reidx q132 q133) q136) :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q134 (q136.run i)) q139 (@Rep.reidx _ q17 _ v q134 q135 q136) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q8 _ x _ q137 q140 q138 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q141 :); have q171 := (fun (q143 : Reidx q136.stage)
        (q144 : (i : ShelfModel.Sample) → Test (Clock.ports (q131 (q133.run (q136.run (q143.run i)))).K (q134 (q136.run (q143.run i)))) (q137 (q143.run i)).A) (q145 : Rep q143.stage t q144) => have q149 := (Rep.reidx (Rep.reidx
        (Rep.reidx q132 q133) q136) q143 :); have q169 := (fun (q146 : Reidx q143.stage) (q147 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q131 (q133.run (q136.run (q143.run (q146.run i))))).C)))
        (q148 : Rep q146.stage q37 q147) => have q150 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run (q136.run (q143.run (q146.run i))))) (@Transfer.Prog.models_empty q146.stage)
        (Rep.reidx q149 q146) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ q37 _ q147 q150 q148 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q8 _ x _ (fun i => q137 (q143.run (q146.run i))) q151 (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x q137 q138 q143) q146) :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Slab.Hom ρ.1.2 ρ.2) _ _ q152 :); have q167 := (fun (q154 : Reidx q146.stage) (q155 : (i : ShelfModel.Sample) → Slab.Hom (q147 (q154.run i)) (q137 (q143.run (q146.run (q154.run i))))) (q156 : Rep q154.stage (Link.fst x y) q155) =>
        have q157 := (Rep.reidx (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v q134 q135 q136) q143) q146) q154 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q131 (q133.run
        (q136.run (q143.run (q146.run (q154.run i)))))) (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q149 q146) q154) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _
        (fun i => q134 (q136.run (q143.run (q146.run (q154.run i))))) q158 q157 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ x _ (fun i => q137 (q143.run (q146.run
        (q154.run i)))) q159 (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x q137 q138 q143) q146) q154) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q8 _ q37 _
        (fun i => q147 (q154.run i)) q160 (@Rep.reidx _ q8 _ q37 q147 q148 q154) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ (fun i => q144 (q146.run
        (q154.run i))) q161 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q144 q145 q146) q154) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q37 x) _ (Link.fst x y) _ q155 q162 q156 :);
        have q164 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ (fun i => q147 (q154.run i)) q159 (@Rep.reidx _ q8 _ q37 q147 q148 q154) :); have q165 := (Transfer.Prog.rep_readType _
        (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q164 :); have q166 := (@Transfer.Prog.fits q154.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab
        (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2 (DFunLike.coe ρ.2))
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A)
        (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q37 x) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
        Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.1.2.C))) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) q37) t) (Link.fst x y)) q67 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q131 (q133.run (q136.run (q143.run (q146.run (q154.run i)))))⟩, q134
        (q136.run (q143.run (q146.run (q154.run i))))⟩, q137 (q143.run (q146.run (q154.run i)))⟩, q147 (q154.run i)⟩, q144 (q146.run (q154.run i))⟩, q155 i⟩) q163 q165 :); (Transfer.doneBase q154.stage _ q166 :) :); (Transfer.discharge _ _
        (links q37 x) _ _ q153 q167 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx
        (Rep.reidx q132 q133) q136) q143))) q169 :) :); (Transfer.discharge _ _ (songs x v) _ _ q142 q171 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q130 q4 _ z.f q131 q132 q133))) q172 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType q130 _ _ _ _ (@Transfer.Prog.models_push q130 (PUnit.{1}) _ q4 _ z.f _ q131
        (@Transfer.Prog.models_empty q130) q132)) q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q130 (Type 2) Frame) q176 :)
      have q234 := fun (q186 : ShelfModel.Stage) => have q232 := (fun (q187 : ShelfModel.Sample → Frame) (q188 : Rep q186 z.f q187) => have q230 := (fun (q189 : Reidx q186) (q190 : (i : ShelfModel.Sample) → Option (q187 (q189.run i)).K.V)
        (q191 : Rep q189.stage v q190) => have q228 := (fun (q192 : Reidx q189.stage) (q193 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q187 (q189.run (q192.run i))).C))) (q194 : Rep q192.stage y q193) =>
        have q195 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q187 (q189.run (q192.run i))) (@Transfer.Prog.models_empty q192.stage) (Rep.reidx (Rep.reidx q188 q189) q192) :);
        have q196 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q190 (q192.run i)) q195 (@Rep.reidx _ q17 _ v q190 q191 q192) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q8 _ y _ q193 q196 q194 :); have q198 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q197 :); have q227 := (fun (q199 : Reidx q192.stage)
        (q200 : (i : ShelfModel.Sample) → Test (Clock.ports (q187 (q189.run (q192.run (q199.run i)))).K (q190 (q192.run (q199.run i)))) (q193 (q199.run i)).A) (q201 : Rep q199.stage s q200) => have q205 := (Rep.reidx (Rep.reidx
        (Rep.reidx q188 q189) q192) q199 :); have q225 := (fun (q202 : Reidx q199.stage) (q203 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q187 (q189.run (q192.run (q199.run (q202.run i))))).C)))
        (q204 : Rep q202.stage q37 q203) => have q206 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q187 (q189.run (q192.run (q199.run (q202.run i))))) (@Transfer.Prog.models_empty q202.stage)
        (Rep.reidx q205 q202) :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ q37 _ q203 q206 q204 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q193 (q199.run (q202.run i))) q207 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q193 q194 q199) q202) :); have q209 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Slab.Hom ρ.1.2 ρ.2) _ _ q208 :); have q223 := (fun (q210 : Reidx q202.stage) (q211 : (i : ShelfModel.Sample) → Slab.Hom (q203 (q210.run i)) (q193 (q199.run (q202.run (q210.run i))))) (q212 : Rep q210.stage (Link.snd x y) q211) =>
        have q213 := (Rep.reidx (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v q190 q191 q192) q199) q202) q210 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q187 (q189.run
        (q192.run (q199.run (q202.run (q210.run i)))))) (@Transfer.Prog.models_empty q210.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q205 q202) q210) :); have q215 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _
        (fun i => q190 (q192.run (q199.run (q202.run (q210.run i))))) q214 q213 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q193 (q199.run (q202.run
        (q210.run i)))) q215 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y q193 q194 q199) q202) q210) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q8 _ q37 _
        (fun i => q203 (q210.run i)) q216 (@Rep.reidx _ q8 _ q37 q203 q204 q210) :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) _ s _ (fun i => q200 (q202.run
        (q210.run i))) q217 (@Rep.reidx _ _ _ s _ (@Rep.reidx _ _ _ s q200 q201 q202) q210) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q37 y) _ (Link.snd x y) _ q211 q218 q212 :);
        have q220 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ q37 _ (fun i => q203 (q210.run i)) q215 (@Rep.reidx _ q8 _ q37 q203 q204 q210) :); have q221 := (Transfer.Prog.rep_readType _
        (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q220 :); have q222 := (@Transfer.Prog.fits q210.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab
        (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2 (DFunLike.coe ρ.2))
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A)
        (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q37 y) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
        Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.1.2.C))) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) y) q37) s) (Link.snd x y)) q67 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q187 (q189.run (q192.run (q199.run (q202.run (q210.run i)))))⟩, q190
        (q192.run (q199.run (q202.run (q210.run i))))⟩, q193 (q199.run (q202.run (q210.run i)))⟩, q203 (q210.run i)⟩, q200 (q202.run (q210.run i))⟩, q211 i⟩) q219 q221 :); (Transfer.doneBase q210.stage _ q222 :) :); (Transfer.discharge _ _
        (links q37 y) _ _ q209 q223 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx
        (Rep.reidx q188 q189) q192) q199))) q225 :) :); (Transfer.discharge _ _ (songs y v) _ _ q198 q227 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q186 q4 _ z.f q187 q188 q189))) q228 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType q186 _ _ _ _ (@Transfer.Prog.models_push q186 (PUnit.{1}) _ q4 _ z.f _ q187
        (@Transfer.Prog.models_empty q186) q188)) q230 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q186 (Type 2) Frame) q232 :)
      let q252 := Stage.prod (Bed.stage x) (Bed.stage y)
      let q253 := Reel.prod (play t) (play s)
      let q254 := Reel.reader q253
      have q255 := @Stage.prod._proof_1 z (Bed.stage x) (Bed.stage y)
      have q262 := @Reel.prod._proof_1 z (Bed.stage x) (Bed.stage y) v (play t) (play s)
      have q297 := fun (q263 : ShelfModel.Stage) => have q295 := (fun (q264 : ShelfModel.Sample → Frame) (q265 : Rep q263 z.f q264) => have q293 := (fun (q266 : Reidx q263) (q267 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens
        (q264 (q266.run i)).C))) (q268 : Rep q266.stage x q267) => have q291 := (fun (q269 : Reidx q266.stage) (q270 : (i : ShelfModel.Sample) → Option (q264 (q266.run (q269.run i))).K.V) (q271 : Rep q269.stage v q270) =>
        have q272 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q264 (q266.run (q269.run i))) (@Transfer.Prog.models_empty q269.stage) (Rep.reidx (Rep.reidx q265 q266) q269) :);
        have q273 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ q270 q272 q271 :); have q274 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ x _ (fun i => q267
        (q269.run i)) q273 (@Rep.reidx _ q8 _ x q267 q268 q269) :); have q275 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q274 :); have q290 := (fun (q276 : Reidx q269.stage)
        (q277 : (i : ShelfModel.Sample) → Test (Clock.ports (q264 (q266.run (q269.run (q276.run i)))).K (q270 (q276.run i))) (q267 (q269.run (q276.run i))).A) (q278 : Rep q276.stage t q277) => have q279 := (Rep.reidx (Rep.reidx
        (Rep.reidx q265 q266) q269) q276 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q264 (q266.run (q269.run (q276.run i)))) (@Transfer.Prog.models_empty q276.stage) q279 :);
        have q281 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q270 (q276.run i)) q280 (@Rep.reidx _ q17 _ v q270 q271 q276) :); have q282 := (Rep.reidx (@Rep.reidx _ q8 _ x q267 q268 q269) q276 :);
        have q283 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ x _ (fun i => q267 (q269.run (q276.run i))) q281 q282 :); have q284 := (Transfer.Prog.models_push _ (fun ρ => Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) _ t _ q277 q283 q278 :); have q285 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z x) _ (@Transfer.Prog.models_push _ _ _ q8 _ x _ _ q280 q282) :);
        have q286 := (@Transfer.Prog.models_push q276.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x) (fun i =>
        ⟨PUnit.unit, q264 (q266.run (q269.run (q276.run i)))⟩) (fun i => (q267 (q269.run (q276.run i))).c) q280 q285 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q17 _ v _ (fun i => q270 (q276.run i)) q286
        (Rep.reidx q271 q276) :); have q288 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q287 :); have q289 := (@Transfer.Prog.fits q276.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ =>
        Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs x v) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) v) x) t) (tapes (Bed.stage x) v) (fun i => ⟨⟨⟨⟨PUnit.unit, q264 (q266.run (q269.run (q276.run i)))⟩, q270 (q276.run i)⟩, q267 (q269.run (q276.run i))⟩, q277 i⟩) q284 q288 :);
        (Transfer.doneBase q276.stage _ q289 :) :); (Transfer.discharge _ _ (songs x v) _ _ q275 q290 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q263 q4 _ z.f q264 q265 q266))) q291 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q263 _ _ _ _ (@Transfer.Prog.models_push q263 (PUnit.{1}) _ q4 _ z.f _ q264
        (@Transfer.Prog.models_empty q263) q265)) q293 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q263 (Type 2) Frame) q295 :)
      have q336 := fun (q302 : ShelfModel.Stage) => have q334 := (fun (q303 : ShelfModel.Sample → Frame) (q304 : Rep q302 z.f q303) => have q332 := (fun (q305 : Reidx q302) (q306 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens
        (q303 (q305.run i)).C))) (q307 : Rep q305.stage y q306) => have q330 := (fun (q308 : Reidx q305.stage) (q309 : (i : ShelfModel.Sample) → Option (q303 (q305.run (q308.run i))).K.V) (q310 : Rep q308.stage v q309) =>
        have q311 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q303 (q305.run (q308.run i))) (@Transfer.Prog.models_empty q308.stage) (Rep.reidx (Rep.reidx q304 q305) q308) :);
        have q312 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ q309 q311 q310 :); have q313 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q306
        (q308.run i)) q312 (@Rep.reidx _ q8 _ y q306 q307 q308) :); have q314 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q313 :); have q329 := (fun (q315 : Reidx q308.stage)
        (q316 : (i : ShelfModel.Sample) → Test (Clock.ports (q303 (q305.run (q308.run (q315.run i)))).K (q309 (q315.run i))) (q306 (q308.run (q315.run i))).A) (q317 : Rep q315.stage s q316) => have q318 := (Rep.reidx (Rep.reidx
        (Rep.reidx q304 q305) q308) q315 :); have q319 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q303 (q305.run (q308.run (q315.run i)))) (@Transfer.Prog.models_empty q315.stage) q318 :);
        have q320 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q309 (q315.run i)) q319 (@Rep.reidx _ q17 _ v q309 q310 q315) :); have q321 := (Rep.reidx (@Rep.reidx _ q8 _ y q306 q307 q308) q315 :);
        have q322 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q306 (q308.run (q315.run i))) q320 q321 :); have q323 := (Transfer.Prog.models_push _ (fun ρ => Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs y v) _ s _ q316 q322 q317 :); have q324 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z y) _ (@Transfer.Prog.models_push _ _ _ q8 _ y _ _ q319 q321) :);
        have q325 := (@Transfer.Prog.models_push q315.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Bed.stage y) (fun i =>
        ⟨PUnit.unit, q303 (q305.run (q308.run (q315.run i)))⟩) (fun i => (q306 (q308.run (q315.run i))).c) q319 q324 :); have q326 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q17 _ v _ (fun i => q309 (q315.run i)) q325
        (Rep.reidx q310 q315) :); have q327 := (Transfer.Prog.rep_readType _ (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2)) _ _ q326 :); have q328 := (@Transfer.Prog.fits q315.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Tape ρ.1.2.c (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ =>
        Slab.play ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (songs y v) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) v) y) s) (tapes (Bed.stage y) v) (fun i => ⟨⟨⟨⟨PUnit.unit, q303 (q305.run (q308.run (q315.run i)))⟩, q309 (q315.run i)⟩, q306 (q308.run (q315.run i))⟩, q316 i⟩) q323 q327 :);
        (Transfer.doneBase q315.stage _ q328 :) :); (Transfer.discharge _ _ (songs y v) _ _ q314 q329 :) :); (Transfer.discharge _ _ q17 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q302 q4 _ z.f q303 q304 q305))) q330 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q302 _ _ _ _ (@Transfer.Prog.models_push q302 (PUnit.{1}) _ q4 _ z.f _ q303
        (@Transfer.Prog.models_empty q302) q304)) q332 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q302 (Type 2) Frame) q334 :)
      have q361 := fun (q1 : ShelfModel.Stage) => have q359 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q357 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2
        (q5.run i)).C))) (q7 : Rep q5.stage x q6) => have q355 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q9.run i))).C))) (q11 : Rep q9.stage y q10) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Option ρ.2.K.V) _ _ q12 :); have q354 := (fun (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → Option (q2 (q5.run (q9.run (q14.run i)))).K.V) (q16 : Rep q14.stage v q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) q17 _ v _ q15 q18 q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ x _ (fun i => q6 (q9.run (q14.run i))) q19 (Rep.reidx
        (@Rep.reidx _ q8 _ x q6 q7 q9) q14) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q20 :); have q353 := (fun (q22 : Reidx q14.stage) (q23 : (i : ShelfModel.Sample) → Test
        (Clock.ports (q2 (q5.run (q9.run (q14.run (q22.run i))))).K (q15 (q22.run i))) (q6 (q9.run (q14.run (q22.run i)))).A) (q24 : Rep q22.stage t q23) => have q25 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q9) q14) q22 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q14.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        Option ρ.2.K.V) q17 _ v _ (fun i => q15 (q22.run i)) q26 (Rep.reidx q16 q22) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q10 (q14.run (q22.run i))) q27
        (Rep.reidx (@Rep.reidx _ q8 _ y q10 q11 q14) q22) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q28 :); have q352 := (fun (q30 : Reidx q22.stage)
        (q31 : (i : ShelfModel.Sample) → Test (Clock.ports (q2 (q5.run (q9.run (q14.run (q22.run (q30.run i)))))).K (q15 (q22.run (q30.run i)))) (q10 (q14.run (q22.run (q30.run i)))).A) (q32 : Rep q30.stage s q31) => have q345 := (fun
        (q33 : Obj.El Oracle.Worlds) (q34 : Reidx q30.stage) (q35 : ShelfModel.Sample → Oracle.World) (q36 : Rep q34.stage q33 q35) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run
        (q14.run (q22.run (q30.run (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ q4 _ z.f _ (@Rep.reidx _ q4 _ z.f _ q25 q30) q34) :); have q42 := (Rep.reidx (@Rep.reidx _ q8 _ x _ (@Rep.reidx _ q8 _ x _ (Rep.reidx
        (@Rep.reidx _ q8 _ x q6 q7 q9) q14) q22) q30) q34 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 _ x _ (fun i => q6 (q9.run (q14.run (q22.run (q30.run
        (q34.run i)))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q10 (q14.run (q22.run (q30.run (q34.run i))))) q43 (@Rep.reidx _ q8 _ y _
        (@Rep.reidx _ q8 _ y _ (Rep.reidx (@Rep.reidx _ q8 _ y q10 q11 q14) q22) q30) q34) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.prod._proof_1 z x y) _ q44 :); have q46 := (@Transfer.Prog.models_push q34.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q37 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run
        (q34.run i))))))⟩) (fun i => Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))) q41 q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Bed.stage._proof_1 z q37) _ q46 :); have q49 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q38 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩) (fun i => (Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run
        (q30.run (q34.run i)))))).c) q41 q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q17 _ v _ (fun i => q15 (q22.run (q30.run (q34.run i)))) q49 (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v _
        (Rep.reidx q16 q22) q30) q34) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q17 _ v _ (fun i => q15 (q22.run (q30.run (q34.run i)))) q41 (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v _
        (Rep.reidx q16 q22) q30) q34) :); have q88 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) q37 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15
        (q22.run (q30.run (q34.run i)))⟩) (fun i => Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))) q87 q45 :); have q179 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Link.fst._proof_1 z x y) _ q44 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ x _ (fun i => q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) q87 q42 :);
        have q181 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q8 (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) v) x) q37 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩, q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))⟩)
        (fun i => Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))) q180 q45 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Test
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ t _ (fun i => q23 (q30.run (q34.run i))) q181 (Rep.reidx (@Rep.reidx _ _ _ t q23 q24 q30) q34) :); have q183 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ =>
        Slab.Hom ρ.1.2 ρ.1.1.2) (links q37 x) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.1.2.C))) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) q37) t) (Link.fst x y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run
        (q30.run (q34.run i)))⟩, q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))⟩, Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))⟩, q23 (q30.run (q34.run i))⟩)
        (fun i => AddMonoidHom.fst (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A) q182 q179 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q178) _ q183 :); have q185 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
        (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) q37) (pull t (Link.fst x y)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run
        (q30.run (q34.run i)))⟩, Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))⟩) (fun i => Test.pull (q23 (q30.run (q34.run i))) (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run
        (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A))) q88 q184 :); have q235 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 _ y _ (fun i => q10
        (q14.run (q22.run (q30.run (q34.run i))))) q87 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y _ (Rep.reidx (@Rep.reidx _ q8 _ y q10 q11 q14) q22) q30) q34) :); have q236 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) y) q37 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩, q10 (q14.run (q22.run (q30.run (q34.run i))))⟩) (fun i => Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run
        (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))) q235 q45 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) _ s _ (fun i => q31 (q34.run i)) q236
        (@Rep.reidx _ _ _ s q31 q32 q34) :); have q238 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.snd._proof_1 z x y) _ q44 :); have q239 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ =>
        Slab.Hom ρ.1.2 ρ.1.1.2) (links q37 y) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
        (Catalog.tokens ρ.1.1.2.C))) q8 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) y) q37) s) (Link.snd x y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run
        (q30.run (q34.run i)))⟩, q10 (q14.run (q22.run (q30.run (q34.run i))))⟩, Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))⟩, q31 (q34.run i)⟩) (fun i =>
        AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A) q237 q238 :); have q240 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q234) _ q239 :);
        have q241 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q67 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) q37) (pull t (Link.fst x y))) (pull s (Link.snd x y)) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15
        (q22.run (q30.run (q34.run i)))⟩, Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))⟩, Test.pull (q23 (q30.run (q34.run i))) (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run
        (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A))⟩) (fun i => Test.pull (q31 (q34.run i)) (DFunLike.coe (AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10
        (q14.run (q22.run (q30.run (q34.run i))))).A))) q185 q240 :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q129) _ q241 :); have q243 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q67 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q8 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) q37) q39 (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩, Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run
        (q34.run i)))))⟩) (fun i => Test.pull (q23 (q30.run (q34.run i))) (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A)) + Test.pull (q31
        (q34.run i)) (DFunLike.coe (AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A))) q88 q242 :); have q244 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q86) _ q243 :); have q245 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2
        (Clock.ports ρ.1.1.2.K ρ.2)) (tapes q38 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
        (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q38) v) (play q39) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run
        (q34.run i))))))⟩, (Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))).c⟩, q15 (q22.run (q30.run (q34.run i)))⟩) (fun i => Slab.play (Slab.prod (q6 (q9.run (q14.run
        (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run (q34.run i)))))) (Test.pull (q23 (q30.run (q34.run i))) (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run
        (q22.run (q30.run (q34.run i))))).A)) + Test.pull (q31 (q34.run i)) (DFunLike.coe (AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A)))) q50 q244 :);
        have q246 := (Transfer.Prog.rep_read _ _ _ _ _ (@Reel.reader._proof_1 z q38 v (play q39)) _ q245 :); have q247 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Oracle.Worlds _ (fun i => Oracle.World)
        (@Transfer.Prog.models_empty q34.stage) (@Transfer.tr_std q34.stage Type Oracle.World) :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q247
        (@Transfer.tr_std q34.stage Type ℝ) :); have q249 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q40 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩) (fun i w => Db.fare ((q2
        (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))).reader.table w) (q15 (q22.run (q30.run (q34.run i)))) (Slab.play (Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q10 (q14.run (q22.run (q30.run
        (q34.run i)))))) (Test.pull (q23 (q30.run (q34.run i))) (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A)) + Test.pull (q31 (q34.run i))
        (DFunLike.coe (AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).A (q10 (q14.run (q22.run (q30.run (q34.run i))))).A))))) q248 q246 :); have q250 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) Oracle.Worlds _ q33 _ q35 q249 q36 :); have q251 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q40 q33) _ q250 :); have q256 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Bed.stage._proof_1 z x) _ q43 :); have q257 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x) (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩) (fun i => (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c) q41 q256 :);
        have q258 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.stage._proof_1 z y) _ (@Transfer.Prog.models_push _ _ _ q8 _ y _ _ q41 (@Rep.reidx _ q8 _ y _ (@Rep.reidx _ q8 _ y _ (Rep.reidx
        (@Rep.reidx _ q8 _ y q10 q11 q14) q22) q30) q34)) :); have q259 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) (Bed.stage x))
        (Bed.stage y) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c⟩) (fun i => (q10 (q14.run (q22.run (q30.run
        (q34.run i))))).c) q257 q258 :); have q260 := (@Transfer.Prog.models_push q34.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) q4 Transfer.Prog.empty z.f) q252 (fun i => ⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩) (fun i => Ctx.prod (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c (q10 (q14.run (q22.run
        (q30.run (q34.run i))))).c) q41 (Transfer.Prog.rep_read _ _ _ _ _ q255 _ q259) :); have q261 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.1.2.K.V) q17 _ v _ (fun i => q15 (q22.run (q30.run (q34.run i)))) q260
        (@Rep.reidx _ q17 _ v _ (@Rep.reidx _ q17 _ v _ (Rep.reidx q16 q22) q30) q34) :); have q298 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q297) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _ q180 (Rep.reidx
        (@Rep.reidx _ _ _ t q23 q24 q30) q34)) :); have q299 := (@Transfer.Prog.models_push q34.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q48 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run
        (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩) (fun i => (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c) q87 q256 :); have q300 := (@Transfer.Prog.models_push q34.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q48 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x))
        (Bed.stage y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩, (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c⟩) (fun i => (q10 (q14.run
        (q22.run (q30.run (q34.run i))))).c) q299 q258 :); have q301 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes (Bed.stage x) v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C)))
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q48 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
        (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x)) (Bed.stage y)) (play t) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run
        (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩, (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c⟩, (q10 (q14.run (q22.run (q30.run (q34.run i))))).c⟩) (fun i => Slab.play (q6 (q9.run (q14.run (q22.run (q30.run
        (q34.run i)))))) (q23 (q30.run (q34.run i)))) q300 q298 :); have q337 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q336) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q235 (@Rep.reidx _ _ _ s q31 q32 q34)) :);
        have q338 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Tape ρ.1.2
        (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2)) (tapes (Bed.stage y) v) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym
        (Catalog.tokens ρ.1.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2)) (tapes (Bed.stage x) v) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q48 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V)
        (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q48 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) (Bed.stage x))
        (Bed.stage y)) (play t)) (play s) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, q15 (q22.run (q30.run (q34.run i)))⟩, (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))).c⟩, (q10
        (q14.run (q22.run (q30.run (q34.run i))))).c⟩, Slab.play (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q23 (q30.run (q34.run i)))⟩) (fun i => Slab.play (q10 (q14.run (q22.run (q30.run (q34.run i))))) (q31
        (q34.run i))) q301 q337 :); have q339 := (@Transfer.Prog.models_push q34.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Option ρ.1.2.K.V) (fun ρ => Tape ρ.1.2 (Clock.ports ρ.1.1.2.K ρ.2))
        (tapes q252 v) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Option ρ.1.2.K.V) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
        (Catalog.tokens ρ.2.C))) q48 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) q252) v) q253 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))⟩, Ctx.prod (q6 (q9.run
        (q14.run (q22.run (q30.run (q34.run i)))))).c (q10 (q14.run (q22.run (q30.run (q34.run i))))).c⟩, q15 (q22.run (q30.run (q34.run i)))⟩) (fun i => Tape.prod (Slab.play (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q23
        (q30.run (q34.run i)))) (Slab.play (q10 (q14.run (q22.run (q30.run (q34.run i))))) (q31 (q34.run i)))) q261 (Transfer.Prog.rep_read _ _ _ _ _ q262 _ q338) :); have q340 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Reel.reader._proof_1 z q252 v q253) _ q339 :); have q341 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Oracle.Worlds (fixed ℝ)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Oracle.Worlds) (fixed ℝ)) q254 (fun i => ⟨⟨PUnit.unit, Oracle.World⟩, ℝ⟩)
        (fun i w => Db.fare ((q2 (q5.run (q9.run (q14.run (q22.run (q30.run (q34.run i))))))).reader.table w) (q15 (q22.run (q30.run (q34.run i)))) (Tape.prod (Slab.play (q6 (q9.run (q14.run (q22.run (q30.run (q34.run i)))))) (q23 (q30.run
        (q34.run i)))) (Slab.play (q10 (q14.run (q22.run (q30.run (q34.run i))))) (q31 (q34.run i))))) q248 q340 :); have q342 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Oracle.Worlds _ q33 _ q35 q341 q36 :);
        have q343 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Oracle.Worlds (fixed ℝ) q254 q33) _ q342 :); (Transfer.tr_eq _ _ (ieval q40 q33) (ieval q254 q33) _ _ q251 q343 :) :);
        have q346 := (@Transfer.tr_all q30.stage Oracle.Worlds (fun i => Oracle.World) (fun w => ieval q40 w = ieval q254 w) (fun i w => Db.fare ((q2 (q5.run (q9.run (q14.run (q22.run (q30.run i)))))).reader.table w) (q15 (q22.run
        (q30.run i))) (Slab.play (Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run i))))) (q10 (q14.run (q22.run (q30.run i))))) (Test.pull (q23 (q30.run i)) (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run (q14.run (q22.run (q30.run i))))).A
        (q10 (q14.run (q22.run (q30.run i)))).A)) + Test.pull (q31 i) (DFunLike.coe (AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run i))))).A (q10 (q14.run (q22.run (q30.run i)))).A)))) = Db.fare ((q2 (q5.run (q9.run (q14.run
        (q22.run (q30.run i)))))).reader.table w) (q15 (q22.run (q30.run i))) (Tape.prod (Slab.play (q6 (q9.run (q14.run (q22.run (q30.run i))))) (q23 (q30.run i))) (Slab.play (q10 (q14.run (q22.run (q30.run i)))) (q31 i))))
        (@Transfer.tr_std q30.stage Type Oracle.World) q345 :); have q350 : (∀ (q347 : ShelfModel.Sample) (w : Oracle.World), (fun w => Db.fare ((q2 (q5.run (q9.run (q14.run (q22.run (q30.run q347)))))).reader.table w) (q15 (q22.run
                                                                  (q30.run q347))) (Slab.play (Slab.prod (q6 (q9.run (q14.run (q22.run (q30.run q347))))) (q10 (q14.run (q22.run (q30.run q347))))) (Test.pull (q23 (q30.run q347))
                                                                  (DFunLike.coe (AddMonoidHom.fst (q6 (q9.run (q14.run (q22.run (q30.run q347))))).A (q10 (q14.run (q22.run (q30.run q347)))).A)) + Test.pull (q31 q347) (DFunLike.coe
                                                                  (AddMonoidHom.snd (q6 (q9.run (q14.run (q22.run (q30.run q347))))).A (q10 (q14.run (q22.run (q30.run q347)))).A))))) w = (fun w => Db.fare ((q2 (q5.run (q9.run (q14.run
                                                                  (q22.run (q30.run q347)))))).reader.table w) (q15 (q22.run (q30.run q347))) (Tape.prod (Slab.play (q6 (q9.run (q14.run (q22.run (q30.run q347))))) (q23 (q30.run q347)))
                                                                  (Slab.play (q10 (q14.run (q22.run (q30.run q347)))) (q31 q347)))) w) := (fun (q347 : ShelfModel.Sample) => let q348 := (q14.run (q22.run (q30.run q347)) :); (@q0 (q2 (q5.run
        (q9.run q348))) (q6 (q9.run q348)) (q10 q348) (q15 (q22.run (q30.run q347))) (q23 (q30.run q347)) (q31 q347) :) :); (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q346 q350) :) :); (Transfer.discharge _ _
        (songs y v) _ _ q29 q352 :) :); (Transfer.discharge _ _ (songs x v) _ _ q21 q353 :) :); (Transfer.discharge _ _ q17 _ _ q13 q354 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q355 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q357 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q359 :)
      exact Transfer.doneClose _ _ q361); clear x y v t gross_prod h s k; intro capture x y v t s)
  intro; dsimp only; erw [Slab.play_prod x y t s]

theorem gross_zero_prod (hx : x.Ready) (hy : y.Ready) (v) :
    (0 : Song (x.prod y) v).gross ω = (0 : Song x v).gross ω + (0 : Song y v).gross ω := by
  rw [← gross_prod ω (good_zero hx v) (good_zero hy v)]
  congr 1; (suffices q0 : ∀ (capture : Frame), ∀ (x9 : Option capture.K.V), ∀ {x10 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, ∀ {x11 : Slab (Catalog.Sym (Catalog.tokens capture.C))}, @Eq (Test (Clock.ports capture.K x9)
              (Slab.prod x10 x11).A) 0 (@HAdd.hAdd (Test (Clock.ports capture.K x9) (Slab.prod x10 x11).A) (Test (Clock.ports capture.K x9) (Slab.prod x10 x11).A) (Test (Clock.ports capture.K x9) (Slab.prod x10 x11).A) _ (@Test.pull
              (Clock.ports capture.K x9) x10.A ((Slab.prod x10 x11).A) 0 (@DFunLike.coe (Slab.Hom (Slab.prod x10 x11) x10) ((Slab.prod x10 x11).A) (fun x => x10.A) _ (AddMonoidHom.fst x10.A x11.A))) (@Test.pull
              (Clock.ports capture.K x9) x11.A ((Slab.prod x10 x11).A) 0 (@DFunLike.coe (Slab.Hom (Slab.prod x10 x11) x11) ((Slab.prod x10 x11).A) (fun x => x11.A) _ (AddMonoidHom.snd x10.A x11.A)))) from (by
               set_option backward.isDefEq.respectTransparency false in
               let q4 := fixed Frame
               let q8 := modes z
               let q12 := beds z
               let q27 := Bed.prod x y
               let q31 := songs q27 v
               have q40 := fun (q18 : ShelfModel.Stage) => have q38 := (fun (q19 : ShelfModel.Sample → Frame) (q20 : Rep q18 z.f q19) => have q36 := (fun (q21 : Reidx q18) (q22 : (i : ShelfModel.Sample) → Option (q19 (q21.run i)).K.V)
                 (q23 : Rep q21.stage v q22) => have q34 := (fun (q24 : Reidx q21.stage) (q25 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q19 (q21.run (q24.run i))).C))) (q26 : Rep q24.stage q27 q25) =>
                 have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q19 (q21.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q20 q21) q24) :);
                 have q29 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q22 (q24.run i)) q28 (@Rep.reidx _ q8 _ v q22 q23 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.2.C))) q12 _ q27 _ q25 q29 q26 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q30 :); have q33 := (@Transfer.Prog.fits q24.stage
                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) q27) q31 (fun i => ⟨⟨⟨PUnit.unit, q19 (q21.run (q24.run i))⟩, q22 (q24.run i)⟩, q25 i⟩) q30 q32 :); (Transfer.doneBase q24.stage _ q33 :) :); (Transfer.discharge _ _ q12 _ _
                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q18 q4 _ z.f q19 q20 q21))) q34 :) :); (Transfer.discharge _ _ q8 _ _
                 (@Transfer.Prog.rep_readType q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ q4 _ z.f _ q19 (@Transfer.Prog.models_empty q18) q20)) q36 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 2) Frame) q38 :)
               let q64 : (Song q27 v) := pull 0 (Link.fst x y)
               let q73 : (Song q27 v) := pull 0 (Link.snd x y)
               have q90 := fun (q48 : ShelfModel.Stage) => have q88 := (fun (q49 : ShelfModel.Sample → Frame) (q50 : Rep q48 z.f q49) => have q86 := (fun (q51 : Reidx q48) (q52 : (i : ShelfModel.Sample) → Option (q49 (q51.run i)).K.V)
                 (q53 : Rep q51.stage v q52) => have q84 := (fun (q54 : Reidx q51.stage) (q55 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q49 (q51.run (q54.run i))).C))) (q56 : Rep q54.stage q27 q55) =>
                 have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q49 (q51.run (q54.run i))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx (Rep.reidx q50 q51) q54) :);
                 have q58 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q52 (q54.run i)) q57 (@Rep.reidx _ q8 _ v q52 q53 q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.2.C))) q12 _ q27 _ q55 q58 q56 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q59 :); have q83 := (fun (q61 : Reidx q54.stage)
                 (q62 : (i : ShelfModel.Sample) → Test (Clock.ports (q49 (q51.run (q54.run (q61.run i)))).K (q52 (q54.run (q61.run i)))) (q55 (q61.run i)).A) (q63 : Rep q61.stage q64 q62) => have q65 := (Rep.reidx (Rep.reidx
                 (Rep.reidx q50 q51) q54) q61 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q49 (q51.run (q54.run (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q65 :);
                 have q67 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q52 (q54.run (q61.run i))) q66 (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v q52 q53 q54) q61) :); have q68 := (Transfer.Prog.models_push _
                 (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ q27 _ (fun i => q55 (q61.run i)) q67 (Rep.reidx q56 q61) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q68 :); have q82 := (fun (q70 : Reidx q61.stage) (q71 : (i : ShelfModel.Sample) → Test (Clock.ports (q49 (q51.run (q54.run (q61.run (q70.run i))))).K (q52 (q54.run (q61.run
                 (q70.run i))))) (q55 (q61.run (q70.run i))).A) (q72 : Rep q70.stage q73 q71) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q49 (q51.run (q54.run (q61.run (q70.run i)))))
                 (@Transfer.Prog.models_empty q70.stage) (Rep.reidx q65 q70) :); have q75 := (Rep.reidx (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v q52 q53 q54) q61) q70 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                 Option ρ.2.K.V) q8 _ v _ (fun i => q52 (q54.run (q61.run (q70.run i)))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ q27 _ (fun i => q55 (q61.run
                 (q70.run i))) q76 (@Rep.reidx _ q12 _ q27 _ (Rep.reidx q56 q61) q70) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q31 _ q64 _ (fun i => q62 (q70.run i)) q77
                 (@Rep.reidx _ q31 _ q64 q62 q63 q70) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q31 _ q73 _ q71 q78 q72 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q77 :); have q81 := (@Transfer.Prog.fits q70.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.1.2.K ρ.1.1.1.2) ρ.1.1.2.A) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q31
                 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q31 (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) q27) q64) q73) q31 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q49 (q51.run (q54.run (q61.run (q70.run i))))⟩, q52 (q54.run (q61.run (q70.run i)))⟩, q55 (q61.run (q70.run i))⟩, q62
                 (q70.run i)⟩, q71 i⟩) q79 q80 :); (Transfer.doneBase q70.stage _ q81 :) :); (Transfer.discharge _ _ q31 _ _ q69 q82 :) :); (Transfer.discharge _ _ q31 _ _ q60 q83 :) :); (Transfer.discharge _ _ q12 _ _
                 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q48 q4 _ z.f q49 q50 q51))) q84 :) :); (Transfer.discharge _ _ q8 _ _
                 (@Transfer.Prog.rep_readType q48 _ _ _ _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ q4 _ z.f _ q49 (@Transfer.Prog.models_empty q48) q50)) q86 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 2) Frame) q88 :)
               have q139 := fun (q91 : ShelfModel.Stage) => have q137 := (fun (q92 : ShelfModel.Sample → Frame) (q93 : Rep q91 z.f q92) => have q135 := (fun (q94 : Reidx q91) (q95 : (i : ShelfModel.Sample) → Option (q92 (q94.run i)).K.V)
                 (q96 : Rep q94.stage v q95) => have q133 := (fun (q97 : Reidx q94.stage) (q98 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q92 (q94.run (q97.run i))).C))) (q99 : Rep q97.stage x q98) =>
                 have q100 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q92 (q94.run (q97.run i))) (@Transfer.Prog.models_empty q97.stage) (Rep.reidx (Rep.reidx q93 q94) q97) :);
                 have q101 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q95 (q97.run i)) q100 (@Rep.reidx _ q8 _ v q95 q96 q97) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.2.C))) q12 _ x _ q98 q101 q99 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q102 :); have q132 := (fun (q104 : Reidx q97.stage)
                 (q105 : (i : ShelfModel.Sample) → Test (Clock.ports (q92 (q94.run (q97.run (q104.run i)))).K (q95 (q97.run (q104.run i)))) (q98 (q104.run i)).A) (q106 : @Rep q104.stage (songs x v) (fun i => Test (Clock.ports (q92 (q94.run
                 (q97.run (q104.run i)))).K (q95 (q97.run (q104.run i)))) (q98 (q104.run i)).A) 0 q105) => have q110 := (Rep.reidx (Rep.reidx (Rep.reidx q93 q94) q97) q104 :); have q130 := (fun (q107 : Reidx q104.stage)
                 (q108 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q92 (q94.run (q97.run (q104.run (q107.run i))))).C))) (q109 : Rep q107.stage q27 q108) => have q111 := (Transfer.Prog.models_push _ (fun ρ =>
                 Frame) q4 _ z.f _ (fun i => q92 (q94.run (q97.run (q104.run (q107.run i))))) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx q110 q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.2.C))) q12 _ q27 _ q108 q111 q109 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q98 (q104.run (q107.run i))) q112
                 (@Rep.reidx _ q12 _ x _ (@Rep.reidx _ q12 _ x q98 q99 q104) q107) :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => Slab.Hom ρ.1.2 ρ.2) _ _ q113 :); have q128 := (fun (q115 : Reidx q107.stage)
                 (q116 : (i : ShelfModel.Sample) → Slab.Hom (q108 (q115.run i)) (q98 (q104.run (q107.run (q115.run i))))) (q117 : Rep q115.stage (Link.fst x y) q116) => have q118 := (Rep.reidx (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v _
                 (@Rep.reidx _ q8 _ v q95 q96 q97) q104) q107) q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q92 (q94.run (q97.run (q104.run (q107.run (q115.run i))))))
                 (@Transfer.Prog.models_empty q115.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q110 q107) q115) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q95 (q97.run (q104.run (q107.run
                 (q115.run i))))) q119 q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q98 (q104.run (q107.run (q115.run i)))) q120 (@Rep.reidx _ q12 _ x _
                 (@Rep.reidx _ q12 _ x _ (@Rep.reidx _ q12 _ x q98 q99 q104) q107) q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 _ q27 _ (fun i => q108 (q115.run i)) q121
                 (@Rep.reidx _ q12 _ q27 q108 q109 q115) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ 0 _ (fun i => q105 (q107.run (q115.run i))) q122
                 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q105 q106 q107) q115) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q27 x) _ (Link.fst x y) _ q116 q123 q117 :);
                 have q125 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ q27 _ (fun i => q108 (q115.run i)) q120 (@Rep.reidx _ q12 _ q27 q108 q109 q115) :);
                 have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q125 :); have q127 := (@Transfer.Prog.fits q115.stage
                 ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test
                 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2 (DFunLike.coe ρ.2)) (Transfer.Prog.push
                 ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ =>
                 Slab.Hom ρ.1.2 ρ.1.1.2) (links q27 x) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
                 Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                 Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) q27) 0) (Link.fst x y)) q31 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q92 (q94.run (q97.run (q104.run (q107.run (q115.run i)))))⟩, q95
                 (q97.run (q104.run (q107.run (q115.run i))))⟩, q98 (q104.run (q107.run (q115.run i)))⟩, q108 (q115.run i)⟩, q105 (q107.run (q115.run i))⟩, q116 i⟩) q124 q126 :); (Transfer.doneBase q115.stage _ q127 :) :);
                 (Transfer.discharge _ _ (links q27 x) _ _ q114 q128 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                 (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q93 q94) q97) q104))) q130 :) :); (Transfer.discharge _ _ (songs x v) _ _ q103 q132 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q91 q4 _ z.f q92 q93 q94))) q133 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q91 _ _ _ _
                 (@Transfer.Prog.models_push q91 (PUnit.{1}) _ q4 _ z.f _ q92 (@Transfer.Prog.models_empty q91) q93)) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91 (Type 2) Frame) q137 :)
               have q160 := fun (q140 : ShelfModel.Stage) => have q158 := (fun (q141 : ShelfModel.Sample → Frame) (q142 : Rep q140 z.f q141) => have q156 := (fun (q143 : Reidx q140) (q144 : (i : ShelfModel.Sample) → Option (q141
                 (q143.run i)).K.V) (q145 : Rep q143.stage v q144) => have q154 := (fun (q146 : Reidx q143.stage) (q147 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q141 (q143.run (q146.run i))).C)))
                 (q148 : Rep q146.stage x q147) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q141 (q143.run (q146.run i))) (@Transfer.Prog.models_empty q146.stage) (Rep.reidx
                 (Rep.reidx q142 q143) q146) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q144 (q146.run i)) q149 (@Rep.reidx _ q8 _ v q144 q145 q146) :);
                 have q151 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ q147 q150 q148 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q151 :); have q153 := (@Transfer.Prog.fits q146.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                 (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) (songs x v) (fun i => ⟨⟨⟨PUnit.unit, q141 (q143.run (q146.run i))⟩, q144 (q146.run i)⟩, q147 i⟩) q151 q152 :);
                 (Transfer.doneBase q146.stage _ q153 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                 (@Rep.reidx q140 q4 _ z.f q141 q142 q143))) q154 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q140 _ _ _ _ (@Transfer.Prog.models_push q140 (PUnit.{1}) _ q4 _ z.f _ q141
                 (@Transfer.Prog.models_empty q140) q142)) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 (Type 2) Frame) q158 :)
               have q217 := fun (q169 : ShelfModel.Stage) => have q215 := (fun (q170 : ShelfModel.Sample → Frame) (q171 : Rep q169 z.f q170) => have q213 := (fun (q172 : Reidx q169) (q173 : (i : ShelfModel.Sample) → Option (q170
                 (q172.run i)).K.V) (q174 : Rep q172.stage v q173) => have q211 := (fun (q175 : Reidx q172.stage) (q176 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q170 (q172.run (q175.run i))).C)))
                 (q177 : Rep q175.stage y q176) => have q178 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q170 (q172.run (q175.run i))) (@Transfer.Prog.models_empty q175.stage) (Rep.reidx
                 (Rep.reidx q171 q172) q175) :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q173 (q175.run i)) q178 (@Rep.reidx _ q8 _ v q173 q174 q175) :);
                 have q180 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ q176 q179 q177 :); have q181 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q180 :); have q210 := (fun (q182 : Reidx q175.stage) (q183 : (i : ShelfModel.Sample) → Test (Clock.ports (q170 (q172.run (q175.run (q182.run i)))).K (q173 (q175.run (q182.run i))))
                 (q176 (q182.run i)).A) (q184 : @Rep q182.stage (songs y v) (fun i => Test (Clock.ports (q170 (q172.run (q175.run (q182.run i)))).K (q173 (q175.run (q182.run i)))) (q176 (q182.run i)).A) 0 q183) => have q188 := (Rep.reidx
                 (Rep.reidx (Rep.reidx q171 q172) q175) q182 :); have q208 := (fun (q185 : Reidx q182.stage) (q186 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q170 (q172.run (q175.run (q182.run (q185.run i))))).C)))
                 (q187 : Rep q185.stage q27 q186) => have q189 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q170 (q172.run (q175.run (q182.run (q185.run i))))) (@Transfer.Prog.models_empty q185.stage)
                 (Rep.reidx q188 q185) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ q27 _ q186 q189 q187 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.2.C))) q12 _ y _ (fun i => q176 (q182.run (q185.run i))) q190 (@Rep.reidx _ q12 _ y _ (@Rep.reidx _ q12 _ y q176 q177 q182) q185) :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ =>
                 Slab.Hom ρ.1.2 ρ.2) _ _ q191 :); have q206 := (fun (q193 : Reidx q185.stage) (q194 : (i : ShelfModel.Sample) → Slab.Hom (q186 (q193.run i)) (q176 (q182.run (q185.run (q193.run i))))) (q195 : Rep q193.stage
                 (Link.snd x y) q194) => have q196 := (Rep.reidx (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v q173 q174 q175) q182) q185) q193 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _
                 (fun i => q170 (q172.run (q175.run (q182.run (q185.run (q193.run i)))))) (@Transfer.Prog.models_empty q193.stage) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx q188 q185) q193) :); have q198 := (Transfer.Prog.models_push _ (fun ρ =>
                 Option ρ.2.K.V) q8 _ v _ (fun i => q173 (q175.run (q182.run (q185.run (q193.run i))))) q197 q196 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ (fun i => q176
                 (q182.run (q185.run (q193.run i)))) q198 (@Rep.reidx _ q12 _ y _ (@Rep.reidx _ q12 _ y _ (@Rep.reidx _ q12 _ y q176 q177 q182) q185) q193) :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.1.2.C))) q12 _ q27 _ (fun i => q186 (q193.run i)) q199 (@Rep.reidx _ q12 _ q27 q186 q187 q193) :); have q201 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A)
                 (songs y v) _ 0 _ (fun i => q183 (q185.run (q193.run i))) q200 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q183 q184 q185) q193) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q27 y) _
                 (Link.snd x y) _ q194 q201 q195 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ q27 _ (fun i => q186 (q193.run i)) q198 (@Rep.reidx _ q12 _ q27 q186 q187 q193) :);
                 have q204 := (Transfer.Prog.rep_readType _ (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q203 :); have q205 := (@Transfer.Prog.fits q193.stage
                 ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test
                 (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) × Slab.Hom ρ.1.2 ρ.1.1.2) (fun ρ => Test (Clock.ports ρ.1.1.1.1.1.2.K ρ.1.1.1.1.2) ρ.1.1.2.A) (fun ρ => Test.pull ρ.1.2 (DFunLike.coe ρ.2)) (Transfer.Prog.push
                 ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ =>
                 Slab.Hom ρ.1.2 ρ.1.1.2) (links q27 y) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ =>
                 Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                 Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) y) q27) 0) (Link.snd x y)) q31 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q170 (q172.run (q175.run (q182.run (q185.run
                 (q193.run i)))))⟩, q173 (q175.run (q182.run (q185.run (q193.run i))))⟩, q176 (q182.run (q185.run (q193.run i)))⟩, q186 (q193.run i)⟩, q183 (q185.run (q193.run i))⟩, q194 i⟩) q202 q204 :);
                 (Transfer.doneBase q193.stage _ q205 :) :); (Transfer.discharge _ _ (links q27 y) _ _ q192 q206 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                 (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.f _ (Rep.reidx (Rep.reidx q171 q172) q175) q182))) q208 :) :); (Transfer.discharge _ _ (songs y v) _ _ q181 q210 :) :);
                 (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q169 q4 _ z.f q170 q171 q172))) q211 :) :);
                 (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q169 _ _ _ _ (@Transfer.Prog.models_push q169 (PUnit.{1}) _ q4 _ z.f _ q170 (@Transfer.Prog.models_empty q169) q171)) q213 :) :);
                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q169 (Type 2) Frame) q215 :)
               have q238 := fun (q218 : ShelfModel.Stage) => have q236 := (fun (q219 : ShelfModel.Sample → Frame) (q220 : Rep q218 z.f q219) => have q234 := (fun (q221 : Reidx q218) (q222 : (i : ShelfModel.Sample) → Option (q219
                 (q221.run i)).K.V) (q223 : Rep q221.stage v q222) => have q232 := (fun (q224 : Reidx q221.stage) (q225 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q219 (q221.run (q224.run i))).C)))
                 (q226 : Rep q224.stage y q225) => have q227 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q219 (q221.run (q224.run i))) (@Transfer.Prog.models_empty q224.stage) (Rep.reidx
                 (Rep.reidx q220 q221) q224) :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q222 (q224.run i)) q227 (@Rep.reidx _ q8 _ v q222 q223 q224) :);
                 have q229 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ q225 q228 q226 :); have q230 := (Transfer.Prog.rep_readType _ (fun ρ => Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) _ _ q229 :); have q231 := (@Transfer.Prog.fits q224.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test
                 (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => 0) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                 (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) y) (songs y v) (fun i => ⟨⟨⟨PUnit.unit, q219 (q221.run (q224.run i))⟩, q222 (q224.run i)⟩, q225 i⟩) q229 q230 :);
                 (Transfer.doneBase q224.stage _ q231 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _)
                 (@Rep.reidx q218 q4 _ z.f q219 q220 q221))) q232 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q218 _ _ _ _ (@Transfer.Prog.models_push q218 (PUnit.{1}) _ q4 _ z.f _ q219
                 (@Transfer.Prog.models_empty q218) q220)) q234 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q218 (Type 2) Frame) q236 :)
               have q259 := fun (q1 : ShelfModel.Stage) => have q257 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q255 := (fun (q5 : Reidx q1) (q6 : (i : ShelfModel.Sample) → Option (q2 (q5.run i)).K.V)
                 (q7 : Rep q5.stage v q6) => have q253 := (fun (q9 : Reidx q5.stage) (q10 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q9.run i))).C))) (q11 : Rep q9.stage x q10) =>
                 have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q5) q9) :); have q14 := (Transfer.Prog.rep_readType _
                 (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q13 :); have q252 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → Slab (Catalog.Sym (Catalog.tokens (q2 (q5.run (q9.run (q15.run i)))).C)))
                 (q17 : Rep q15.stage y q16) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q4 _ z.f _ (fun i => q2 (q5.run (q9.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx
                 (Rep.reidx q3 q5) q9) q15) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.2.C))) q12 _ x _ (fun i => q10 (q15.run i)) q41 (@Rep.reidx _ q12 _ x q10 q11 q15) :);
                 have q43 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ q16 q42 q17 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@Bed.prod._proof_1 z x y) _ q43 :);
                 have q45 := (Transfer.Prog.models_push _ (fun ρ => Option ρ.2.K.V) q8 _ v _ (fun i => q6 (q9.run (q15.run i))) q41 (@Rep.reidx _ q8 _ v _ (@Rep.reidx _ q8 _ v q6 q7 q9) q15) :);
                 have q46 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
                 Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) q27 (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩) (fun i => Slab.prod (q10 (q15.run i))
                 (q16 i)) q45 q44 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q40) _ q46 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q160) _
                 (@Transfer.Prog.models_push _ _ _ q12 _ x _ _ q45 (@Rep.reidx _ q12 _ x q10 q11 q15)) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ x _ (fun i => q10
                 (q15.run i)) q45 (@Rep.reidx _ q12 _ x q10 q11 q15) :); have q163 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab
                 (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                 (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q4 Transfer.Prog.empty z.f) v) x) q27 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩)
                 (fun i => Slab.prod (q10 (q15.run i)) (q16 i)) q162 q44 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs x v) _ 0 _ (fun i => 0) q163 q161 :);
                 have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@Link.fst._proof_1 z x y) _ q43 :); have q166 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q27 x) (Transfer.Prog.push
                 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A)
                 (songs x v) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) x) q27) 0) (Link.fst x y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩, q10 (q15.run i)⟩, Slab.prod (q10 (q15.run i)) (q16 i)⟩, 0⟩) (fun i =>
                 AddMonoidHom.fst (q10 (q15.run i)).A (q16 i).A) q164 q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q166 :); have q168 := (@Transfer.Prog.models_push q15.stage
                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q31 (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) q27) q64 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩, Slab.prod (q10 (q15.run i)) (q16 i)⟩) (fun i => Test.pull 0 (DFunLike.coe
                 (AddMonoidHom.fst (q10 (q15.run i)).A (q16 i).A))) q46 q167 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q238) _ (@Transfer.Prog.models_push _ _ _ q12 _ y _ q16 q45 q17) :);
                 have q240 := (Transfer.Prog.models_push _ (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 _ y _ q16 q45 q17 :); have q241 := (@Transfer.Prog.models_push q15.stage
                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) y) q27 (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩, q16 i⟩) (fun i => Slab.prod (q10 (q15.run i)) (q16 i)) q240 q44 :);
                 have q242 := (Transfer.Prog.models_push _ (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) _ 0 _ (fun i => 0) q241 q239 :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _
                 (@Link.snd._proof_1 z x y) _ q43 :); have q244 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym
                 (Catalog.tokens ρ.1.1.2.C))) × Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (fun ρ => Slab.Hom ρ.1.2 ρ.1.1.2) (links q27 y) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab
                 (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) (songs y v) (Transfer.Prog.push
                 ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q12 (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) y) q27) 0) (Link.snd x y) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩, q16 i⟩, Slab.prod (q10 (q15.run i)) (q16 i)⟩, 0⟩) (fun i =>
                 AddMonoidHom.snd (q10 (q15.run i)).A (q16 i).A) q242 q243 :); have q245 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q217) _ q244 :); have q246 := (@Transfer.Prog.models_push q15.stage
                 ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) × Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) (fun ρ => Test (Clock.ports ρ.1.1.1.2.K ρ.1.1.2) ρ.1.2.A) q31
                 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) × Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Test (Clock.ports ρ.1.1.2.K ρ.1.2) ρ.2.A) q31 (Transfer.Prog.push
                 ((ρ : (_ : PUnit.{1}) × Frame) × Option ρ.2.K.V) (fun ρ => Slab (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V) q8 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                 Frame) q4 Transfer.Prog.empty z.f) v) q27) q64) q73 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q9.run (q15.run i)))⟩, q6 (q9.run (q15.run i))⟩, Slab.prod (q10 (q15.run i)) (q16 i)⟩, Test.pull 0 (DFunLike.coe (AddMonoidHom.fst
                 (q10 (q15.run i)).A (q16 i).A))⟩) (fun i => Test.pull 0 (DFunLike.coe (AddMonoidHom.snd (q10 (q15.run i)).A (q16 i).A))) q168 q245 :); have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q90) _ q246 :);
                 have q250 := (fun (q248 : ShelfModel.Sample) => @q0 (q2 (q5.run (q9.run (q15.run q248)))) (q6 (q9.run (q15.run q248))) (q10 (q15.run q248)) (q16 q248) :); have q251 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _
                 (prod 0 0) _ _ q47 q247) q250 :); (Transfer.doneBase q15.stage _ q251 :) :); (Transfer.discharge _ _ q12 _ _ q14 q252 :) :); (Transfer.discharge _ _ q12 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.f q2 q3 q5))) q253 :) :); (Transfer.discharge _ _ q8 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                 (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q255 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q257 :)
               exact Transfer.doneClose _ _ q259); clear x y gross_zero_prod hx hy v; intro capture v x y); simp

theorem price_prod (h : t.Good) {s : Song y v} (k : s.Good) :
    (t.prod s).price ω = t.price ω + s.price ω := by
  rw [price,gross_prod ω h k,gross_zero_prod ω h.ready k.ready,price,price]
  ring
