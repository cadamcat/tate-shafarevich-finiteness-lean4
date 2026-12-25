-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Glass
public import OAI.NumberTheory.EllipticRank.FQ.Kiln.Range

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Forge
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow Press Engine
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
open HX.Knobs

variable {z : Input} {a b : z.sig.Wire}

open Classical HX

def Inside (p : z.P) (i : z.loc) : Prop :=
  Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).Label) × (delta% (delta% ρ.1).2).K.V) (fun ρ =>
    (delta% (delta% ρ.1).2) ∈ (delta% (delta% (delta% ρ.1).1).2).labels ∧ (delta% ρ.2) ∈ (delta% (delta% (delta% ρ.1).1).2).group (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).Label) (fun ρ =>
    (delta% (delta% ρ.1).2).K.V) (Input.loc z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).Label) (Input.P z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) p) i)

def outside (p : z.P) : IPred z.loc := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).Label) (fun ρ => (delta% (delta% ρ.1).2).K.V → Prop) (fun ρ i =>
  ¬((delta% ρ.2) ∈ (delta% (delta% ρ.1).2).labels ∧ i ∈ (delta% (delta% ρ.1).2).group (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => (delta% ρ.2).Label) (Input.P z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) p) (IPred (Input.loc z)) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q13 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                              (q4.run i)).Label) (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2 (q4.run i)).K.V)
                                              (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q4.stage)
                                              (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q7
                                              (@Transfer.tr_std q4.stage Type Prop) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                              (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label)
                                              (Input.P z) _ p _ q5 q10 q6 :); have q12 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ i =>
                                              ¬(ρ.2 ∈ ρ.1.2.labels ∧ i ∈ ρ.1.2.group ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) (Input.P z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                              (fixed Frame) Transfer.Prog.empty z.f) p) (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q11 q9 :); (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.discharge _ _
                                              (Input.P z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q13 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q15 :)
                                            exact Transfer.doneClose _ _ q17))

namespace Batch
variable (x : Batch a) (p : z.P)

/-- Pan reduction, muted outside the chosen group. -/
def pan (h : x.Ready) : Plan a :=
  x.smelt h.sings _ (Input.valid_blind (outside p))

theorem legal_pan : Legal (@pan z) := by unfold pan; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                    (@Plot.app J_3 (fun i => Input.Valid z (Input.blind z (plain (x (ieval r (ieval r_1 (ieval r_2 i))))) (outside (x_2 (ieval r_2 i))))) (fun i x_4 => Plan (x (ieval r (ieval r_1
                                                       (ieval r_2 i))))) (trivialSpace Unit) Card.space (fun i => instLawTrivialSpaceUnit (Input.Valid z (Input.blind z (plain (x (ieval r (ieval r_1 (ieval r_2 i))))) (outside (x_2
                                                       (ieval r_2 i)))))) (fun i x_4 => Card.instLawSpace) (fun i => smelt (x_1 (ieval r_1 (ieval r_2 i))) (Ready.sings (x_3 i)) (Input.blind z (plain (x (ieval r (ieval r_1 (ieval r_2 i)))))
                                                       (outside (x_2 (ieval r_2 i))))) (@Plot.app J_3 (fun i => NSA.Obj.El (Input.Cmd z (plain (x (ieval r (ieval r_1 (ieval r_2 i))))))) (fun i x_4 => Input.Valid z x_4 → Plan (x (ieval r
                                                      (ieval r_1 (ieval r_2 i))))) (internalSpace Dyn) (Space.hom (trivialSpace Unit) Card.space) (fun i => instLawElInternalSpaceDyn (Input.Cmd z (plain (x (ieval r (ieval r_1
                                                      (ieval r_2 i))))))) (fun i x_4 => instLawForallHom) (fun i => smelt (x_1 (ieval r_1 (ieval r_2 i))) (Ready.sings (x_3 i))) (@Plot.app J_3 (fun i => Sings (x_1 (ieval r_1 (ieval r_2 i)))
                                                      (plain (x (ieval r (ieval r_1 (ieval r_2 i)))))) (fun i x_4 => (t : NSA.Obj.El (Input.Cmd z (plain (x (ieval r (ieval r_1 (ieval r_2 i))))))) → Input.Valid z t → Plan (x (ieval r
                                                      (ieval r_1 (ieval r_2 i))))) (trivialSpace Unit) (Space.hom (internalSpace Dyn) (Space.hom (trivialSpace Unit) Card.space)) (fun i => instLawTrivialSpaceUnit (Sings (x_1 (ieval r_1
                                                      (ieval r_2 i))) (plain (x (ieval r (ieval r_1 (ieval r_2 i))))))) (fun i x_4 => instLawForallHom) (fun i => smelt (x_1 (ieval r_1 (ieval r_2 i)))) (@Plot.app J_3 (fun i => NSA.Obj.El
                                                      (Input.Voices z (x (ieval r (ieval r_1 (ieval r_2 i)))))) (fun i x_4 => Sings (x_1 (ieval r_1 (ieval r_2 i))) x_4 → (t : NSA.Obj.El (Input.Cmd z x_4)) → Input.Valid z t → Plan (x
                                                      (ieval r (ieval r_1 (ieval r_2 i))))) (internalSpace Dyn) (Space.hom (trivialSpace Unit) (Space.hom (internalSpace Dyn) (Space.hom (trivialSpace Unit) Card.space))) (fun i =>
                                                      instLawElInternalSpaceDyn (Input.Voices z (x (ieval r (ieval r_1 (ieval r_2 i)))))) (fun i x_4 => instLawForallHom) (fun i => @smelt z (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_1
                                                      (ieval r_1 (ieval r_2 i)))) (@Plot.app J_3 (fun i => Batch (x (ieval r (ieval r_1 (ieval r_2 i))))) (fun i x_4 => {r_3 : NSA.Obj.El (Input.Voices z (x (ieval r (ieval r_1
                                                      (ieval r_2 i)))))} → Sings x_4 r_3 → (t : NSA.Obj.El (Input.Cmd z r_3)) → Input.Valid z t → Plan (x (ieval r (ieval r_1 (ieval r_2 i))))) (internalSpace Dyn) (Space.hom
                                                      (internalSpace Dyn) (Space.hom (trivialSpace Unit) (Space.hom (internalSpace Dyn) (Space.hom (trivialSpace Unit) Card.space)))) (fun i => instLawElInternalSpaceDyn (batches (x (ieval r
                                                      (ieval r_1 (ieval r_2 i)))))) (fun i x_4 => instLawForallHom) (fun i => smelt) (@Plot.app J_3 (fun i => (Input.sig z).Wire) (fun i x =>
                                                      (x_4 : Batch x) → {r : NSA.Obj.El (Input.Voices z x)} → Sings x_4 r → (t : NSA.Obj.El (Input.Cmd z r)) → Input.Valid z t → Plan x)
                                                       (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Space.hom (trivialSpace Unit) (Space.hom (internalSpace Dyn) (Space.hom
                                                         (trivialSpace Unit) Card.space))))) (fun i => instLawSubtype fun a => Input.Active z a) (fun i x => instLawForallHom) (fun x => @smelt z) (legal_smelt J_3) (fun i => x (ieval r
                                                         (ieval r_1 (ieval r_2 i)))) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J) (fun i x => (Input.sig z).Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J)
                                                         (fun i x => instLawSubtype fun a => Input.Active z a) (fun x_4 => x) (Plot.asLegal a J_3) (fun i => ieval r (ieval r_1 (ieval r_2 i))) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_1)
                                                         (fun i x => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_1) (fun i x => instLawElInternalSpaceDyn ↑J) (fun x => ieval r)
                                                         (legal_ieval_const r J_3) (fun i => ieval r_1 (ieval r_2 i)) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_2) (fun i x => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                         instLawElInternalSpaceDyn ↑J_2) (fun i x => instLawElInternalSpaceDyn ↑J_1) (fun x => ieval r_1) (legal_ieval_const r_1 J_3) (fun i => ieval r_2 i) (@Plot.app J_3 (fun i =>
                                                         NSA.Obj.El ↑J_3) (fun i x => NSA.Obj.El ↑J_2) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_3) (fun i x => instLawElInternalSpaceDyn ↑J_2) (fun x =>
                                                         ieval r_2) (legal_ieval_const r_2 J_3) (fun i => i)
                                                         (plot_id J_3) :) :) :) :) :) (fun i => x_1 (ieval r_1 (ieval r_2 i))) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_1) (fun i x_4 => Batch (x (ieval r x_4))) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_1) (fun i x_4 => instLawElInternalSpaceDyn (batches (x (ieval r x_4)))) (fun x => x_1) (Plot.asLegal a_1 J_3) (fun i => ieval r_1 (ieval r_2 i)) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_2) (fun i x => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_2) (fun i x => instLawElInternalSpaceDyn ↑J_1) (fun x => ieval r_1) (legal_ieval_const r_1 J_3) (fun i => ieval r_2 i) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_3) (fun i x => NSA.Obj.El ↑J_2) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_3) (fun i x => instLawElInternalSpaceDyn ↑J_2) (fun x => ieval r_2) (legal_ieval_const r_2 J_3) (fun i => i) (plot_id J_3) :) :) :) :) (fun i => plain (x (ieval r (ieval r_1 (ieval r_2 i))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (fun ρ => Voice.std ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (@Plot.app J_3 (fun i => NSA.Obj.El ↑J) (fun i x => (Input.sig z).Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J) (fun i x => instLawSubtype fun a => Input.Active z a)
                                                       (fun x_4 => x) (Plot.asLegal a J_3) (fun i => ieval r (ieval r_1 (ieval r_2 i))) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_1) (fun i x => NSA.Obj.El ↑J) (internalSpace Dyn)
                                                         (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_1) (fun i x => instLawElInternalSpaceDyn ↑J) (fun x => ieval r) (legal_ieval_const r J_3) (fun i => ieval r_1 (ieval r_2 i))
                                                         (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_2) (fun i x => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_2) (fun i x =>
                                                         instLawElInternalSpaceDyn ↑J_1) (fun x => ieval r_1) (legal_ieval_const r_1 J_3) (fun i => ieval r_2 i) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_3) (fun i x => NSA.Obj.El ↑J_2)
                                                         (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_3) (fun i x => instLawElInternalSpaceDyn ↑J_2) (fun x => ieval r_2) (legal_ieval_const r_2 J_3)
                                                         (fun i => i) (plot_id J_3) :) :) :) :)))) :) (fun i => Ready.sings (x_3 i)) (plot_proof fun i => Ready.sings (x_3 i)) :) (fun i => Input.blind z (plain (x (ieval r (ieval r_1 (ieval r_2 i))))) (outside (x_2 (ieval r_2 i)))) (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) × (ρ.1.1.2.K.V → Prop)) (fun ρ => Frame.Cmd ρ.1.1.1.2 ρ.1.2) (fun ρ => Frame.blind ρ.1.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Voice ρ.2) (fun ρ => ρ.1.1.2.K.V → Prop) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (plot_val (@Plot.app J_3 (fun i => NSA.Obj.El ↑J) (fun i x => (Input.sig z).Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J) (fun i x => instLawSubtype fun a => Input.Active z a) (fun x_4 => x) (Plot.asLegal a J_3) (fun i => ieval r (ieval r_1 (ieval r_2 i))) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_1) (fun i x => NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_1) (fun i x => instLawElInternalSpaceDyn ↑J) (fun x => ieval r) (legal_ieval_const r J_3) (fun i => ieval r_1 (ieval r_2 i)) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_2) (fun i x => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_2) (fun i x => instLawElInternalSpaceDyn ↑J_1) (fun x => ieval r_1) (legal_ieval_const r_1 J_3) (fun i => ieval r_2 i) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_3) (fun i x => NSA.Obj.El ↑J_2) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_3) (fun i x => instLawElInternalSpaceDyn ↑J_2) (fun x => ieval r_2) (legal_ieval_const r_2 J_3) (fun i => i) (plot_id J_3) :) :) :) :))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Voice ρ.2) (fun ρ => Voice.std ρ.2)
                                                       (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3)
                                                          (plot_val (@Plot.app J_3 (fun i => NSA.Obj.El ↑J) (fun i x => (Input.sig z).Wire) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J) (fun i x =>
                                                         instLawSubtype fun a => Input.Active z a) (fun x_4 => x) (Plot.asLegal a J_3) (fun i => ieval r (ieval r_1 (ieval r_2 i))) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_1) (fun i x =>
                                                         NSA.Obj.El ↑J) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_1) (fun i x => instLawElInternalSpaceDyn ↑J) (fun x => ieval r) (legal_ieval_const r J_3)
                                                         (fun i => ieval r_1 (ieval r_2 i)) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_2) (fun i x => NSA.Obj.El ↑J_1) (internalSpace Dyn) (internalSpace Dyn) (fun i =>
                                                         instLawElInternalSpaceDyn ↑J_2) (fun i x => instLawElInternalSpaceDyn ↑J_1) (fun x => ieval r_1) (legal_ieval_const r_1 J_3) (fun i => ieval r_2 i) (@Plot.app J_3 (fun i =>
                                                         NSA.Obj.El ↑J_3) (fun i x => NSA.Obj.El ↑J_2) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_3) (fun i x => instLawElInternalSpaceDyn ↑J_2) (fun x =>
                                                         ieval r_2) (legal_ieval_const r_2 J_3) (fun i => i)
                                                         (plot_id J_3) :) :) :) :))))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ i => ¬(ρ.2 ∈ ρ.1.2.labels ∧ i ∈ ρ.1.2.group ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.2) J_3) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_2) (fun i x => NSA.Obj.El (Input.P z)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_2) (fun i x => instLawElInternalSpaceDyn (Input.P z)) (fun x => x_2) (Plot.asLegal a_2 J_3) (fun i => ieval r_2 i) (@Plot.app J_3 (fun i => NSA.Obj.El ↑J_3) (fun i x => NSA.Obj.El ↑J_2) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn ↑J_3) (fun i x => instLawElInternalSpaceDyn ↑J_2) (fun x => ieval r_2) (legal_ieval_const r_2 J_3) (fun i => i) (plot_id J_3) :) :))))) :) (fun i => pan._proof_1 (x_2 (ieval r_2 i))) (plot_proof fun i => pan._proof_1 (x_2 (ieval r_2 i))) :)

@[simp] theorem pan_local (h : x.Ready) (i : z.loc) :
    (localAt i).zone (x.pan p h) =
      if Inside p i then x.pane Oracle.master (hot z i) h else ⊥ := by
  change x.molten _ _ _ _ _ = _
  rw [molten_blind _ _ _ h.clear]
  have e : i ∈ outside p ↔ ¬Inside p i := by (suffices q0 : ∀ (capture : Frame) (p : capture.Label) (i : capture.K.V), (fun i => ¬(p ∈ capture.labels ∧ i ∈ capture.group p)) i ↔ ¬(p ∈ capture.labels ∧ i ∈ capture.group p) from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q10 := @ieval._proof_1 (Input.loc z) (fixed Prop) (outside p) i
                                                 have q31 := fun (q15 : ShelfModel.Stage) => have q29 := (fun (q16 : ShelfModel.Sample → Frame) (q17 : Rep q15 z.f q16) => have q27 := (fun (q18 : Reidx q15)
                                                   (q19 : (i : ShelfModel.Sample) → (q16 (q18.run i)).Label) (q20 : Rep q18.stage p q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _
                                                   (fun i => (q16 (q18.run i)).K.V) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                   (@Transfer.Prog.models_empty q18.stage) (@Rep.reidx q15 _ _ z.f q16 q17 q18))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                                   (fun i => Prop) q21 (@Transfer.tr_std q18.stage Type Prop) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _
                                                   (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q16 (q18.run i)) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx q17 q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.2.Label) (Input.P z) _ p _ q19 q24 q20 :); have q26 := (@Transfer.Prog.fits q18.stage ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.Label) (fun ρ => ρ.1.2.K.V → Prop) (fun ρ i =>
                                                   ¬(ρ.2 ∈ ρ.1.2.labels ∧ i ∈ ρ.1.2.group ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.Label) (Input.P z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                   (fixed Frame) Transfer.Prog.empty z.f) p) (IPred (Input.loc z)) (fun i => ⟨⟨PUnit.unit, q16 (q18.run i)⟩, q19 i⟩) q25 q23 :); (Transfer.doneBase q18.stage _ q26 :) :);
                                                   (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType q15 _ _ _ _ (@Transfer.Prog.models_push q15 (PUnit.{1}) _ _ _ z.f _ q16
                                                   (@Transfer.Prog.models_empty q15) q17)) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 2) Frame) q29 :)
                                                 have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q47 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2
                                                   (q4.run i)).Label) (q6 : Rep q4.stage p q5) => have q45 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → (q2 (q4.run (q7.run i))).K.V) (q9 : Rep q7.stage i q8) =>
                                                   have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                                   have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.loc z) _ (fun i => (q2
                                                   (q4.run (q7.run i))).K.V) (@Transfer.Prog.models_empty q7.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
                                                   Prop) q13 (@Transfer.tr_std q7.stage Type Prop) :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q31) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q11
                                                   (@Rep.reidx _ _ _ p q5 q6 q7)) :); have q33 := (@Transfer.Prog.models_push q7.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (NSA.Arr (Input.loc z) (fixed Prop))
                                                   (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                   (Input.loc z)) (fixed Prop)) (outside p) (fun i => ⟨⟨PUnit.unit, (q2 (q4.run (q7.run i))).K.V⟩, Prop⟩) (fun i i_1 => ¬(q5 (q7.run i) ∈ (q2 (q4.run (q7.run i))).labels ∧ i_1 ∈ (q2 (q4.run
                                                   (q7.run i))).group (q5 (q7.run i)))) q14 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Input.loc z) _ i _ q8 q33 q9 :); have q35 := (Transfer.Prog.models_push _
                                                   (fun ρ => Prop) (fixed Prop) _ (ieval (outside p) i) _ (fun i => ¬(q5 (q7.run i) ∈ (q2 (q4.run (q7.run i))).labels ∧ q8 i ∈ (q2 (q4.run (q7.run i))).group (q5 (q7.run i))))
                                                   (@Transfer.Prog.models_empty q7.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q34) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q35 :);
                                                   have q37 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q7.run i)) q11 (Rep.reidx q6 q7) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                                   ρ.1.2.K.V) (Input.loc z) _ i _ q8 q37 q9 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q38 :); have q40 := (Transfer.tr_iff
                                                   (i ∈ outside p) _ _ _ q36 (Transfer.tr_not (Inside p i) _ q39) :); have q43 := (fun (q41 : ShelfModel.Sample) => q0 (q2 (q4.run (q7.run q41))) (q5 (q7.run q41)) (q8 q41) :);
                                                   (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q40 q43) :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                   (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q45 :) :); (Transfer.discharge _ _ (Input.P z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                   (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q49 :)
                                                 exact Transfer.doneClose _ _ q51); clear p pan_local i; intro capture p i); rfl
  simp only [e,ite_not]

end Batch

/-- Integrated reduction (local pane on group, zero elsewhere). -/
def red (p : z.P) {a : z.sig.Wire} (U : (C z).Zone a) : (H z).Zone a :=
  (ambient z).zone ((emblem U).batch.pan p (emblem_ready U))

theorem Batch.red_eq (x : Batch a) (p : z.P) (h : x.Ready) :
    red p (x.zone h) = (ambient z).zone (x.pan p h) := by
  apply ambient_eq; intro i
  rw [pan_local,pan_local,pane_eq _ _ _ (zone_emblem _)]

theorem legal_red : Legal (@red z) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → NSA.Obj.El (Input.P z)), Plot x → ∀ (x_1 : NSA.Obj.El ↑I → (Input.sig z).Wire), Plot x_1 → ∀ (x_2 : (i : NSA.Obj.El ↑I) → (C z).Zone (x_1 i)), Plot x_2 → Plot fun i => red (x i) (x_2 i) from
    fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => h J_2 (fun j => x (ieval r (ieval r_1 j))) (Plot.reindex (Plot.reindex a r) r_1) (fun j => x_1 (ieval r_1 j)) (Plot.reindex a_1 r_1) x_2 a_2
  refine fun P p hp a ha U hu => (?_ : Plot fun i => red (p i) (U i))
  obtain ⟨x,h,hx,rfl⟩ := present_batch (U:=U) (by exact fun I => Plot.asLegal ha I) (by exact fun I => Plot.asLegal hu I)
  simp only [Batch.red_eq]
  exact Plot.app (Plot.app (Lab.legal_zone (ambient z) P) ha)
          (Plot.app (Plot.app (Plot.app (Plot.app (Batch.legal_pan P) ha) (Plot.app (hx P) (plot_id P))) hp)
            (plot_proof fun i => h i))

theorem red_off {p : z.P} (hp : p ∉ z.marks) (U : (C z).Zone a) :
    red p U = ⊥ := by
  rw [← (ambient z).zone_nil]
  apply ambient_eq; intro i
  have : ¬ Inside p i := by (suffices q0 : ∀ (capture : Frame) {p : capture.Label}, p ∉ capture.labels → ∀ (i : capture.K.V), ¬(p ∈ capture.labels ∧ i ∈ capture.group p) from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q29 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).Label)
                                  (q6 : Rep q4.stage p q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Input.P z) _ (fun i => (q2 (q4.run i)).Label) (@Transfer.Prog.models_empty q4.stage)
                                  (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) :);
                                  have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                  have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.marks._proof_1 z) _ q8 :); have q10 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Input.P z))
                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Input.P z)) (Input.marks z) (fun i => ⟨PUnit.unit, (q2 (q4.run i)).Label⟩) (fun i => (q2
                                  (q4.run i)).labels) q7 q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) (Input.P z) _ p _ q5 q10 q6 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q11 :);
                                  have q27 := (fun (q13 : Reidx q4.stage) (q14 : ∀ (i : ShelfModel.Sample), q5 (q13.run i) ∉ (q2 (q4.run (q13.run i))).labels) => have q25 := (fun (q15 : Reidx q13.stage) (q16 : (i : ShelfModel.Sample) → (q2
                                  (q4.run (q13.run (q15.run i)))).K.V) (q17 : Rep q15.stage i q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q13.run (q15.run i))))
                                  (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q13) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.Label) (Input.P z) _ p _ (fun i => q5 (q13.run
                                  (q15.run i))) q18 (Rep.reidx (Rep.reidx q6 q13) q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.K.V) (Input.loc z) _ i _ q16 q19 q17 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                  ρ.1.2 ∈ ρ.1.1.2.labels ∧ ρ.2 ∈ ρ.1.1.2.group ρ.1.2) _ _ q20 :); have q23 := (fun (q22 : ShelfModel.Sample) => q0 _ (q14 (q15.run q22)) (q16 q22) :); have q24 := (Transfer.finish _ _ (Transfer.tr_not
                                  (Inside p i) _ q21) q23 :); (Transfer.doneBase q15.stage _ q24 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                  (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q13))) q25 :) :); (Transfer.dischargeProof _ _ _ hp _ (Transfer.tr_not _ _ q12) q27 :) :); (Transfer.discharge _ _ (Input.P z) _ _
                                  (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q29 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q31 :)
                                exact Transfer.doneClose _ _ q33); clear p hp i; intro capture p hp i); simp [hp]
  simp [this]

theorem red_carries (p : z.P) (U : (C z).Zone a) (f : z.sig.Arr a b) (V : (C z).Zone b)
    (l : U.image f ≤ V) :
    (red p U).image f ≤ red p V := by
  obtain ⟨x,h,rfl⟩ := rep U
  obtain ⟨y,k,rfl⟩ := rep V
  rw [Batch.red_eq,Batch.red_eq,← Lab.zone_map]
  apply ambient_le; intro i
  rw [Lab.zone_map,Batch.pan_local,Batch.pan_local]
  split_ifs
  · exact Batch.vectors _ h k f l _
  · rw [Zone.image_bot]
