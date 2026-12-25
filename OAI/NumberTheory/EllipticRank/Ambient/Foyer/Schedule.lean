-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Autograph
public import OAI.NumberTheory.EllipticRank.Ambient.Rehearsal
public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Placard
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Payback

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable [PrismAPI] [Spectrum.WAPI]

theorem virtuosity (hall : Hall) : Virtuosity (fun z => Transfer.Prog.readProp ((_ : PUnit.{1}) × Program) (fun ρ => Program.Retail (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty z)) := by
  intro z supplies retail
  let := z.off_book supplies (by (suffices q0 : ∀ (P : Production), Program.Retail P.toProgram → Program.Retail P.toProgram from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                       (q4.run i) = q2 (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                       (Rep.reidx q3 q4) :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 z.p) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ (pamphlet z.p) _
                                       (fun i => (q2 (q4.run i)).toProgram) (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => Program.Retail ρ.2) _ _ q8 :); have q16 := (fun
                                       (q10 : Reidx q4.stage) (q11 : ∀ (i : ShelfModel.Sample), Program.Retail (q2 (q4.run (q10.run i))).toProgram) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
                                       (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                       Program.Retail ρ.2.toProgram) _ _ q13 :); have q15 := (Transfer.finish _ _ q14 (fun (q12 : ShelfModel.Sample) => q0 _ (q11 q12)) :); (Transfer.doneBase q10.stage _ q15 :) :);
                                       (Transfer.dischargeProof _ _ _ retail _ q9 q16 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q17 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
                                     exact Transfer.doneClose _ _ q21); clear retail; intro P retail); exact retail)
  let d : CurtainCall z :=
    ⟨fun v r => Classical.choice ((z.gala v r).engage hall supplies z.nilSale)⟩
  exact ⟨d.piece, d.ready, d.signed, d.gauges⟩

/-- Deliver via retail choreography and a full curtain call (all runs). -/
theorem schedule (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) (mill : FQ.Delivery) (hall : Hall) :
    Delivered :=
  premiere geo gate host fees ready mill choreography (virtuosity hall)

end OAI.NumberTheory.EllipticRank.Casting
