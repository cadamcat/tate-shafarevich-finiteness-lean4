-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Roster
public import OAI.NumberTheory.EllipticRank.Ambient.Rehearsal

import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Boat
import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Delivery
import OAI.NumberTheory.EllipticRank.Ambient.Foyer.Schedule
import OAI.NumberTheory.EllipticRank.Ambient.Sections.Sections
import OAI.NumberTheory.EllipticRank.Ambient.Blues.Guard
import OAI.NumberTheory.RankCircuits.Rectangle.Install.Bind

/-!
# Raw station construction retaining the colors

Follows OAI.NumberTheory.EllipticRank.Ambient.Perform, inlining the last
part to specify which engagements and which delivery to use,
and prove the stronger conclusion.
-/

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA
open scoped Performance

set_option synthInstance.maxSize 4096

variable [PrismAPI] [Spectrum.WAPI]

theorem Run.funded (z : Run) [z.toPlayhouse.OffBook] (hc : z.press.toPlant.Colored)
    (supplies : Provisions z.p) (refund : z.NilSale) :
    ∃ d : z.Engagement, (z.plates d.printing).Seated := by
  obtain ⟨a,can⟩ := z.span.2.1
  obtain ⟨p,col⟩ := z.blues z.span refund
  let := z.span.1
  let b := z.boat p z.flotilla
  let := z.fair supplies col
  exact ⟨⟨z.span.1,a,can, (z.plates p).stitch b.stencil,
           z.stitch_colored col _, b.fitted,b.gauges,b.air,b.wind⟩, z.seated hc p⟩

theorem Playhouse.funded (z : Playhouse) (hc : ∀ v, (z.fuel v).toPlant.Colored)
    (supplies : Provisions z.p) (retail : (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Program.Retail (delta% ρ.2).toProgram) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
      (delta% z.1)))) :
    ∃ b : Showpiece z, b.Premiere ∧ Gauges (b.plates .mid .big) ∧ (b.plates .mid .big).Seated := by
  let := z.off_book supplies (by (suffices q0 : ∀ (P : Production), Program.Retail P.toProgram → Program.Retail P.toProgram from (by
                                     set_option backward.isDefEq.respectTransparency false in
                                     have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q14 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2
                                       (q4.run i) = q2 (q4.run i)) => have q12 := (fun (q6 : Reidx q4.stage) (q7 : ∀ (i : ShelfModel.Sample), Program.Retail (q2 (q4.run (q6.run i))).toProgram) => have q8 := (Transfer.Prog.models_push _
                                       (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q9 := (Transfer.Prog.tr_readProp _
                                       (fun ρ => Program.Retail ρ.2.toProgram) _ _ q8 :); have q11 := (Transfer.finish _ _ q9 (fun (q10 : ShelfModel.Sample) => q0 _ (q7 q10)) :); (Transfer.doneBase q6.stage _ q11 :) :);
                                       (Transfer.dischargeProof _ _ _ retail _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _)
                                       (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q12 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q14 :) :);
                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q16 :)
                                     exact Transfer.doneClose _ _ q18); clear retail; intro P retail); exact retail)
  choose f hf using fun v r => (z.gala v r).funded (hc v) supplies z.nilSale
  let d : CurtainCall z := ⟨f⟩
  exact ⟨d.piece, ⟨d.ready,d.signed,playhouse_veto z supplies⟩, d.gauges, hf .mid .big⟩

public theorem roster (geo : Geo.Goal) (gate : Gate.Audience) (host : Hospitality)
    (fees : ∃ K0, 10^12 ≤ K0 ∧ Uniform K0)
    (ready : Oracle.Ready) :
    Roster := by
  -- As in Casting.premiere.
  obtain ⟨K0,lo,uni⟩ := fees
  refine ⟨K0,lo,?_⟩
  intro a cost i
  obtain ⟨s,pre,h⟩ := premises geo host uni a cost i
  obtain ⟨q,rfl,bits,goods⟩ := choreography s pre
  obtain ⟨p,e,ink⟩ : ∃ p, pamphlet p = q ∧ (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p)) := by
    have house := pre.privileges
    (suffices qqq0 : ∀ (q : Program), Scenery.Privileges q.toScenery → ∃ p, p.toProgram = q ∧ Production.Inked p from (by
        rename_i qqi1
        set_option backward.isDefEq.respectTransparency false in
        have qq6 := Choreography._proof_1 q
        have qq27 := fun (qq1 : ShelfModel.Stage) => have qq25 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.rep_read _ _ _ _ _ (Choreography._proof_1 q) _ qq4 :); have qq7 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (Transfer.Prog.read
          ((_ : PUnit.{1}) × Program) (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed Scenery) qq6) _ (fun i => (qq2 i).toScenery)
          (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => Scenery.Privileges ρ.2) _ _ qq7 :); have qq24 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), Scenery.Privileges (qq2
          (qq9.run i)).toScenery) => have qq19 := (fun (qq11 : Hy Production) (qq12 : Reidx qq9.stage) (qq13 : ShelfModel.Sample → Production) (qq14 : Rep qq12.stage qq11 qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ qq11 _ qq13 (@Transfer.Prog.models_empty qq12.stage) qq14 :); have qq16 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 qq11) _ qq15 :); have qq17 := (Transfer.tr_eq _ _
          (pamphlet qq11) _ _ _ qq16 (Rep.reidx (Rep.reidx qq3 qq9) qq12) :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Inked ρ.2) _ _ qq15 :); (Transfer.tr_and _ _ _ _ qq17 qq18 :) :);
          have qq20 := (@Transfer.tr_ex qq9.stage (fixed Production) (fun i => Production) (fun p => pamphlet p = q ∧ Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Production.Inked ρ.2)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p)) (fun i p => p.toProgram = qq2 (qq9.run i) ∧ Production.Inked p) (@Transfer.tr_std qq9.stage (Type 2) Production) qq19 :);
          have qq22 := (fun (qq21 : ShelfModel.Sample) => qqq0 _ (qq10 qq21) :); (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq20 qq22) :) :); (Transfer.dischargeProof _ _ _ house _ qq8 qq24 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq25 :)
        exact Transfer.doneClose _ _ qq27); clear q pre h bits goods house; intro q house)
    exact booking gate q house.house
  have scene : sceneOf p = (Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => Scenery) (fun ρ => (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed Scenery) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq2
                                  (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) _ (fixed Scenery) _ qq4 (@Transfer.tr_std qq1 (Type 2) Scenery) :);
                                  (Transfer.doneBase qq1 _ qq5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq6 :)
                                exact Transfer.doneClose _ _ qq8))) := by
    (suffices qqq0 : ∀ (p : Production) (q : Program), p.toProgram = q → p.toScenery = q.toScenery from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq19 := fun (qq12 : ShelfModel.Stage) => have qq17 := (fun (qq13 : ShelfModel.Sample → Program) (qq14 : Rep qq12 q qq13) => have qq15 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ qq13
          (@Transfer.Prog.models_empty qq12) qq14 :); have qq16 := (Transfer.Prog.fits _ (fun ρ => Scenery) (fun ρ => ρ.2.toScenery) _ (fixed Scenery) _ qq15 (@Transfer.tr_std qq12 (Type 2) Scenery) :); (Transfer.doneBase qq12 _ qq16 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq12 (Type 2) Program) qq17 :)
        have qq31 := fun (qq1 : ShelfModel.Stage) => have qq29 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 p) _ qq6 :); have qq27 := (fun (qq4 : ShelfModel.Sample → Program) (qq5 : Rep qq1 q qq4) => have qq25 := (fun
          (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), (qq2 (qq8.run i)).toProgram = qq4 (qq8.run i)) => have qq10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ (fun i => qq2 (qq8.run i))
          (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :); have qq11 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 p) _ qq10 :); have qq20 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _
          (fun i => qq4 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq5 qq8) :); have qq21 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq19) _ qq20 :); have qq23 := (fun (qq22 : ShelfModel.Sample) =>
          qqq0 _ _ (qq9 qq22) :); have qq24 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (sceneOf p) _ _ _ qq11 qq21) qq23 :); (Transfer.doneBase qq8.stage _ qq24 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _
          (pamphlet p) _ _ _ qq7 qq5) qq25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq29 :)
        exact Transfer.doneClose _ _ qq31); clear q pre h bits goods p e ink; intro p q e); subst q; rfl
  have supplies : Provisions p := by
    refine ⟨scene.symm ▸ pre, ?_, ink⟩
    rw [←runbits_succ]
    have : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p) (fixed ℕ) (by
               (set_option backward.isDefEq.respectTransparency false in
                have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ qq2
                  (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq4 (@Transfer.tr_std qq1 Type ℕ) :); (Transfer.doneBase qq1 _ qq5 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq6 :)
                exact Transfer.doneClose _ _ qq8))) = (Transfer.Prog.read ((_ : PUnit.{1}) × Program) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).bits) (Transfer.Prog.push PUnit.{1} (fun ρ => Program) (fixed Program) Transfer.Prog.empty q) (fixed ℕ) (by
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           have qq8 := fun (qq1 : ShelfModel.Stage) => have qq6 := (fun (qq2 : ShelfModel.Sample → Program) (qq3 : Rep qq1 q qq2) => have qq4 := (Transfer.Prog.models_push _ (fun ρ => Program)
                                                             (fixed Program) _ q _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq4
                                                             (@Transfer.tr_std qq1 Type ℕ) :); (Transfer.doneBase qq1 _ qq5 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq6 :)
                                                           exact Transfer.doneClose _ _ qq8))) := by 
                                       (suffices qqq0 : ∀ (p : Production) (q : Program), p.toProgram = q → p.bits = q.bits from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have qq17 := fun (qq10 : ShelfModel.Stage) => have qq15 := (fun (qq11 : ShelfModel.Sample → Production) (qq12 : Rep qq10 p qq11) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                             (fixed Production) _ p _ qq11 (@Transfer.Prog.models_empty qq10) qq12 :); have qq14 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq13 (@Transfer.tr_std qq10 Type ℕ) :);
                                             (Transfer.doneBase qq10 _ qq14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq10 (Type 2) Production) qq15 :)
                                           have qq27 := fun (qq20 : ShelfModel.Stage) => have qq25 := (fun (qq21 : ShelfModel.Sample → Program) (qq22 : Rep qq20 q qq21) => have qq23 := (Transfer.Prog.models_push _ (fun ρ => Program)
                                             (fixed Program) _ q _ qq21 (@Transfer.Prog.models_empty qq20) qq22 :); have qq24 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.bits) _ (fixed ℕ) _ qq23 (@Transfer.tr_std qq20 Type ℕ) :);
                                             (Transfer.doneBase qq20 _ qq24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq20 (Type 2) Program) qq25 :)
                                           have qq39 := fun (qq1 : ShelfModel.Stage) => have qq37 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                             (fixed Production) _ p _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 p) _ qq6 :); have qq35 := (fun
                                             (qq4 : ShelfModel.Sample → Program) (qq5 : Rep qq1 q qq4) => have qq33 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), (qq2 (qq8.run i)).toProgram = qq4 (qq8.run i)) =>
                                             have qq18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ p _ (fun i => qq2 (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq3 qq8) :);
                                             have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq17) _ qq18 :); have qq28 := (Transfer.Prog.models_push _ (fun ρ => Program) (fixed Program) _ q _ (fun i => qq4
                                             (qq8.run i)) (@Transfer.Prog.models_empty qq8.stage) (Rep.reidx qq5 qq8) :); have qq29 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq27) _ qq28 :); have qq31 := (fun
                                             (qq30 : ShelfModel.Sample) => qqq0 _ _ (qq9 qq30) :); have qq32 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ qq19 qq29) qq31 :); (Transfer.doneBase qq8.stage _ qq32 :) :);
                                             (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ (pamphlet p) _ _ _ qq7 qq5) qq33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq35 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq37 :)
                                           exact Transfer.doneClose _ _ qq39); clear q pre h bits goods p e ink scene; intro p q e); subst q; rfl
    rw [this,bits]
  let z := supplies.playhouse ready FQ.delivery
  obtain ⟨b,ok⟩ := z.funded (fun _ => FQ.colored _) supplies
    (show (Transfer.Prog.readProp ((_ : PUnit.{1}) × Production) (fun ρ => Program.Retail (delta% ρ.2).toProgram) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty p)) by 
                                          (suffices qqq0 : ∀ (p : Production) (q : Program), p.toProgram = q → Program.Retail q → Program.Retail p.toProgram from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have qq25 := fun (qq1 : ShelfModel.Stage) => have qq23 := (fun (qq2 : ShelfModel.Sample → Production) (qq3 : Rep qq1 p qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                (fixed Production) _ p _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq7 := (Transfer.Prog.rep_read _ _ _ _ _ (pamphlet._proof_1 p) _ qq6 :); have qq21 := (fun
                                                (qq4 : ShelfModel.Sample → Program) (qq5 : Rep qq1 q qq4) => have qq19 := (fun (qq8 : Reidx qq1) (qq9 : ∀ (i : ShelfModel.Sample), (qq2 (qq8.run i)).toProgram = qq4 (qq8.run i)) =>
                                                have qq17 := (fun (qq10 : Reidx qq8.stage) (qq11 : ∀ (i : ShelfModel.Sample), Program.Retail (qq4 (qq8.run (qq10.run i)))) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                (fixed Production) _ p _ (fun i => qq2 (qq8.run (qq10.run i))) (@Transfer.Prog.models_empty qq10.stage) (Rep.reidx (Rep.reidx qq3 qq8) qq10) :); have qq13 := (Transfer.Prog.tr_readProp _
                                                (fun ρ => Program.Retail ρ.2.toProgram) _ _ qq12 :); have qq15 := (fun (qq14 : ShelfModel.Sample) => qqq0 _ _ (qq9 (qq10.run qq14)) (qq11 qq14) :); (Transfer.doneBase qq10.stage _
                                                (Transfer.finish _ _ qq13 qq15) :) :); (Transfer.dischargeProof _ _ _ goods _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q _ _
                                                (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ q qq4 qq5 qq8))) qq17 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ (pamphlet p) _ _ _ qq7 qq5) qq19 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Program) qq21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 2) Production) qq23 :)
                                              exact Transfer.doneClose _ _ qq25); clear q pre h bits goods p e ink scene supplies z; intro p q e goods); subst q; exact goods)
  refine ⟨z,b, Soundstage.match_of_stage ?_, ok⟩
  change snapshot (sceneOf p) = _
  rwa [scene]

end OAI.NumberTheory.EllipticRank.Casting
