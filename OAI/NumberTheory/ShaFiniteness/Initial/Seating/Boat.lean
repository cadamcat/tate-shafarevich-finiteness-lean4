-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Paint
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Signal
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.CastOff

/-!
# Seated flotilla press
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
open scoped Performance

namespace Run

set_option allowUnsafeReducibility true in
attribute [local reducible] snapshot sceneOf

variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]

theorem seated (hc : z.press.toPlant.Colored) (t : Printing z.sheets)
    [Fair (z.boat t z.flotilla)] :
    (z.boat t z.flotilla).press.Seated := by
  let b := z.boat t z.flotilla
  intro p hp I _ _ e he
  obtain ⟨c,hc⟩ := hc _ ((z.label_mem z.v p).mp hp) _ (z.seatTag_admit hp e (by (suffices q0 : ∀ (capture : Production) (p : Nat.Primes) (e : I → FinEmb capture.K p), Function.Bijective e → Function.Bijective e from (by
                                                                                    set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1 qi2 _ qi3 _ _
                                                                                    let q7 := sceneOf z.p
                                                                                    let q12 := (Boat.press (boat z t (flotilla z))).k
                                                                                    let q16 := NF.fin q12 p
                                                                                    let q22 := Arr (fixed I) q16
                                                                                    have q44 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed I) _ (fun i => I)
                                                                                      (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type I) :); have q42 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) =>
                                                                                      have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                                                                                      have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
                                                                                      (fixed Scenery) _ q7 _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                      (snapshot._proof_1 q7) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q12 _ (fun i =>
                                                                                      (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q11 :); have q40 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) =>
                                                                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                      FinEmb ρ.1.2.K ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => FinEmb (q2 i).K
                                                                                      (q4 i)) q6 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q39 := (fun (q19 : Reidx q1)
                                                                                      (q20 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q19.run i)).K (q4 (q19.run i))) (q21 : Rep q19.stage e q20) => have q23 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 (q19.run i)).toScenery) (@Transfer.Prog.models_empty q19.stage)
                                                                                      (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                                      (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q2 q3 q19))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                      (snapshot._proof_1 q7) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((Boat.press (boat z t
                                                                                      (flotilla z))).k) _ (fun i => (q2 (q19.run i)).toStationField) (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.models_push _
                                                                                      (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q19.run i)) q25 (Rep.reidx q5 q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                      I → FinEmb ρ.1.2.K ρ.2) q22 _ e _ q20 q26 q21 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Bijective ρ.2) _ _ q27 :); have q38 := (fun
                                                                                      (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Function.Bijective (q20 (q29.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                      Production) (fixed Production) _ z.p _ (fun i => q2 (q19.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q19) q29) :);
                                                                                      have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q19.run (q29.run i))) q31 (Rep.reidx
                                                                                      (Rep.reidx q5 q19) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.2.K ρ.2) (Arr (fixed I) (NF.fin (cfg z).k p)) _ e _
                                                                                      (fun i => q20 (q29.run i)) q32 (@Rep.reidx _ q22 _ e q20 q21 q29) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                                      Function.Bijective ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 _ _ _ (q30 q35) :); (Transfer.doneBase q29.stage _
                                                                                      (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeProof _ _ _ he _ q28 q38 :) :); (Transfer.discharge _ _ q22 _ _ q18 q39 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q40 :) :);
                                                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q42 :)
                                                                                    exact Transfer.doneClose _ _ q44); clear p hp e he; intro capture p e he); exact he))
  refine ⟨c,hc.dim,?_⟩
  intro s m hs hm i
  let f := seatPoint (e (std i))
  have pick : b.Picking c {i} (b.prune (b.placeFlag f)) := by
    intro o U x l h
    obtain ⟨y,hy,e,k⟩ := z.seat_signal hp (e:=e) (by (suffices q0 : ∀ (capture : Production) (p : Nat.Primes) (e : I → FinEmb capture.K p), Function.Bijective e → Function.Bijective e from (by
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         rename_i qi1 qi2 _ _ qi3 _ _
                                                         let q7 := sceneOf z.p
                                                         let q12 := (Boat.press (boat z t (flotilla z))).k
                                                         let q16 := NF.fin q12 p
                                                         let q22 := Arr (fixed I) q16
                                                         have q44 := fun (q1 : ShelfModel.Stage) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed I) _ (fun i => I)
                                                           (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type I) :); have q42 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) =>
                                                           have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                                           (sceneOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 i).toScenery)
                                                           (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                           StationField) (fixed StationField) _ q12 _ (fun i => (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q11 :); have q40 := (fun (q4 : ShelfModel.Sample → Nat.Primes)
                                                           (q5 : Rep q1 p q4) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q4 q13 q5 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                           FinEmb ρ.1.2.K ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => FinEmb (q2 i).K (q4 i)) q6 q15 :);
                                                           have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q39 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → I → FinEmb (q2 (q19.run i)).K (q4
                                                           (q19.run i))) (q21 : Rep q19.stage e q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q7 _ (fun i => (q2 (q19.run i)).toScenery)
                                                           (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                           (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q2 q3 q19))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q23 :);
                                                           have q25 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((Boat.press (boat z t (flotilla z))).k) _ (fun i => (q2 (q19.run i)).toStationField)
                                                           (@Transfer.Prog.models_empty q19.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q19.run i)) q25 (Rep.reidx q5 q19) :);
                                                           have q27 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.2.K ρ.2) q22 _ e _ q20 q26 q21 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                           Function.Bijective ρ.2) _ _ q27 :); have q38 := (fun (q29 : Reidx q19.stage) (q30 : ∀ (i : ShelfModel.Sample), Function.Bijective (q20 (q29.run i))) =>
                                                           have q31 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q19.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
                                                           (Rep.reidx q3 q19) q29) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q19.run (q29.run i))) q31 (Rep.reidx
                                                           (Rep.reidx q5 q19) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => I → FinEmb ρ.1.2.K ρ.2) (Arr (fixed I) (NF.fin (cfg z).k p)) _ e _ (fun i => q20 (q29.run i)) q32
                                                           (@Rep.reidx _ q22 _ e q20 q21 q29) :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => Function.Bijective ρ.2) _ _ q33 :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 _ _ _
                                                           (q30 q35) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q34 q36) :) :); (Transfer.dischargeProof _ _ _ he _ q28 q38 :) :); (Transfer.discharge _ _ q22 _ _ q18 q39 :) :);
                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q42 :)
                                                         exact Transfer.doneClose _ _ q44); clear p hp e he hc f l; intro capture p e he); exact he) hc i l h
    exact ⟨y,hy,e,k.filter_mono (z.deep_sonar ..)⟩
  have k := b.cruise_note hp hs hm hm (b.note_mask f s) (b.prune_sends ..)
  exact pick.paints k.paints k.source

end Run
end OAI.NumberTheory.EllipticRank.Casting
