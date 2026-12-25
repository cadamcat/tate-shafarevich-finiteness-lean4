-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Waveband

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
variable (z : Run)

abbrev Mask := IPred z.feed.loc

variable [PrismAPI] {p : HPrime}

set_option maxHeartbeats 4000000 in
/-- This cell's place (given p retained). -/
def morse (hp : z.cfg.Has p) (c : z.cfg.Cell p) : z.feed.loc :=
  Transfer.Prog.read ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p
    (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar)) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2))) (fun
    (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p
    (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar)) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2))) => ↥(Scenery.retain (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery))
    (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p
    (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar)) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2))) => DFunLike.coe (Scenery.emb
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
         ρ.2 ∈ ρ.1.2.primes) hpb0.fst.fst))) : ∀ (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar)) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2))), (delta% (delta% (delta% (delta% ρ.1).1).1).2) ∈ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).primes) ρ)) (delta% ρ.2).v) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar)) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar)) => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% ρ.1).1).2))) (Params.chip (cfg z) p) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes }) => (p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2).toStationField p (delta% (delta% (delta% ρ.1).1).2).dial.n (delta% (delta% (delta% ρ.1).1).2).bar) (Params.atlases (cfg z)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => (delta% ρ.2) ∈ (delta% (delta% ρ.1).2).primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) hp) (Params.maps (cfg z))) c) (Input.loc (feed z)) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       let q4 := z.p
       let q5 := sceneOf q4
       have q47 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
       have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4 q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q5 _ (fun i => (q2 i).toScenery)
         (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q5) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i =>
         (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q5) _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i =>
         (q2 i).dial.n) q10 q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q5) _ q8 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 i).bar) q12 q13 :);
         have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q57 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2
         (q16.run i)).toStationField p (q2 (q16.run i)).dial.n (q2 (q16.run i)).bar) (q18 : Rep q16.stage (Params.maps (cfg z)) q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i =>
         Nat.Primes) (@Transfer.Prog.models_empty q16.stage) (@Transfer.tr_std q16.stage Type Nat.Primes) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q5 _ (fun i => (q2 (q16.run i)).toScenery)
         (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q16.stage)
         (@Rep.reidx q1 _ _ _ q2 q3 q16))) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q5) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ ((cfg z).primes) _ (fun i =>
         (q2 (q16.run i)).primes) q21 q23 :); have q55 := (fun (q19 : ShelfModel.Sample → Nat.Primes) (q20 : Rep q16.stage p q19) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ q19 q24 q20 :);
         have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q25 :); have q54 := (fun (q27 : Reidx q16.stage) (q28 : ∀ (i : ShelfModel.Sample), q19 (q27.run i) ∈ (q2 (q16.run (q27.run i))).primes) =>
         have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ (fun i => q2 (q16.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q16) q27) :);
         have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q5 _ (fun i => (q2 (q16.run (q27.run i))).toScenery)
         (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q5) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _
         (fun i => (q2 (q16.run (q27.run i))).toStationField) (@Transfer.Prog.models_empty q27.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q19 (q27.run i)) q33
         (Rep.reidx q20 q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q16.run (q27.run i))).dial.n) q34 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q5) _ q31) :);
         have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q16.run (q27.run i))).bar) q35 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q5) _ q31) :);
         have q37 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ (fun i => q17 (q27.run i)) q36 (@Rep.reidx _ _ _ _ q17 q18 q27) :);
         have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q37 :); have q52 := (fun (q39 : Reidx q27.stage) (q40 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q27.run (q39.run i)) (q19 (q27.run
         (q39.run i))))) (q41 : Rep q39.stage c q40) => have q43 := (fun (q42 : ShelfModel.Sample) => q28 (q39.run q42) :); have q44 := (@Transfer.Prog.models_assumeProof q39.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
         ρ.2 ∈ ρ.1.2.primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
         (fixed Production) Transfer.Prog.empty q4) p) hp (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q27.run (q39.run i)))⟩, q19 (q27.run (q39.run i))⟩) q43 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q16) q27) q39)) (@Rep.reidx _ _ _ p _ (Rep.reidx q20 q27) q39)) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ (fun i => q17 (q27.run (q39.run i))) q44 (@Rep.reidx _ _ _ _ _
         (@Rep.reidx _ _ _ _ q17 q18 q27) q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.2)) (Params.chip (cfg z) p) _ c _ q40 q45 q41 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ q47 _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q16) q27) q39)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame)
         (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q16.run (q27.run (q39.run i))))) (@Transfer.Prog.models_empty q39.stage) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q49 :);
         have q51 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) × Atlas.Chip
         (ρ.2 ρ.1.1.2)) (fun ρ => ↥(Scenery.retain ρ.1.1.1.1.2.toScenery)) (fun ρ => DFunLike.coe (Scenery.emb ρ.1.1.1.1.2.toScenery ρ.1.1.2) ρ.2.v) (Transfer.Prog.push
         ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) (fun
         (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) => Atlas.Chip (ρ.2 ρ.1.1.2)) (Params.chip (cfg z) p)
         (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
         (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) (Params.atlases (cfg z)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun
         (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) => ρ.2 ∈ ρ.1.2.primes) (Settings.Has (cfg z).toSettings p) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) hPrimes
         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4) p) hp) (Params.maps (cfg z))) c) (Input.loc (feed z)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q27.run (q39.run i)))⟩, q19
         (q27.run (q39.run i))⟩, q28 (q39.run i)⟩, q17 (q27.run (q39.run i))⟩, q40 i⟩) q46 q50 :); (Transfer.doneBase q39.stage _ q51 :) :); (Transfer.discharge _ _ (Params.chip (cfg z) p) _ _ q38 q52 :) :);
         (Transfer.dischargeProof _ _ _ hp _ q26 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage Type Nat.Primes) q55 :) :); (Transfer.discharge _ _ (Params.atlases (cfg z)) _ _ q15 q57 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q59 :)
       exact Transfer.doneClose _ _ q61))

variable (hp : z.cfg.Has p)

set_option maxHeartbeats 4000000 in
lemma morse_exists (f : IPred (z.cfg.k.fin p)) :
    ∃ m : z.Mask, ∀ c, c ∈ z.cfg.placeFlag f ↔ z.morse hp c ∈ m := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {p : Nat.Primes} (capture : (p : Nat.Primes) → Atlas P.toStationField p P.dial.n P.bar) (hp : p ∈ P.primes)
     (f : FinEmb P.K p → Prop), let A : Atlas P.toStationField p P.dial.n P.bar := capture p; ∃ (m : (Production.frame P).K.V → Prop), ∀ (c : Atlas.Chip (capture p)), (fun (c : Atlas.Chip (capture p)) => f c.v) c ↔ m (DFunLike.coe
     (Scenery.emb P.toScenery (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, P⟩, p⟩, hp⟩, capture⟩, c⟩)) c.v) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      have q23 := thePanel._proof_3 q5 z.v
      have q24 := piPresent q5 z.v
      have q25 := thePanel._proof_6 q5 z.v
      let q30 := sceneOf q6
      let q32 := fixed Scenery
      let q35 := fixed StationField
      let q38 := (cfg z).toSettings
      let q46 := Params.atlases (cfg z)
      let q47 := Params.maps (cfg z)
      let q61 := GermKit.U.standard Type
      let q75 := (cfg z).k
      let q81 := fixed Prop
      let q90 := Input.loc (feed z)
      let q110 := Params.chip (cfg z) p
      let q114 := Params.placeFlag (cfg z) f
      let q178 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) p
      have q234 := fun (q1 : ShelfModel.Stage) => have q232 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q230 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q228 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
        (String z).val q13) => have q226 := (fun (q15 : Reidx q12.stage) (q16 : ∀ (i : ShelfModel.Sample), q13 (q15.run i) = q13 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q12.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes
        (Playhouse.input q5 z.v)) _ ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q15.run i)) q17 (@Rep.reidx _ _ _ _ q13 q14 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q18 :);
        have q225 := (fun (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q15.run (q20.run i))))) (q13 (q15.run (q20.run i)))) (q22 : @Rep q20.stage (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes
        (Playhouse.input q5 z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)) (fun i => Production.Panel (q2 (q7.run (q12.run (q15.run (q20.run i))))) (q13 (q15.run
        (q20.run i)))) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input q5 z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input q5 z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Playhouse.wire q5 z.v Rack.solo).val)) q23) (fun (_ : Unit) => Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
                                                                                               (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input q5 z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun
        (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input q5 z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q24) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input q5 z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (Playhouse.wire q5 z.v Rack.big).val)) q25)) q21) => have q223 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample), q21 (q26.run i) = q21 (q26.run i)) => have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) q20) q26)) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run i)))))).toScenery) (@Transfer.Prog.models_empty q26.stage) q31 :);
        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run i)))))).toStationField) (@Transfer.Prog.models_empty q26.stage) q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q30) _ q33 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q38.n _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run i)))))).dial.n) q36 q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q30) _ q33 :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ q38.bar _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run i)))))).bar) q39 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q41 :);
        have q221 := (fun (q28 : ShelfModel.Sample → Nat.Primes) (q29 : Rep q26.stage p q28) => have q220 := (fun (q43 : Reidx q26.stage) (q44 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run (q43.run i))))))).toStationField p (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run i))))))).dial.n (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run i))))))).bar) (q45 : Rep q43.stage q47 q44) =>
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run i))))))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) q20) q26) q43) :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run i))))))).toScenery) (@Transfer.Prog.models_empty q43.stage) q49 :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
        (q43.run i))))))).toStationField) (@Transfer.Prog.models_empty q43.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q38.n _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
        (q43.run i))))))).dial.n) q52 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q30) _ q50) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38.bar _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run (q43.run i))))))).bar) q53 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q50) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q46 _ q47 _ q44 q54 q45 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q28 (q43.run i)) q55 (Rep.reidx q29 q43) :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.atlas._proof_1 qi1 (cfg z) p) _ q56 :);
        have q58 := (Transfer.tr_eq _ _ (Params.atlas (cfg z) p) (Params.atlas (cfg z) p) _ _ q57 q57 :); have q219 := (fun (q59 : Reidx q43.stage) (q60 : ∀ (i : ShelfModel.Sample), q44 (q59.run i) (q28 (q43.run (q59.run i))) = q44
        (q59.run i) (q28 (q43.run (q59.run i)))) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q59.stage) (@Transfer.tr_std q59.stage Type Nat.Primes) :);
        have q63 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q15) q20) q26) q43) q59 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run i)))))))) (@Transfer.Prog.models_empty q59.stage) q63 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run i)))))))).toScenery) (@Transfer.Prog.models_empty q59.stage) q65 :);
        have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q30) _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q38.primes _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run (q43.run (q59.run i)))))))).primes) q62 q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ (fun i => q28 (q43.run (q59.run i))) q68 (Rep.reidx (Rep.reidx q29 q43) q59) :);
        have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q69 :); have q218 := (fun (q71 : Reidx q59.stage) (q72 : ∀ (i : ShelfModel.Sample), q28 (q43.run (q59.run (q71.run i))) ∈ (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run (q43.run (q59.run (q71.run i))))))))).primes) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run
        (q71.run i))))))))).toScenery) (@Transfer.Prog.models_empty q71.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q32 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q71.stage)
        (@Rep.reidx _ q4 _ _ _ q63 q71))) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ q75 _ (fun i => (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run i))))))))).toStationField) (@Transfer.Prog.models_empty q71.stage) q74 :); have q77 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q43) q59) q71 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ (fun i => q28 (q43.run (q59.run (q71.run i)))) q76 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q78 :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ (NF.fin q75 p) _ (fun i => FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run i))))))))).K (q28 (q43.run (q59.run (q71.run i)))))
        (@Transfer.Prog.models_empty q71.stage) q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q81 _ (fun i => Prop) q80 (@Transfer.tr_std q71.stage Type Prop) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q82 :); have q216 := (fun (q84 : Reidx q71.stage) (q85 : (i : ShelfModel.Sample) → FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i)))))))))).K (q28 (q43.run (q59.run
        (q71.run (q84.run i))))) → Prop) (q86 : Rep q84.stage f q85) => have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q84.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q63 q71) q84)) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run
        (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i))))))))))) (@Transfer.Prog.models_empty q84.stage) q87 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q88 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q90 _ (fun i => (Production.frame (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i))))))))))).K.V)
        (@Transfer.Prog.models_empty q84.stage) q89 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q81 _ (fun i => Prop) q91 (@Transfer.tr_std q84.stage Type Prop) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q92 :); have q209 := (fun (q94 : NSA.Obj.El (Mask z)) (q95 : Reidx q84.stage) (q96 : (i : ShelfModel.Sample) → (Production.frame (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run
        (q95.run i)))))))))))).K.V → Prop) (q97 : Rep q95.stage q94 q96) => have q98 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run
        (q84.run (q95.run i))))))))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q63 q71) q84) q95) :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).toScenery)
        (@Transfer.Prog.models_empty q95.stage) q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2
        (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).toStationField) (@Transfer.Prog.models_empty q95.stage) q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q28 (q43.run (q59.run (q71.run (q84.run (q95.run i)))))) q102 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ q77 q84) q95) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q38.n _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).dial.n) q103 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q30) _ q100) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38.bar _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).bar) q104
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q100) :); have q106 := (Rep.reidx (@Rep.reidx _ q46 _ q47 _ (@Rep.reidx _ q46 _ q47 _ (@Rep.reidx _ q46 _ q47 q44 q45 q59) q71) q84) q95 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q46 _ q47 _ (fun i => q44 (q59.run (q71.run (q84.run (q95.run i))))) q105 q106 :); have q108 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q107 :); have q207 := (fun (q109 : NSA.Obj.El q110) (q111 : Reidx q95.stage) (q112 : (i : ShelfModel.Sample) → Atlas.Chip (q44 (q59.run (q71.run (q84.run (q95.run (q111.run i))))) (q28
        (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))) (q113 : Rep q111.stage q109 q112) => have q115 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q63 q71) q84) q95) q111 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))))))
        (@Transfer.Prog.models_empty q111.stage) q115 :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q2 (q7.run
        (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).toScenery) (@Transfer.Prog.models_empty q111.stage) q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_1 q30) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run
        (q111.run i)))))))))))).toStationField) (@Transfer.Prog.models_empty q111.stage) q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q28 (q43.run (q59.run (q71.run (q84.run (q95.run
        (q111.run i))))))) q120 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ q77 q84) q95) q111) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q38.n _ (fun i => (q2 (q7.run (q12.run (q15.run
        (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).dial.n) q121 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q30) _ q118) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ q38.bar _ (fun i => (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).bar) q122 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q118) :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q46 _ q47 _ (fun i => q44 (q59.run (q71.run (q84.run (q95.run (q111.run i)))))) q123 (@Rep.reidx _ q46 _ q47 _ q106 q111) :);
        have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q110 _ (fun i => Atlas.Chip (q44 (q59.run (q71.run (q84.run (q95.run
        (q111.run i))))) (q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))) (@Transfer.Prog.models_empty q111.stage) q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q81 _ (fun i => Prop) q126
        (@Transfer.tr_std q111.stage Type Prop) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.placeFlag._proof_1 qi1 (cfg z) p f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q124 (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f q85 q86 q95) q111)) :); have q129 := (@Transfer.Prog.models_push q111.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q110 q81) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q61 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q61 Transfer.Prog.empty q110) q81) q114 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q44 (q59.run (q71.run (q84.run (q95.run (q111.run i))))) (q28 (q43.run (q59.run (q71.run (q84.run
        (q95.run (q111.run i))))))))⟩, Prop⟩) (fun i c => q85 (q95.run (q111.run i)) c.v) q127 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q110 _ q109 _ q112 q129 q113 :);
        have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q110 q81 q114 q109) _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Prop) q81 _ (ieval q114 q109) _ (fun i => q85 (q95.run (q111.run i)) (q112 i).v)
        (@Transfer.Prog.models_empty q111.stage) q131 :); have q133 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))))))) (@Transfer.Prog.models_empty q111.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1
        ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q111.stage) q115)) :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q90 _ (fun i => (Production.frame (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))))))).K.V)
        (@Transfer.Prog.models_empty q111.stage) q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ q81 _ (fun i => Prop) q136 (@Transfer.tr_std q111.stage Type Prop) :); have q138 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q90 q81) _ q94 _ (fun i => q96 (q111.run i)) q137 (@Rep.reidx _ _ _ q94 q96 q97 q111) :); have q192 := (fun (q139 : ShelfModel.Stage) => have q190 := (fun (q140 : ShelfModel.Sample → Production)
        (q141 : Rep q139 q6 q140) => have q142 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ q140 (@Transfer.Prog.models_empty q139) q141 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q142 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q140 i).toScenery) (@Transfer.Prog.models_empty q139) q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q144 :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i => (q140 i).toStationField) (@Transfer.Prog.models_empty q139) q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q38.n _ (fun i => (q140 i).dial.n) q146 (@Transfer.Prog.rep_read q139 _ _ _ _ _ (snapshot._proof_5 q30) _ q144) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38.bar _ (fun i =>
        (q140 i).bar) q147 (@Transfer.Prog.rep_read q139 _ _ _ _ _ (snapshot._proof_6 q30) _ q144) :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q148 :); have q189 := (fun
        (q150 : Reidx q139) (q151 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q140 (q150.run i)).toStationField p (q140 (q150.run i)).dial.n (q140 (q150.run i)).bar) (q152 : Rep q150.stage q47 q151) =>
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q61 _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q150.stage) (@Transfer.tr_std q150.stage Type Nat.Primes) :); have q156 := (Transfer.Prog.models_push _
        (fun ρ => Scenery) q32 _ q30 _ (fun i => (q140 (q150.run i)).toScenery) (@Transfer.Prog.models_empty q150.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q32 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
        (@Transfer.Prog.models_empty q150.stage) (@Rep.reidx q139 q4 _ _ q140 q141 q150))) :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q30) _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset hPrimes) _ q38.primes _ (fun i => (q140 (q150.run i)).primes) q155 q157 :); have q187 := (fun (q153 : ShelfModel.Sample → Nat.Primes) (q154 : Rep q150.stage p q153) => have q159 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) hPrimes _ p _ q153 q158 q154 :); have q160 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q159 :); have q186 := (fun (q161 : Reidx q150.stage) (q162 : ∀ (i : ShelfModel.Sample), q153 (q161.run i) ∈ (q140 (q150.run
        (q161.run i))).primes) => have q163 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q140 (q150.run (q161.run i))) (@Transfer.Prog.models_empty q161.stage) (Rep.reidx (Rep.reidx q141 q150) q161) :);
        have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q32 _ q30 _ (fun i => (q140 (q150.run (q161.run i))).toScenery)
        (@Transfer.Prog.models_empty q161.stage) q164 :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q30) _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => StationField) q35 _ ((cfg z).k) _ (fun i =>
        (q140 (q150.run (q161.run i))).toStationField) (@Transfer.Prog.models_empty q161.stage) q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q153 (q161.run i)) q167
        (Rep.reidx q154 q161) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q38.n _ (fun i => (q140 (q150.run (q161.run i))).dial.n) q168 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q30) _ q165) :);
        have q170 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q38.bar _ (fun i => (q140 (q150.run (q161.run i))).bar) q169 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q30) _ q165) :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q46 _ q47 _ (fun i => q151 (q161.run i)) q170 (@Rep.reidx _ q46 _ q47 q151 q152 q161) :); have q172 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q171 :); have q185 := (fun (q173 : Reidx q161.stage) (q174 : (i : ShelfModel.Sample) → Atlas.Chip (q151 (q161.run (q173.run i)) (q153 (q161.run (q173.run i)))))
        (q175 : Rep q173.stage q109 q174) => have q177 := (fun (q176 : ShelfModel.Sample) => q162 (q173.run q176) :); have q179 := (@Transfer.Prog.models_assumeProof q173.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
        ρ.2 ∈ ρ.1.2.primes) (Settings.Has q38 p) q178 hp (fun i => ⟨⟨PUnit.unit, q140 (q150.run (q161.run (q173.run i)))⟩, q153 (q161.run (q173.run i))⟩) q177 (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q141 q150) q161) q173)) (@Rep.reidx _ _ _ p _ (Rep.reidx q154 q161) q173)) :); have q180 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q46 _ q47 _ (fun i => q151 (q161.run (q173.run i))) q179 (@Rep.reidx _ q46 _ q47 _ (@Rep.reidx _ q46 _ q47 q151 q152 q161) q173) :);
        have q181 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.2)) q110 _ q109 _ q174 q180 q175 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame
        (q140 (q150.run (q161.run (q173.run i))))) (@Transfer.Prog.models_empty q173.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q173.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q141 q150) q161) q173))) :); have q183 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q182 :);
        have q184 := (@Transfer.Prog.fits q173.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) × Atlas.Chip
        (ρ.2 ρ.1.1.2)) (fun ρ => ↥(Scenery.retain ρ.1.1.1.1.2.toScenery)) (fun ρ => DFunLike.coe (Scenery.emb ρ.1.1.1.1.2.toScenery ρ.1.1.2) ρ.2.v) (Transfer.Prog.push
        ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) => Atlas.Chip (ρ.2 ρ.1.1.2)) q110
        (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
        (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q46 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) =>
        ρ.2 ∈ ρ.1.2.primes) (Settings.Has q38 p) q178 hp) q47) q109) q90 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q140 (q150.run (q161.run (q173.run i)))⟩, q153 (q161.run (q173.run i))⟩, q162 (q173.run i)⟩, q151 (q161.run
        (q173.run i))⟩, q174 i⟩) q181 q183 :); (Transfer.doneBase q173.stage _ q184 :) :); (Transfer.discharge _ _ q110 _ _ q172 q185 :) :); (Transfer.dischargeProof _ _ _ hp _ q160 q186 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q150.stage Type Nat.Primes) q187 :) :); (Transfer.discharge _ _ q46 _ _ q149 q189 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 (Type 2) Production) q190 :) :); have q194 := (fun
        (q193 : ShelfModel.Sample) => q72 (q84.run (q95.run (q111.run q193))) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run
        (q71.run (q84.run (q95.run (q111.run i)))))))))))) (@Transfer.Prog.models_empty q111.stage) q115 :); have q196 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ q77 q84) q95) q111 :);
        have q197 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))) q195 q196 :); have q198 := (@Transfer.Prog.models_assumeProof q111.stage
        ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes) (Settings.Has q38 p) q178 hp (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run
        (q111.run i)))))))))))⟩, q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))⟩) q194 q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q46 _ q47 _ (fun i => q44 (q59.run (q71.run (q84.run (q95.run (q111.run i)))))) q198 (@Rep.reidx _ q46 _ q47 _ q106 q111) :);
        have q200 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.2)) q110 _ q109 _ q112 q199 q113 :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q192) _ q200 :);
        have q202 := (@Transfer.Prog.models_push q111.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q90 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q90 q81)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q61 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q61 Transfer.Prog.empty q90) q81) q94) (morse z hp q109) (fun i => ⟨⟨⟨PUnit.unit, (Production.frame (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))))))).K.V⟩, Prop⟩, q96 (q111.run i)⟩) (fun (i : ShelfModel.Sample) => DFunLike.coe (F := FinEmb (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))) ↪ ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run
        (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).toScenery)) (β := fun (x : FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).K (q28 (q43.run
        (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))) => ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).toScenery)) (Scenery.emb (q2 (q7.run
        (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).toScenery (Sigma.mk (β := fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
        (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2))
        (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
        (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))))))) (q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))), q72 (q84.run (q95.run (q111.run i)))⟩ (q44 (q59.run (q71.run
        (q84.run (q95.run (q111.run i))))))) (q112 i)).1.1.2) (q112 i).v) q138 q201 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q90 q81 q94 (morse z hp q109)) _ q202 :); have q204 := (Transfer.Prog.models_push _
        (fun ρ => Prop) q81 _ (ieval q94 (morse z hp q109)) _ (fun (i : ShelfModel.Sample) => q96 (q111.run i) (DFunLike.coe (F := FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run
        (q111.run i)))))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))) ↪ ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run
        (q111.run i)))))))))))).toScenery)) (β := fun (x : FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run (q95.run
        (q111.run i)))))))) => ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).toScenery)) (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
        (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i)))))))))))).toScenery (Sigma.mk (β := fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
        (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2))
        (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
        (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))))))))) (q28 (q43.run (q59.run (q71.run (q84.run (q95.run (q111.run i))))))), q72 (q84.run (q95.run (q111.run i)))⟩ (q44 (q59.run (q71.run
        (q84.run (q95.run (q111.run i))))))) (q112 i)).1.1.2) (q112 i).v)) (@Transfer.Prog.models_empty q111.stage) q203 :); have q205 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q204 :); (Transfer.tr_iff (q109 ∈ q114)
        (morse z hp q109 ∈ q94) _ _ q133 q205 :) :); (Transfer.tr_all q110 _ (fun c => c ∈ q114 ↔ morse z hp c ∈ q94) (fun (i : ShelfModel.Sample) (c : Atlas.Chip (k₀ := (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run
        (q71.run (q84.run (q95.run i))))))))))).toStationField) (p := q28 (q43.run (q59.run (q71.run (q84.run (q95.run i)))))) (q44 (q59.run (q71.run (q84.run (q95.run i)))) (q28 (q43.run (q59.run (q71.run (q84.run (q95.run i)))))))) => q85
        (q95.run i) c.v ↔ q96 i (DFunLike.coe (F := FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run
        (q95.run i)))))) ↪ ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).toScenery)) (β := fun (x : FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run
        (q59.run (q71.run (q84.run (q95.run i))))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run (q95.run i))))))) => ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run
        (q95.run i))))))))))).toScenery)) (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i))))))))))).toScenery (Sigma.mk (β := fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
        (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2))
        (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
        (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run (q95.run i)))))))))))) (q28 (q43.run (q59.run (q71.run (q84.run (q95.run i)))))), q72 (q84.run (q95.run i))⟩ (q44 (q59.run (q71.run (q84.run
        (q95.run i)))))) c).1.1.2) c.v)) q108 q207 :) :); have q210 := (Transfer.tr_ex (Mask z) _ (fun m => ∀ (c : NSA.Obj.El q110), c ∈ q114 ↔ morse z hp c ∈ m) (fun (i : ShelfModel.Sample) (m : (Production.frame (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i))))))))))).K.V → Prop) => ∀ (c : Atlas.Chip (k₀ := (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i)))))))))).toStationField)
        (p := q28 (q43.run (q59.run (q71.run (q84.run i))))) (q44 (q59.run (q71.run (q84.run i))) (q28 (q43.run (q59.run (q71.run (q84.run i))))))), q85 i c.v ↔ m (DFunLike.coe (F := FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run
        (q43.run (q59.run (q71.run (q84.run i)))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run i))))) ↪ ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i)))))))))).toScenery))
        (β := fun (x : FinEmb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i)))))))))).K (q28 (q43.run (q59.run (q71.run (q84.run i)))))) => ↥(Scenery.retain (q2 (q7.run (q12.run (q15.run (q20.run
        (q26.run (q43.run (q59.run (q71.run (q84.run i)))))))))).toScenery)) (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i)))))))))).toScenery (Sigma.mk (β := fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
        (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2))
        (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
        (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q7.run (q12.run
        (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run i))))))))))) (q28 (q43.run (q59.run (q71.run (q84.run i))))), q72 (q84.run i)⟩ (q44 (q59.run (q71.run (q84.run i))))) c).1.1.2) c.v)) q93 q209 :);
        have q214 : (∀ (q211 : ShelfModel.Sample), let A : Atlas (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run q211)))))))))).toStationField (q28 (q43.run (q59.run (q71.run (q84.run q211))))) (q2
                                                     (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run q211)))))))))).dial.n (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run
                                                     (q84.run q211)))))))))).bar := q44 (q59.run (q71.run (q84.run q211))) (q28 (q43.run (q59.run (q71.run (q84.run q211))))); ∃ (m : (Production.frame (q2 (q7.run (q12.run (q15.run (q20.run
          (q26.run (q43.run (q59.run (q71.run (q84.run q211))))))))))).K.V → Prop), ∀ (c : Atlas.Chip (q44 (q59.run (q71.run (q84.run q211))) (q28 (q43.run (q59.run (q71.run (q84.run q211))))))), (fun (c : Atlas.Chip (q44 (q59.run (q71.run
          (q84.run q211))) (q28 (q43.run (q59.run (q71.run (q84.run q211))))))) => q85 q211 c.v) c ↔ m (DFunLike.coe (Scenery.emb (q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run q211)))))))))).toScenery
          (morse._proof_1 ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q15.run (q20.run (q26.run (q43.run (q59.run (q71.run (q84.run q211)))))))))⟩, q28 (q43.run (q59.run (q71.run (q84.run q211))))⟩, q72 (q84.run q211)⟩, q44 (q59.run (q71.run
          (q84.run q211)))⟩, c⟩)) c.v)) := (fun (q211 : ShelfModel.Sample) => let q212 := (q26.run (q43.run (q59.run (q71.run (q84.run q211)))) :); (q0 _ (q13 (q15.run (q20.run q212))) (q21 q212) (q44 (q59.run (q71.run (q84.run q211))))
        (q72 (q84.run q211)) (q85 q211) :) :); (Transfer.doneBase q84.stage _ (Transfer.finish _ _ q210 q214) :) :); (Transfer.discharge _ _ (IPred (NF.fin q75 p)) _ _ q83 q216 :) :); (Transfer.dischargeProof _ _ _ hp _ q70 q218 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q58 q219 :) :); (Transfer.discharge _ _ q46 _ _ q42 q220 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type Nat.Primes) q221 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q223 :) :); (Transfer.discharge _ _ _ _ _ q19 q225 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q13 q13 q14 q14) q226 :) :); (Transfer.discharge _ _ (Input.shapes
        (Playhouse.input q5 z.v)) _ _ q11 q228 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q230 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q232 :)
      exact Transfer.doneClose _ _ q234); clear p hp morse_exists f; intro P S F p capture hp f A)
  refine ⟨fun i => ∃ v, f v ∧ P.emb hp v = i, fun c => ?_⟩
  refine ⟨fun h => ⟨_,h,rfl⟩, ?_⟩
  rintro ⟨v,h,e⟩
  exact (P.emb hp).injective e ▸ h

variable {R U : z.feed.sig.Wire}

abbrev blind (u : z.Horn U) (m : z.Mask) := z.feed.blind u m

set_option maxHeartbeats 4000000 in
lemma wave_mask {x : z.Pool R} (D : z.specimen p x)
    {r : z.Horn R} {u : z.Horn U} {g : z.Via R U}
    {m : z.Mask} {a : z.Call r} (e : z.Relay g a (z.blind u m))
    (s : z.Sees D a) (h : z.morse hp (z.cell D) ∈ m)
    (f : z.Wand U) :
    z.wave D (f.comp g) ∈ₗ z.cfg.sea := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {p : Nat.Primes} (capture : (p : Nat.Primes) → Atlas P.toStationField p P.dial.n P.bar) (hp : p ∈ P.primes) (capture_1 capture_2 : Shape
     (Production.frame P).g) {r : Voice capture_1} {u : Voice capture_2} {g : Shape.Hom capture_1 capture_2} {a : Frame.Cmd (Production.frame P) r} {m : (Production.frame P).K.V → Prop}, Production.Relay P g a (Frame.blind
     (Production.frame P) u m) → ∀ {x : Bundle (Production.frame P).C capture_1} (D : Production.Trial P (capture p) x (Production.Panel.Seats F)), Production.Trial.Sees D a → m (DFunLike.coe (Scenery.emb P.toScenery (morse._proof_1
     ⟨⟨⟨⟨⟨PUnit.unit, P⟩, p⟩, hp⟩, capture⟩, D.c⟩)) D.c.v) → ∀ (f : Shape.Hom capture_2 S), let A := capture p; Atlas.landHas (Atlas.sea (capture p) P.L) (Production.Panel.wave F D (f ∘ₗ g)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q9 := (Playhouse.showing q5 z.v).p
      let q12 := fixed Frame
      let q18 := Input.shapes (Playhouse.input q5 z.v)
      let q27 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6
      let q28 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v z.r).val)
      have q29 := thePanel._proof_3 q5 z.v
      have q30 := piPresent q5 z.v
      have q31 := thePanel._proof_6 q5 z.v
      let q36 := sceneOf q6
      let q38 := fixed Scenery
      let q41 := fixed StationField
      let q44 := (cfg z).toSettings
      let q52 := Params.atlases (cfg z)
      let q53 := Params.maps (cfg z)
      let q83 := Input.shapes (feed z)
      let q127 := Input.loc (feed z)
      have q180 := specimen._proof_1 z
      have q181 := specimen._proof_4 z
      have q182 := specimen._proof_5 z
      let q183 := @thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ =>
        Production.soloPanel ρ.2) q27 (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.solo).val)) q180) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) q27 (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q181)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.big).val)) q182)
      let q189 := specimen z p x
      let q204 := cell z D
      have q205 := @ieval._proof_1 q127 (fixed Prop) m (morse z hp q204)
      let q252 := Params.chip (cfg z) p
      let q255 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes q27 p
      have q269 := fun (q215 : ShelfModel.Stage) => have q267 := (fun (q216 : ShelfModel.Sample → Production) (q217 : Rep q215 q6 q216) => have q218 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ q216
        (@Transfer.Prog.models_empty q215) q217 :); have q219 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q38 _ q36 _ (fun i => (q216 i).toScenery)
        (@Transfer.Prog.models_empty q215) q219 :); have q221 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q36) _ q220 :); have q222 := (Transfer.Prog.models_push _ (fun ρ => StationField) q41 _ ((cfg z).k) _ (fun i =>
        (q216 i).toStationField) (@Transfer.Prog.models_empty q215) q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44.n _ (fun i => (q216 i).dial.n) q222 (@Transfer.Prog.rep_read q215 _ _ _ _ _
        (snapshot._proof_5 q36) _ q220) :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44.bar _ (fun i => (q216 i).bar) q223 (@Transfer.Prog.rep_read q215 _ _ _ _ _ (snapshot._proof_6 q36) _ q220) :);
        have q225 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q224 :); have q266 := (fun (q226 : Reidx q215) (q227 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q216
        (q226.run i)).toStationField p (q216 (q226.run i)).dial.n (q216 (q226.run i)).bar) (q228 : Rep q226.stage q53 q227) => have q231 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i =>
        Nat.Primes) (@Transfer.Prog.models_empty q226.stage) (@Transfer.tr_std q226.stage Type Nat.Primes) :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q38 _ q36 _ (fun i => (q216 (q226.run i)).toScenery)
        (@Transfer.Prog.models_empty q226.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q38 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q226.stage)
        (@Rep.reidx q215 q4 _ _ q216 q217 q226))) :); have q233 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q36) _ q232 :); have q234 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset hPrimes) _ q44.primes _
        (fun i => (q216 (q226.run i)).primes) q231 q233 :); have q264 := (fun (q229 : ShelfModel.Sample → Nat.Primes) (q230 : Rep q226.stage p q229) => have q235 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2) hPrimes _ p _ q229 q234 q230 :); have q236 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q235 :); have q263 := (fun (q237 : Reidx q226.stage) (q238 : ∀ (i : ShelfModel.Sample), q229 (q237.run i) ∈ (q216 (q226.run
        (q237.run i))).primes) => have q239 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q216 (q226.run (q237.run i))) (@Transfer.Prog.models_empty q237.stage) (Rep.reidx (Rep.reidx q217 q226) q237) :);
        have q240 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q38 _ q36 _ (fun i => (q216 (q226.run (q237.run i))).toScenery)
        (@Transfer.Prog.models_empty q237.stage) q240 :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q36) _ q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => StationField) q41 _ ((cfg z).k) _ (fun i =>
        (q216 (q226.run (q237.run i))).toStationField) (@Transfer.Prog.models_empty q237.stage) q242 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q229 (q237.run i)) q243
        (Rep.reidx q230 q237) :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44.n _ (fun i => (q216 (q226.run (q237.run i))).dial.n) q244 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q36) _ q241) :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44.bar _ (fun i => (q216 (q226.run (q237.run i))).bar) q245 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q36) _ q241) :);
        have q247 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ (fun i => q227 (q237.run i)) q246 (@Rep.reidx _ q52 _ q53 q227 q228 q237) :); have q248 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q247 :); have q262 := (fun (q249 : Reidx q237.stage) (q250 : (i : ShelfModel.Sample) → Atlas.Chip (q227 (q237.run (q249.run i)) (q229 (q237.run (q249.run i)))))
        (q251 : Rep q249.stage q204 q250) => have q254 := (fun (q253 : ShelfModel.Sample) => q238 (q249.run q253) :); have q256 := (@Transfer.Prog.models_assumeProof q249.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
        ρ.2 ∈ ρ.1.2.primes) (Settings.Has q44 p) q255 hp (fun i => ⟨⟨PUnit.unit, q216 (q226.run (q237.run (q249.run i)))⟩, q229 (q237.run (q249.run i))⟩) q254 (@Transfer.Prog.models_push _ _ _ _ q27 p _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q217 q226) q237) q249)) (@Rep.reidx _ _ _ p _ (Rep.reidx q230 q237) q249)) :); have q257 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q52 _ q53 _ (fun i => q227 (q237.run (q249.run i))) q256 (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 q227 q228 q237) q249) :);
        have q258 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.2)) q252 _ q204 _ q250 q257 q251 :); have q259 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q216
        (q226.run (q237.run (q249.run i))))) (@Transfer.Prog.models_empty q249.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _
        (@Transfer.Prog.models_empty q249.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q217 q226) q237) q249))) :); have q260 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q259 :);
        have q261 := (@Transfer.Prog.fits q249.stage ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) × Atlas.Chip
        (ρ.2 ρ.1.1.2)) (fun ρ => ↥(Scenery.retain ρ.1.1.1.1.2.toScenery)) (fun ρ => DFunLike.coe (Scenery.emb ρ.1.1.1.1.2.toScenery ρ.1.1.2) ρ.2.v) (Transfer.Prog.push
        ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) (fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) => Atlas.Chip (ρ.2 ρ.1.1.2)) q252
        (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
        (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q52 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) =>
        ρ.2 ∈ ρ.1.2.primes) (Settings.Has q44 p) q255 hp) q53) q204) q127 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q216 (q226.run (q237.run (q249.run i)))⟩, q229 (q237.run (q249.run i))⟩, q238 (q249.run i)⟩, q227 (q237.run
        (q249.run i))⟩, q250 i⟩) q258 q260 :); (Transfer.doneBase q249.stage _ q261 :) :); (Transfer.discharge _ _ q252 _ _ q248 q262 :) :); (Transfer.dischargeProof _ _ _ hp _ q236 q263 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q226.stage Type Nat.Primes) q264 :) :); (Transfer.discharge _ _ q52 _ _ q225 q266 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q215 (Type 2) Production) q267 :)
      let q308 := q44.L
      have q327 := @wave._proof_6 qi1 z R x p D (Knobs.Arr.comp f g)
      have q328 := wave._proof_1 z
      have q329 := wave._proof_4 z
      have q330 := wave._proof_5 z
      have q336 := @Input.knobs._proof_3 (feed z) R U (String z) f g
      have q385 := fun (q1 : ShelfModel.Stage) => have q383 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q381 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q9) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q11 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :); have q380 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q15.run i)))).g) (q17 : Rep q15.stage
        (String z).val q16) => have q378 := (fun (q19 : Reidx q15.stage) (q20 : ∀ (i : ShelfModel.Sample), q16 (q19.run i) = q16 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q18 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q16 (q19.run i)) q21 (@Rep.reidx _ q18 _ _ q16 q17 q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q22 :); have q377 := (fun
        (q24 : Reidx q19.stage) (q25 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q15.run (q19.run (q24.run i))))) (q16 (q19.run (q24.run i)))) (q26 : @Rep q24.stage q28 (fun i => Production.Panel (q2 (q7.run (q15.run (q19.run
        (q24.run i))))) (q16 (q19.run (q24.run i)))) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ =>
        Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) q27 (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.solo).val)) q29) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) q27 (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q30)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.big).val)) q31)) q25) => have q375 := (fun (q32 : Reidx q24.stage)
        (q33 : ∀ (i : ShelfModel.Sample), q25 (q32.run i) = q25 (q32.run i)) => have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
        (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) q24) q32)) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q38 _ q36 _ (fun i =>
        (q2 (q7.run (q15.run (q19.run (q24.run (q32.run i)))))).toScenery) (@Transfer.Prog.models_empty q32.stage) q37 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q36) _ q39 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) q41 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run i)))))).toStationField) (@Transfer.Prog.models_empty q32.stage) q40 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q36) _ q39 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44.n _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run
        (q32.run i)))))).dial.n) q42 q43 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q36) _ q39 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44.bar _ (fun i => (q2 (q7.run (q15.run (q19.run
        (q24.run (q32.run i)))))).bar) q45 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q373 := (fun (q34 : ShelfModel.Sample → Nat.Primes)
        (q35 : Rep q32.stage p q34) => have q372 := (fun (q49 : Reidx q32.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run i))))))).toStationField p (q2 (q7.run
        (q15.run (q19.run (q24.run (q32.run (q49.run i))))))).dial.n (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run i))))))).bar) (q51 : Rep q49.stage q53 q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q6 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run i))))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q15) q19) q24) q32) q49) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q38 _ q36 _ (fun i => (q2 (q7.run (q15.run
        (q19.run (q24.run (q32.run (q49.run i))))))).toScenery) (@Transfer.Prog.models_empty q49.stage) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q36) _ q56 :); have q58 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q41 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run i))))))).toStationField) (@Transfer.Prog.models_empty q49.stage) q57 :); have q59 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q44.n _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run i))))))).dial.n) q58 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q36) _ q56) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44.bar _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run i))))))).bar) q59 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q36) _ q56) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ q50 q60 q51 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q49.run i)) q61
        (Rep.reidx q35 q49) :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.atlas._proof_1 qi1 (cfg z) p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (Params.atlas (cfg z) p) (Params.atlas (cfg z) p) _ _ q63 q63 :);
        have q171 := (Rep.reidx (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q16 q17 q19) q24) q32) q49 :); have q371 := (fun (q65 : Reidx q49.stage) (q66 : ∀ (i : ShelfModel.Sample), q50 (q65.run i) (q34 (q49.run
        (q65.run i))) = q50 (q65.run i) (q34 (q49.run (q65.run i)))) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ hPrimes _ (fun i => Nat.Primes) (@Transfer.Prog.models_empty q65.stage)
        (@Transfer.tr_std q65.stage Type Nat.Primes) :); have q68 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) q24) q32) q49) q65 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run i)))))))) (@Transfer.Prog.models_empty q65.stage) q68 :);
        have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q38 _ q36 _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run
        (q65.run i)))))))).toScenery) (@Transfer.Prog.models_empty q65.stage) q70 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_7 q36) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset hPrimes) _ q44.primes _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run i)))))))).primes) q67 q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) hPrimes _ p _ (fun i => q34
        (q49.run (q65.run i))) q73 (Rep.reidx (Rep.reidx q35 q49) q65) :); have q75 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q74 :); have q370 := (fun (q76 : Reidx q65.stage) (q77 : ∀ (i : ShelfModel.Sample), q34 (q49.run
        (q65.run (q76.run i))) ∈ (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run i))))))))).primes) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2
        (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run i)))))))))) (@Transfer.Prog.models_empty q76.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ q68 q76))) :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q78 :); have q176 := (Rep.reidx (@Rep.reidx _ q28 _ _ _
        (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ q25 q26 q32) q49) q65) q76 :); have q369 := (fun (q80 : Reidx q76.stage) (q81 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run
        (q65.run (q76.run (q80.run i))))))))))).g) (q82 : Rep q80.stage R.val q81) => have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _
        (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q68 q76) q80)) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run
        (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run i))))))))))) (@Transfer.Prog.models_empty q80.stage) q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q85 :); have q172 := (Rep.reidx
        (Rep.reidx (Rep.reidx q171 q65) q76) q80 :); have q368 := (fun (q87 : Reidx q80.stage) (q88 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run
        (q87.run i)))))))))))).g) (q89 : Rep q87.stage U.val q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run
        (q87.run i))))))))))) (@Transfer.Prog.models_empty q87.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q68 q76) q80) q87) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run i))))))))))))
        (@Transfer.Prog.models_empty q87.stage) q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ R.val _ (fun i => q81 (q87.run i)) q92 (@Rep.reidx _ q83 _ R.val q81 q82 q87) :);
        have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q93 :); have q164 := (Rep.reidx (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 q50 q51 q65) q76) q80) q87 :); have q367 := (fun
        (q95 : Reidx q87.stage) (q96 : (i : ShelfModel.Sample) → Voice (q81 (q87.run (q95.run i)))) (q97 : Rep q95.stage r q96) => have q98 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q68 q76) q80) q87) q95 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run i)))))))))))) (@Transfer.Prog.models_empty q95.stage) q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _
        (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run i))))))))))))) (@Transfer.Prog.models_empty q95.stage) q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ U.val _ (fun i => q88 (q95.run i)) q101 (@Rep.reidx _ q83 _ U.val q88 q89 q95) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q102 :);
        have q159 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q35 q49) q65) q76) q80) q87) q95 :); have q177 := (Rep.reidx (Rep.reidx (Rep.reidx q176 q80) q87) q95 :);
        have q366 := (fun (q104 : Reidx q95.stage) (q105 : (i : ShelfModel.Sample) → Voice (q88 (q95.run (q104.run i)))) (q106 : Rep q104.stage u q105) => have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _
        (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run i)))))))))))))) (@Transfer.Prog.models_empty q104.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q12 (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q104.stage) (@Rep.reidx _ q4 _ _ _ q98 q104))) :);
        have q108 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run i)))) q107 (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _
        (@Rep.reidx _ q83 _ R.val q81 q82 q87) q95) q104) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q83 _ U.val _ (fun i => q88 (q95.run (q104.run i))) q108 (@Rep.reidx _ q83 _ U.val _
        (@Rep.reidx _ q83 _ U.val q88 q89 q95) q104) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q109 :); have q173 := (Rep.reidx (Rep.reidx (Rep.reidx q172 q87) q95) q104 :); have q364 := (fun
        (q111 : Reidx q104.stage) (q112 : (i : ShelfModel.Sample) → Shape.Hom (q81 (q87.run (q95.run (q104.run (q111.run i))))) (q88 (q95.run (q104.run (q111.run i))))) (q113 : Rep q111.stage g q112) =>
        have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q111.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q98 q104) q111)) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run
        (q80.run (q87.run (q95.run (q104.run (q111.run i))))))))))))))) (@Transfer.Prog.models_empty q111.stage) q114 :); have q116 := (Rep.reidx (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _
        (@Rep.reidx _ q83 _ R.val q81 q82 q87) q95) q104) q111 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run (q111.run i))))) q115 q116 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) R) _ r _ (fun i => q96 (q104.run (q111.run i))) q117 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q96 q97 q104) q111) :);
        have q119 := (Transfer.Prog.rep_readType _ (fun ρ => Frame.Cmd ρ.1.1.2 ρ.2) _ _ q118 :); have q165 := (Rep.reidx (Rep.reidx (Rep.reidx q164 q95) q104) q111 :); have q363 := (fun (q120 : Reidx q111.stage)
        (q121 : (i : ShelfModel.Sample) → Frame.Cmd (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run i)))))))))))))))) (q96 (q104.run
        (q111.run (q120.run i))))) (q122 : Rep q120.stage a q121) => have q123 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run
        (q87.run (q95.run (q104.run (q111.run (q120.run i))))))))))))))) (@Transfer.Prog.models_empty q120.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q98 q104) q111) q120) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run
        (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run i)))))))))))))))) (@Transfer.Prog.models_empty q120.stage) q124 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.K.V) _ _ q125 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q127 _ (fun i => (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run
        (q87.run (q95.run (q104.run (q111.run (q120.run i)))))))))))))))).K.V) (@Transfer.Prog.models_empty q120.stage) q126 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
        Prop) q128 (@Transfer.tr_std q120.stage Type Prop) :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q129 :); have q137 := (Rep.reidx (@Rep.reidx _ q83 _ U.val _ (@Rep.reidx _ q83 _ U.val _
        (@Rep.reidx _ q83 _ U.val q88 q89 q95) q104) q111) q120 :); have q160 := (Rep.reidx (Rep.reidx (Rep.reidx q159 q104) q111) q120 :); have q178 := (Rep.reidx (Rep.reidx (Rep.reidx q177 q104) q111) q120 :); have q362 := (fun
        (q131 : Reidx q120.stage) (q132 : (i : ShelfModel.Sample) → (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run i))))))))))))))))).K.V → Prop) (q133 : Rep q131.stage m q132) => have q134 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q98 q104) q111) q120) q131 :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run i)))))))))))))))) (@Transfer.Prog.models_empty q131.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run (q111.run
        (q120.run (q131.run i))))))) q135 (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _ q116 q120) q131) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q83 _ U.val _ (fun i => q88
        (q95.run (q104.run (q111.run (q120.run (q131.run i)))))) q136 (Rep.reidx q137 q131) :); have q139 := (Rep.reidx (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r q96 q97 q104) q111) q120) q131 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2) (Horn z R) _ r _ (fun i => q96 (q104.run (q111.run (q120.run (q131.run i))))) q138 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.2)
        (Horn z U) _ u _ (fun i => q105 (q111.run (q120.run (q131.run i)))) q140 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q105 q106 q111) q120) q131) :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R U) _ g _ (fun i => q112 (q120.run (q131.run i))) q141 (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g q112 q113 q120) q131) :); have q143 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z r) _ a _ (fun i => q121 (q131.run i)) q142 (@Rep.reidx _ _ _ a q121 q122 q131) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run i))))))))))))))))) (@Transfer.Prog.models_empty q131.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q12 (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q131.stage) q134)) :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q83 _ U.val _ (fun i => q88 (q95.run (q104.run (q111.run (q120.run (q131.run i)))))) q144 (Rep.reidx q137 q131) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.2) (Input.Voices (feed z) U) _ u _
        (fun i => q105 (q111.run (q120.run (q131.run i)))) q145 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q105 q106 q111) q120) q131) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.K.V → Prop)
        (IPred q127) _ m _ q132 q146 q133 :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.blind._proof_1 (feed z) U u m) _ q147 :); have q149 := (@Transfer.Prog.models_push q131.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) × Frame.Cmd
        (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.2) ρ.1.1.2) (Call z u) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.2) ρ.1.1.2) (Call z r) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) × Voice ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R U)
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Voice ρ.1.2) (fun ρ => Voice ρ.1.2) (Horn z U) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Voice ρ.1.2) (Horn z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q83 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q83 q27 R.val) U.val) r) u) g) a) (blind z u m) (fun i =>
        ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run i)))))))))))))))⟩, q81 (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run i))))))⟩, q88 (q95.run (q104.run (q111.run (q120.run (q131.run i)))))⟩, q96 (q104.run (q111.run (q120.run (q131.run i))))⟩, q105 (q111.run (q120.run (q131.run i)))⟩, q112 (q120.run (q131.run i))⟩, q121 (q131.run i)⟩)
        (fun i => Frame.blind (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run i))))))))))))))))) (q105 (q111.run (q120.run
        (q131.run i)))) (q132 i)) q143 q148 :); have q150 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Relay ρ.1.1.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q149 :); have q174 := (Rep.reidx (Rep.reidx (Rep.reidx q173 q111) q120) q131 :);
        have q361 := (fun (q151 : Reidx q131.stage) (q152 : ∀ (i : ShelfModel.Sample), Production.Relay (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run i))))))))))))))))) (q112 (q120.run (q131.run (q151.run i)))) (q121 (q131.run (q151.run i))) (Frame.blind (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run
        (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run i)))))))))))))))))) (q105 (q111.run (q120.run (q131.run (q151.run i))))) (q132 (q151.run i)))) => have q153 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _
        ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run i))))))))))))))))))
        (@Transfer.Prog.models_empty q151.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12 (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q151.stage)
        (@Rep.reidx _ q4 _ _ _ q134 q151))) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run i)))))))) q153
        (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _ q116 q120) q131) q151) :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q154 :); have q166 := (Rep.reidx (Rep.reidx
        (Rep.reidx q165 q120) q131) q151 :); have q360 := (fun (q156 : Reidx q151.stage) (q157 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run i))))))))))))))))))).C (q81 (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run i)))))))))) (q158 : Rep q156.stage x q157) =>
        have q161 := (Rep.reidx (Rep.reidx (Rep.reidx q160 q131) q151) q156 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run
        (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run i)))))))))))))))))) (@Transfer.Prog.models_empty q156.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q134 q151) q156) :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run i))))))))))))) q162 q161 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q52 _ q53 _ (fun i => q50 (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run i)))))))))))) q163 (Rep.reidx q166 q156) :); have q168 := (Rep.reidx (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _
        (@Rep.reidx _ q83 _ R.val _ q116 q120) q131) q151) q156 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run (q156.run i))))))))) q167 q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z R) _ x _ q157 q169 q158 :); have q175 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run i)))))))))))))))) q170 (Rep.reidx (Rep.reidx q174 q151) q156) :); have q179 := (Rep.reidx (Rep.reidx (Rep.reidx q178 q131) q151) q156 :); have q184 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Panel ρ.1.1.1.1.1.2 ρ.2) q28 _ q183 _ (fun i => q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run i)))))))))))))) q175 q179 :);
        have q185 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2 (Production.Panel.Seats ρ.2)) _ _ q184 :); have q343 := (Rep.reidx (@Rep.reidx _ _ _ g _ (@Rep.reidx _ _ _ g _
        (@Rep.reidx _ _ _ g q112 q113 q120) q131) q151) q156 :); have q359 := (fun (q186 : Reidx q156.stage) (q187 : (i : ShelfModel.Sample) → Production.Trial (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run
        (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i))))))))))))))))))) (q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run
        (q186.run i)))))))))))) (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i))))))))))))))) (q157 (q186.run i)) (Production.Panel.Seats (q25 (q32.run
        (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i))))))))))))))))) (q188 : Rep q186.stage D q187) => have q190 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i)))))))))))))))))))
        (@Transfer.Prog.models_empty q186.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q134 q151) q156) q186) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34
        (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i)))))))))))))) q190 (@Rep.reidx _ _ _ p _ q161 q186) :); have q192 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q52 _ q53 _ (fun i => q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run
        (q186.run i))))))))))))) q191 (@Rep.reidx _ q52 _ q53 _ (Rep.reidx q166 q156) q186) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run
        (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i)))))))))) q192 (@Rep.reidx _ q83 _ R.val _ q168 q186) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z R) _ x _
        (fun i => q157 (q186.run i)) q193 (@Rep.reidx _ _ _ x q157 q158 q186) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run
        (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run i))))))))))))))))) q194 (@Rep.reidx _ q18 _ _ _ (Rep.reidx (Rep.reidx q174 q151) q156) q186) :);
        have q196 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.2) q28 _ q183 _ (fun i => q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run i))))))))))))))) q195 (@Rep.reidx _ q28 _ _ _ q179 q186) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Voice ρ.1.1.1.2) (Horn z R) _ r _ (fun i => q96 (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run i)))))))) q196 (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ (@Rep.reidx _ _ _ r _ q139 q151) q156) q186) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.1.2
        (ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.1.2 (Production.Panel.Seats ρ.1.2)) q189 _ D _ q187 q197 q188 :); have q199 := (Rep.reidx (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q121 q122 q131) q151) q156) q186 :);
        have q200 := (Transfer.Prog.models_push _ (fun ρ => Frame.Cmd (Production.frame ρ.1.1.1.1.1.1.1.1.2) ρ.1.2) (Call z r) _ a _ (fun i => q121 (q131.run (q151.run (q156.run (q186.run i))))) q198 q199 :);
        have q201 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Trial.Sees ρ.1.2 ρ.2) _ _ q200 :); have q358 := (fun (q202 : Reidx q186.stage) (q203 : ∀ (i : ShelfModel.Sample), Production.Trial.Sees (q187 (q202.run i)) (q121
        (q131.run (q151.run (q156.run (q186.run (q202.run i))))))) => have q206 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q134 q151) q156) q186) q202 :); have q207 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i)))))))))))))))))))) (@Transfer.Prog.models_empty q202.stage) q206 :); have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q207 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _
        ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i))))))))))))))))))))) (@Transfer.Prog.models_empty q202.stage) q208 :); have q210 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K.V) _ _ q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q127 _ (fun i => (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run
        (q186.run (q202.run i))))))))))))))))))))).K.V) (@Transfer.Prog.models_empty q202.stage) q210 :); have q212 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q211
        (@Transfer.tr_std q202.stage Type Prop) :); have q213 := (Rep.reidx (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m _ (@Rep.reidx _ _ _ m q132 q133 q151) q156) q186) q202 :); have q214 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q127 (fixed Prop)) _ m _ (fun i => q132 (q151.run (q156.run (q186.run (q202.run i))))) q212 q213 :); have q272 := (fun (q270 : ShelfModel.Sample) => q77 (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run (q156.run (q186.run (q202.run q270))))))))))) :); have q273 := (@Transfer.Prog.models_assumeProof q202.stage ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => ρ.2 ∈ ρ.1.2.primes)
        (Settings.Has q44 p) q255 hp (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i)))))))))))))))))))⟩, q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))⟩) q272
        (@Transfer.Prog.models_push _ _ _ _ q27 p _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q202.stage) q206) (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ q161 q186) q202)) :);
        have q274 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q52 _ q53 _ (fun i => q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))) q273 (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 _ (Rep.reidx q166 q156) q186) q202) :); have q275 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i)))))))))))))))))))) (@Transfer.Prog.models_empty q202.stage) q206 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run
        (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))) q275 (Rep.reidx (@Rep.reidx _ _ _ p _ q161 q186) q202) :); have q277 := (Rep.reidx (@Rep.reidx _ q52 _ q53 _
        (Rep.reidx q166 q156) q186) q202 :); have q278 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q52 _ q53 _ (fun i => q50 (q65.run (q76.run (q80.run (q87.run (q95.run
        (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))) q276 q277 :); have q279 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q83 _ R.val _ (fun i => q81
        (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))) q278 (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _ q168 q186) q202) :);
        have q280 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z R) _ x _ (fun i => q157 (q186.run (q202.run i))) q279 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q157 q158 q186) q202) :);
        have q281 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
        (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))) q280 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (Rep.reidx (Rep.reidx q174 q151) q156) q186) q202) :); have q282 := (Transfer.Prog.models_push _
        (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.2) q28 _ q183 _ (fun i => q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i)))))))))))))))) q281 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ q179 q186) q202) :); have q283 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2
        (Production.Panel.Seats ρ.2)) q189 _ D _ (fun i => q187 (q202.run i)) q282 (@Rep.reidx _ q189 _ D q187 q188 q202) :); have q284 := (Transfer.Prog.rep_read _ _ _ _ _ (@cell._proof_1 qi1 z R p x D) _ q283 :);
        have q285 := (@Transfer.Prog.models_push q202.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) × ((p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar)) (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.2)) q252 (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ ρ.1.2.primes }) =>
        (p : Nat.Primes) → Atlas ρ.1.1.2.toStationField p ρ.1.1.2.dial.n ρ.1.1.2.bar) q52 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) =>
        ρ.2 ∈ ρ.1.2.primes) (Settings.Has q44 p) q255 hp) q53) q204 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))⟩, q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))⟩, q77 (q80.run
        (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))⟩, q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i)))))))))))))⟩) (fun i => (q187 (q202.run i)).c) q274 q284 :); have q286 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q269) _ q285 :); have q287 := (@Transfer.Prog.models_push q202.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q127 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q127 (fixed Prop)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q127) (fixed Prop)) m) (morse z hp q204) (fun i =>
        ⟨⟨⟨PUnit.unit, (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i))))))))))))))))))))).K.V⟩, Prop⟩, q132 (q151.run (q156.run (q186.run (q202.run i))))⟩) (fun (i : ShelfModel.Sample) => DFunLike.coe (F := FinEmb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run
        (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).K (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run i))))))))))))))) ↪ ↥(Scenery.retain (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run (q202.run i)))))))))))))))))))).toScenery)) (β := fun (x : FinEmb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).K (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))) =>
        ↥(Scenery.retain (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).toScenery))
        (Scenery.emb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).toScenery
        (Sigma.mk (β := fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
        (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n)
        (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2)) (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas
        (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
        Production) PUnit.unit (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))))))))) (q34
        (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))), q77 (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run (q202.run i)))))))))))⟩ (q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))) (Production.Trial.c (q187
        (q202.run i)))).1.1.2) (Atlas.Chip.v (Production.Trial.c (q187 (q202.run i))))) q214 q286 :); have q288 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval m (morse z hp q204)) _ (fun (i : ShelfModel.Sample) =>
        q132 (q151.run (q156.run (q186.run (q202.run i)))) (DFunLike.coe (F := FinEmb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run (q202.run i)))))))))))))))))))).K (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))) ↪ ↥(Scenery.retain (q2
        (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).toScenery)) (β := fun
        (x : FinEmb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).K (q34 (q49.run
        (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))) => ↥(Scenery.retain (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run
        (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).toScenery)) (Scenery.emb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run
        (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i)))))))))))))))))))).toScenery (Sigma.mk (β := fun
        (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
        (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2) (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2))
        (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p
        (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q7.run (q15.run
        (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))))))))) (q34 (q49.run (q65.run (q76.run (q80.run
        (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))), q77 (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run i)))))))))))⟩ (q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run i))))))))))))))) (Production.Trial.c (q187 (q202.run i)))).1.1.2)
        (Atlas.Chip.v (Production.Trial.c (q187 (q202.run i)))))) (@Transfer.Prog.models_empty q202.stage) (Transfer.Prog.rep_read _ _ _ _ _ q205 _ q287) :); have q289 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q288 :);
        have q293 := (Rep.reidx (@Rep.reidx _ q83 _ U.val _ (@Rep.reidx _ q83 _ U.val _ (@Rep.reidx _ q83 _ U.val _ (Rep.reidx q137 q131) q151) q156) q186) q202 :); have q357 := (fun (q290 : Reidx q202.stage)
        (q291 : ∀ (i : ShelfModel.Sample), q132 (q151.run (q156.run (q186.run (q202.run (q290.run i))))) (DFunLike.coe (F := FinEmb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run
        (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i))))))))))))))))))))).K (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run (q202.run (q290.run i)))))))))))))))) ↪ ↥(Scenery.retain (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run (q202.run (q290.run i))))))))))))))))))))).toScenery)) (β := fun (x : FinEmb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i))))))))))))))))))))).K (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run i))))))))))))))))) => ↥(Scenery.retain (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run i))))))))))))))))))))).toScenery)) (Scenery.emb (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run (q290.run i))))))))))))))))))))).toScenery (Sigma.mk (β := fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) × ((p : Nat.Primes) → Atlas
        (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n (Production.toProgram ρ.1.1.2).bar)) => Atlas.Chip (k₀ := (Production.toProgram ρ.1.1.1.2).toStationField) (p := ρ.1.1.2)
        (n := (Production.toProgram ρ.1.1.1.2).dial.n) (b := (Production.toProgram ρ.1.1.1.2).bar) (ρ.2 ρ.1.1.2)) (Sigma.mk (β := fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes // ρ.2 ∈ (Production.toProgram ρ.1.2).primes }) => (p : Nat.Primes) → Atlas (Production.toProgram ρ.1.1.2).toStationField p (Production.toProgram ρ.1.1.2).dial.n
        (Production.toProgram ρ.1.1.2).bar) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Nat.Primes) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run
        (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i)))))))))))))))))))))) (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run
        (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i)))))))))))))))), q77 (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run i))))))))))))⟩ (q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i)))))))))))))))) (Production.Trial.c (q187 (q202.run
        (q290.run i))))).1.1.2) (Atlas.Chip.v (Production.Trial.c (q187 (q202.run (q290.run i))))))) => have q292 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run
        (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i)))))))))))))))))))))) (@Transfer.Prog.models_empty q290.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q12 (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q290.stage) (@Rep.reidx _ q4 _ _ _ q206 q290))) :);
        have q294 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ U.val _ (fun i => q88 (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i))))))))))) q292
        (Rep.reidx q293 q290) :); have q295 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q83 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
        (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run i))))))))))))))))))) q294 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (Rep.reidx (Rep.reidx q174 q151) q156) q186) q202) q290) :);
        have q296 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q295 :); have q344 := (Rep.reidx (Rep.reidx (Rep.reidx q343 q186) q202) q290 :); have q355 := (fun (q297 : Reidx q290.stage)
        (q298 : (i : ShelfModel.Sample) → Shape.Hom (q88 (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))) (q16 (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run
        (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))))))) (q299 : Rep q297.stage f q298) => have q300 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q297.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q206 q290) q297)) :); have q301 := (Transfer.Prog.models_push _
        (fun ρ => Scenery) q38 _ q36 _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))))))).toScenery) (@Transfer.Prog.models_empty q297.stage) q300 :); have q302 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q36) _ q301 :); have q303 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q41 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run (q297.run i)))))))))))))))))))))).toStationField) (@Transfer.Prog.models_empty q297.stage) q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q49.run (q65.run (q76.run
        (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))) q303 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx
        (@Rep.reidx _ _ _ p _ q161 q186) q202) q290) q297) :); have q305 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q44.n _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).dial.n) q304 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q36) _ q301) :);
        have q306 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q44.bar _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).bar) q305 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q36) _ q301) :); have q307 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ q53 _ (fun i => q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))) q306 (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 _ q277 q290) q297) :); have q309 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q308 _ (fun i => (q2 (q7.run (q15.run
        (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).L) q307
        (@Transfer.Prog.rep_readType _ _ _ _ _ q301) :); have q310 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))) (@Transfer.Prog.models_empty q297.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q206 q290) q297) :); have q311 := (Rep.reidx (@Rep.reidx _ _ _ p _ (Rep.reidx (@Rep.reidx _ _ _ p _ q161 q186) q202) q290) q297 :); have q312 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))) q310 q311 :);
        have q313 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q52 _ q53 _ (fun i => q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))) q312 (@Rep.reidx _ q52 _ q53 _ (@Rep.reidx _ q52 _ q53 _ q277 q290) q297) :); have q314 := (Rep.reidx (@Rep.reidx _ q83 _ R.val _
        (@Rep.reidx _ q83 _ R.val _ (@Rep.reidx _ q83 _ R.val _ q168 q186) q202) q290) q297 :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run
        (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))) q313 q314 :); have q316 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q157 q158 q186) q202) q290) q297 :); have q317 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z R) _ x _ (fun i => q157 (q186.run (q202.run (q290.run
        (q297.run i))))) q315 q316 :); have q318 := (Rep.reidx (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (Rep.reidx (Rep.reidx q174 q151) q156) q186) q202) q290) q297 :);
        have q319 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
        (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))) q317 q318 :); have q320 := (Rep.reidx (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _
        (@Rep.reidx _ q28 _ _ _ q179 q186) q202) q290) q297 :); have q321 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.2) q28 _ q183 _ (fun i => q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))) q319 q320 :); have q322 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2
        (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2 (Production.Panel.Seats ρ.2)) q189 _ D _ (fun i => q187 (q202.run (q290.run (q297.run i)))) q321 (@Rep.reidx _ q189 _ D _ (@Rep.reidx _ q189 _ D _
        (@Rep.reidx _ q189 _ D q187 q188 q202) q290) q297) :); have q323 := (Transfer.Prog.rep_read _ _ _ _ _ (@cell._proof_1 qi1 z R p x D) _ q322 :); have q324 := (@Transfer.Prog.models_push q297.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q252 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q41 Transfer.Prog.empty (cfg z).k) p) q44.n) q44.bar) q53) q308) q204 (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run
        (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).toStationField⟩, q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run
        (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).dial.n⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).bar⟩, q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))))))).L⟩) (fun i => (q187 (q202.run (q290.run (q297.run i)))).c) q309 q323 :); have q325 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.sea._proof_1 qi1 (cfg z) p q308) _ q309 :);
        have q326 := (@Transfer.Prog.models_push q297.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (Params.parcel (cfg z) p q308) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q252 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q41 Transfer.Prog.empty (cfg z).k) p) q44.n) q44.bar) q53) q308) q204) (Params.sea (cfg z)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).toStationField⟩, q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
        (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
        (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).dial.n⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
        (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).bar⟩, q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run
        (q202.run (q290.run (q297.run i)))))))))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run (q297.run i)))))))))))))))))))))).L⟩, (q187 (q202.run (q290.run (q297.run i)))).c⟩) (fun i => Atlas.sea (q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run
        (q186.run (q202.run (q290.run (q297.run i))))))))))))))) (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))) (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))))))).L) q324 q325 :); have q331 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run (q49.run (q65.run
        (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))) q315 q318 :); have q332 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q157 (q186.run (q202.run (q290.run (q297.run i))))) q331 q316 :); have q333 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.1.2) q28 _
        (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ =>
        Production.soloPanel ρ.2) q27 (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.solo).val)) q328) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) q27 (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q329)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.big).val)) q330)) _ (fun i => q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run
        (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))) q332 q320 :); have q334 := (Rep.reidx (@Rep.reidx _ q189 _ D _
        (@Rep.reidx _ q189 _ D q187 q188 q202) q290) q297 :); have q335 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 (Production.Panel.Seats ρ.2)) q189 _ D _ (fun i => q187
        (q202.run (q290.run (q297.run i)))) q333 q334 :); have q337 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q297.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q206 q290) q297)) :); have q338 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run
        (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))))))))) (@Transfer.Prog.models_empty q297.stage) q337 :);
        have q339 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q83 _ R.val _ (fun i => q81 (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i))))))))))))) q338 q314 :); have q340 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q83 _ U.val _ (fun i => q88 (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))) q339 (@Rep.reidx _ q83 _ U.val _ (Rep.reidx q293 q290) q297) :); have q341 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q83 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q32.run (q49.run
        (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))) q340 q318 :); have q342 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) U (String z)) _ f _ q298 q341 q299 :); have q345 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R U) _ g _ (fun i => q112 (q120.run (q131.run
        (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))) q342 (Rep.reidx q344 q297) :); have q346 := (@Transfer.Prog.models_push q297.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Shape (Production.frame ρ.1.1.2).g) × Shape
        (Production.frame ρ.1.1.1.2).g) × Bundle (Production.frame ρ.1.1.1.1.2).C ρ.1.2) × Production.Panel ρ.1.1.1.1.1.2 ρ.1.2) × Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 (Production.Panel.Seats ρ.2)) (fun ρ =>
        Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) (Input.Map (feed z) R (String z)) (@Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Shape (Production.frame ρ.1.1.2).g) × Shape
        (Production.frame ρ.1.1.1.2).g) × Bundle (Production.frame ρ.1.1.1.1.2).C ρ.1.2) × Production.Panel ρ.1.1.1.1.1.2 ρ.1.2) (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 (Production.Panel.Seats ρ.2)) q189
        (@Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Shape (Production.frame ρ.1.1.2).g) × Shape
        (Production.frame ρ.1.1.1.2).g) × Bundle (Production.frame ρ.1.1.1.1.2).C ρ.1.2) (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.1.2) q28 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Shape (Production.frame ρ.1.1.2).g) × Shape (Production.frame ρ.1.1.1.2).g) (fun ρ =>
        Bundle (Production.frame ρ.1.1.1.1.2).C ρ.1.2) (Pool z R) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Shape
        (Production.frame ρ.1.1.2).g) (fun ρ => Shape (Production.frame ρ.1.1.1.2).g) q18 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar))
        (fun ρ => Shape (Production.frame ρ.1.1.2).g) q83 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q52 q255 q53) R.val)
        (String z).val) x) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) q27 (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.solo).val)) q328) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) q27 (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q329)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 q27 (Playhouse.wire q5 z.v Rack.big).val)) q330))) D) (Knobs.Arr.comp f g) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run
        (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))⟩, q34 (q49.run
        (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))⟩, q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run
        (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))⟩, q81 (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i))))))))))))⟩, q16 (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))))⟩, q157 (q186.run (q202.run (q290.run (q297.run i))))⟩, q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run (q297.run i)))))))))))))))))⟩, q187 (q202.run (q290.run (q297.run i)))⟩) (fun i => q298 i ∘ₗ q112 (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))) q335
        (Transfer.Prog.rep_read _ _ _ _ _ q336 _ q345) :); have q347 := (@Transfer.Prog.models_push q297.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (Params.vec (cfg z) q204 q308) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (Params.parcel (cfg z) p q308) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) q252 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q41 Transfer.Prog.empty (cfg z).k) p) q44.n) q44.bar) q53) q308) q204) (Params.sea (cfg z))) (wave z D (Knobs.Arr.comp f g)) (fun i =>
        ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))))))).toStationField⟩, q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))))⟩, (q2
        (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
        (q297.run i)))))))))))))))))))))).dial.n⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run
        (q290.run (q297.run i)))))))))))))))))))))).bar⟩, q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))⟩, (q2 (q7.run
        (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).L⟩, (q187
        (q202.run (q290.run (q297.run i)))).c⟩, Atlas.sea (q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i))))))))))))))) (q34 (q49.run
        (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))) (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run
        (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))))))).L⟩) (fun i => Production.Panel.wave (q25 (q32.run (q49.run (q65.run
        (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))))))))))) (q187 (q202.run (q290.run (q297.run i)))) (q298 i ∘ₗ q112 (q120.run
        (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run i)))))))))) q326 (Transfer.Prog.rep_read _ _ _ _ _ q327 _ q346) :); have q348 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q347 :);
        have q353 : (∀ (q349 : ShelfModel.Sample), let A := q50 (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run q349))))))))))))))) (q34
          (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run q349))))))))))))))))); Atlas.landHas (Atlas.sea (q50 (q65.run (q76.run
          (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run q349))))))))))))))) (q34 (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
          (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run q349)))))))))))))))))) (q2 (q7.run (q15.run (q19.run (q24.run (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run
          (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run q349)))))))))))))))))))))).L) (Production.Panel.wave (q25 (q32.run (q49.run (q65.run (q76.run (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run
          (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run (q297.run q349)))))))))))))))))) (q187 (q202.run (q290.run (q297.run q349)))) (q298 q349 ∘ₗ q112 (q120.run (q131.run (q151.run (q156.run (q186.run (q202.run (q290.run
          (q297.run q349))))))))))) := (fun (q349 : ShelfModel.Sample) => let q350 := (q156.run (q186.run (q202.run (q290.run (q297.run q349)))) :); have q351 := (q77 (q80.run (q87.run (q95.run (q104.run (q111.run (q120.run (q131.run
        (q151.run q350)))))))) :); (q0 _ _ _ _ q351 _ _ (q152 q350) _ (q203 (q290.run (q297.run q349))) (q291 (q297.run q349)) (q298 q349) :) :); have q354 := (Transfer.finish (Params.Land.Holds (Params.sea (cfg z)) (wave z D
        (Knobs.Arr.comp f g))) _ q348 q353 :); (Transfer.doneBase q297.stage _ q354 :) :); (Transfer.discharge _ _ (Input.Map (feed z) U (String z)) _ _ q296 q355 :) :); (Transfer.dischargeProof _ _ _ h _ q289 q357 :) :);
        (Transfer.dischargeProof _ _ _ s _ q201 q358 :) :); (Transfer.discharge _ _ q189 _ _ q185 q359 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q155 q360 :) :); (Transfer.dischargeProof _ _ _ e _ q150 q361 :) :);
        (Transfer.discharge _ _ (Mask z) _ _ q130 q362 :) :); (Transfer.discharge _ _ (Call z r) _ _ q119 q363 :) :); (Transfer.discharge _ _ (Input.Map (feed z) R U) _ _ q110 q364 :) :); (Transfer.discharge _ _
        (Horn z U) _ _ q103 q366 :) :); (Transfer.discharge _ _ (Horn z R) _ _ q94 q367 :) :); (Transfer.discharge _ _ q83 _ _ q86 q368 :) :); (Transfer.discharge _ _ q83 _ _ q79 q369 :) :);
        (Transfer.dischargeProof _ _ _ hp _ q75 q370 :) :); (Transfer.dischargeProof _ _ _ rfl _ q64 q371 :) :); (Transfer.discharge _ _ q52 _ _ q48 q372 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32.stage Type Nat.Primes) q373 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q25 q25 q26 q26) q375 :) :); (Transfer.discharge _ _ _ _ _ q23 q377 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q18 _ _ _ q16 q16 q17 q17) q378 :) :); (Transfer.discharge _ _ q18 _ _ q14 q380 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q381 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q383 :)
      exact Transfer.doneClose _ _ q385); clear p hp wave_mask x D r u g m a e s h f; intro P S F p capture hp capture capture r u g a m e x D s h f A); exact F.wave_mask D hp e s h f

open Filter
variable {z} {o : Obs z.G}

lemma Session.Access.blind {b d : z.Session p o} {g}
    (k : b.Access d g) {m} (h : d.Silent (z.blind d.horn m))
    (f : z.Wand d.port) :
    ∀ᶠ D in b.filter, z.morse hp (z.cell D) ∈ m →
      z.wave D (f.comp g) ∈ₗ z.cfg.sea := by
  obtain ⟨a,v,e,s⟩ := k.listen (FQ.Input.valid_blind m)
  exact (b.sees_silent v (s.mpr h)).mono fun D saw seen =>
    z.wave_mask hp D e saw seen f

end Run

end OAI.NumberTheory.EllipticRank.Casting
