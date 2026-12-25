-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.MarkerBuoy
public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.Graves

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
open Filter
variable [PrismAPI] (z : Run)

/-- Sonar avoiding dry flags. -/
def deep (p o) : Filter (z.Dot p o) where
  sets := {U | ∃ f, z.cfg.Dry f ∧ ∀ᶠ ω in z.sonar p o, ω.cell ∉ f → ω ∈ U}
  univ_sets := by obtain ⟨f,h⟩ := z.cfg.dry_empty (p := p); exact ⟨f,h,by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨f,h,a⟩ l; exact ⟨f,h,a.mono (fun _ m k => l (m k))⟩
  inter_sets := by
    rintro _ _ ⟨f,h,a⟩ ⟨g,k,b⟩
    obtain ⟨u,d,e⟩ := h.union k
    refine ⟨u,d,?_⟩
    filter_upwards [a,b] with ω s t no
    rw [e,not_or] at no
    exact ⟨s no.1,t no.2⟩

lemma deep_sonar (p o) : z.deep p o ≤ z.sonar p o := by
  obtain ⟨f,h⟩ := z.cfg.dry_empty (p := p)
  exact fun _ m => ⟨f,h,Eventually.mono m (fun _ e _ => e)⟩

variable {p : HPrime}

def Safe (s : Slot) (c : z.cfg.Cell p) :=
  Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n
    (delta% (delta% ρ.1).2).bar)) × Stamp) × Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Scenery.Safe (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n (delta% (delta% ρ.1).2).bar)) × Stamp)
    (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2))) (Params.chip (cfg z) p) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas
    (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n (delta% (delta% ρ.1).2).bar)) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ =>
    (p : Nat.Primes) → Atlas (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n (delta% (delta% ρ.1).2).bar) (Params.atlases (cfg z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) (Params.maps (cfg z))) s) c)

set_option maxHeartbeats 4000000 in
lemma deep_safe [z.toPlayhouse.OffBook] (p o) (s : Slot) :
    ∀ᶠ ω in z.deep p o, z.Safe s ω.cell := by
  let f : z.cfg.Flag p := Transfer.Prog.read ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n
    (delta% (delta% ρ.1).2).bar)) × Stamp) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% ρ.1).1).2)) → Prop) (fun ρ c => ¬Scenery.Safe (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery (delta% ρ.2) c)
    (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n (delta% (delta% ρ.1).2).bar)) (fun ρ => Stamp) (fixed Stamp)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% ρ.1).2).toStationField p (delta% (delta% ρ.1).2).dial.n (delta% (delta% ρ.1).2).bar) (Params.atlases (cfg z))
    (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) p) (Params.maps (cfg z))) s)
    (Params.Flag (cfg z) p) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               let q4 := sceneOf z.p
                               have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                 (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
                                 (fixed Scenery) _ q4 _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q4) _ q7 :); have q9 := (Transfer.Prog.models_push _
                                 (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (snapshot._proof_5 q4) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 i).dial.n) q9 q10 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                 (snapshot._proof_6 q4) _ q7 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 i).bar) q11 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q44 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)).toStationField p (q2 (q15.run i)).dial.n
                                 (q2 (q15.run i)).bar) => let q18 := (q15.stage :); fun (q17 : Rep q18 (Params.maps (cfg z)) q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                 (q15.run i)) (@Transfer.Prog.models_empty q18) (Rep.reidx q3 q15) :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q4) _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ q4 _ _
                                 (@Transfer.Prog.models_empty q18) (@Transfer.Prog.rep_read q18 _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18)
                                 (Rep.reidx q3 q15)))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q15.run i)).toStationField)
                                 (@Transfer.Prog.models_empty q18) q27 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q4) _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q18)
                                 (@Transfer.Prog.rep_read q18 _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18) (Rep.reidx q3 q15)))) :);
                                 have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q4) _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q18) (@Transfer.Prog.rep_read q18 _ _ _ _ _
                                 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18) (Rep.reidx q3 q15)))) :); have q42 := (fun (q19 : ShelfModel.Sample → Nat.Primes)
                                 (q20 : Rep q18 p q19) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q19 q23 q20 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                 (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ q16 q24 q17 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                 Nat.Primes) hPrimes _ p _ q19 q28 q20 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q15.run i)).dial.n) q29 q30 :);
                                 have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q15.run i)).bar) q31 q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Params.atlases (cfg z)) _ (Params.maps (cfg z)) _ q16 q33 q17 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q34 :);
                                 have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.chip (cfg z) p) _ (fun i => Atlas.Chip (q16 i (q19 i))) (@Transfer.Prog.models_empty q18) q35 :);
                                 have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q36 (@Transfer.tr_std q18 Type Prop) :); have q38 := (Transfer.Prog.rep_readType _
                                 (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q40 := (fun (q21 : ShelfModel.Sample → Stamp) (q22 : Rep q18 s q21) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q21 q25 q22 :);
                                 have q39 := (@Transfer.Prog.fits q18 ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Stamp) (fun ρ => Atlas.Chip
                                 (ρ.1.2 ρ.1.1.2) → Prop) (fun ρ c => ¬Scenery.Safe ρ.1.1.1.2.toScenery ρ.2 c) (Transfer.Prog.push
                                 ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
                                 ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) (Params.atlases (cfg z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
                                 (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) p) (Params.maps (cfg z))) s) (Params.Flag (cfg z) p) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
                                 (q15.run i)⟩, q19 i⟩, q16 i⟩, q21 i⟩) q26 q38 :); (Transfer.doneBase q18 _ q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stamp) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q18 Type Nat.Primes) q42 :) :); (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed Stamp) s) hPrimes p) (Transfer.Prog.Fits
                                 ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Stamp) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.2) → Prop) (fun ρ c =>
                                 ¬Scenery.Safe ρ.1.1.1.2.toScenery ρ.2 c) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) (fun ρ =>
                                 Stamp) (fixed Stamp) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) (Params.atlases (cfg z))
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) p) (Params.maps (cfg z))) s)
                                 (Params.Flag (cfg z) p)) (Params.atlases (cfg z)) (Params.maps (cfg z)) (fun i => (p : Nat.Primes) → Atlas (q2 i).toStationField p (q2 i).dial.n (q2 i).bar) q14 q44 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q46 :)
                               exact Transfer.doneClose _ _ q48))
  have r (c : z.cfg.Cell p) : c ∉ f → z.Safe s c := by
    (suffices q0 : ∀ (capture : Production) (p : Nat.Primes) (capture_1 : (p : Nat.Primes) → Atlas capture.toStationField p capture.dial.n capture.bar) (s : Stamp) (c : Atlas.Chip (capture_1 p)), ¬(fun (c : Atlas.Chip (capture_1 p)) =>
       ¬Scenery.Safe capture.toScenery s c) c → Scenery.Safe capture.toScenery s c from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q4 := z.p
        let q7 := sceneOf q4
        let q10 := fixed Scenery
        let q13 := fixed StationField
        let q23 := Params.atlases (cfg z)
        let q24 := Params.maps (cfg z)
        let q38 := Params.chip (cfg z) p
        have q95 := fun (q51 : ShelfModel.Stage) => have q93 := (fun (q52 : ShelfModel.Sample → Production) (q53 : Rep q51 q4 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ q52
          (@Transfer.Prog.models_empty q51) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q7 _ (fun i => (q52 i).toScenery)
          (@Transfer.Prog.models_empty q51) q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ ((cfg z).k) _ (fun i =>
          (q52 i).toStationField) (@Transfer.Prog.models_empty q51) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q52 i).dial.n) q58 (@Transfer.Prog.rep_read q51 _ _ _ _ _
          (snapshot._proof_5 q7) _ q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q52 i).bar) q59 (@Transfer.Prog.rep_read q51 _ _ _ _ _ (snapshot._proof_6 q7) _ q56) :);
          have q61 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q60 :); have q91 := (fun (q62 : Reidx q51) (q63 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q52
          (q62.run i)).toStationField p (q52 (q62.run i)).dial.n (q52 (q62.run i)).bar) => let q65 := (q62.stage :); fun (q64 : Rep q65 q24 q63) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
          (fun i => q52 (q62.run i)) (@Transfer.Prog.models_empty q65) (Rep.reidx q53 q62) :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ q10 _ q7 _ _
          (@Transfer.Prog.models_empty q65) (@Transfer.Prog.rep_read q65 _ _ _ _ q10 (sceneOf._proof_1 q4) _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q65) (Rep.reidx q53 q62)))) :);
          have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ ((cfg z).k) _ (fun i => (q52 (q62.run i)).toStationField) (@Transfer.Prog.models_empty q65) q74 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_5 q7) _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ q10 _ q7 _ _ (@Transfer.Prog.models_empty q65) (@Transfer.Prog.rep_read q65 _ _ _ _ q10 (sceneOf._proof_1 q4) _ (@Transfer.Prog.models_push q65
          (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q65) (Rep.reidx q53 q62)))) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q7) _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ q10 _ q7 _ _
          (@Transfer.Prog.models_empty q65) (@Transfer.Prog.rep_read q65 _ _ _ _ q10 (sceneOf._proof_1 q4) _ (@Transfer.Prog.models_push q65 (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q65) (Rep.reidx q53 q62)))) :);
          have q89 := (fun (q66 : ShelfModel.Sample → Nat.Primes) (q67 : Rep q65 p q66) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q66 q70 q67 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q23 _ q24 _ q63 q71 q64 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q66 q75 q67 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q52 (q62.run i)).dial.n) q76 q77 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q52
          (q62.run i)).bar) q78 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ q24 _ q63 q80 q64 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
          (ρ.2 ρ.1.1.1.2)) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => Atlas.Chip (q63 i (q66 i))) (@Transfer.Prog.models_empty q65) q82 :);
          have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q83 (@Transfer.tr_std q65 Type Prop) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q84 :); have q87 := (fun (q68 : ShelfModel.Sample → Stamp) (q69 : Rep q65 s q68) => have q73 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q68 q72 q69 :);
          have q86 := (@Transfer.Prog.fits q65 ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Stamp) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.2) → Prop)
          (fun ρ c => ¬Scenery.Safe ρ.1.1.1.2.toScenery ρ.2 c) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) (fun ρ => Stamp)
          (fixed Stamp) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty q4) p) q24) s) (Params.Flag (cfg z) p) (fun i => ⟨⟨⟨⟨PUnit.unit, q52 (q62.run i)⟩, q66 i⟩, q63 i⟩, q68 i⟩) q73 q85 :);
          (Transfer.doneBase q65 _ q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Stamp) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 Type Nat.Primes) q89 :) :); (@Transfer.discharge.{1} q51
          (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed Stamp) s) hPrimes p) (Transfer.Prog.Fits
          ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Stamp) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.2) → Prop) (fun ρ c =>
          ¬Scenery.Safe ρ.1.1.1.2.toScenery ρ.2 c) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) (fun ρ => Stamp) (fixed Stamp)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q23 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty q4) p) q24) s) (Params.Flag (cfg z) p)) q23 q24 (fun i => (p : Nat.Primes) → Atlas (q52 i).toStationField p
          (q52 i).dial.n (q52 i).bar) q61 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Production) q93 :)
        have q119 := fun (q1 : ShelfModel.Stage) => have q117 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4 q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q7 _ (fun i => (q2 i).toScenery)
          (@Transfer.Prog.models_empty q1) q9 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ ((cfg z).k) _ (fun i =>
          (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q7) _ q11 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _
          (fun i => (q2 i).dial.n) q14 q15 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q7) _ q11 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i =>
          (q2 i).bar) q16 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q18 :); have q115 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q114 := (fun
          (q20 : Reidx q1) (q21 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q20.run i)).toStationField p (q2 (q20.run i)).dial.n (q2 (q20.run i)).bar) (q22 : Rep q20.stage q24 q21) => have q27 := (Transfer.Prog.models_push _
          (fun ρ => Scenery) q10 _ q7 _ (fun i => (q2 (q20.run i)).toScenery) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (sceneOf._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
          (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q1 _ _ _ q2 q3 q20))) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _
          ((cfg z).k) _ (fun i => (q2 (q20.run i)).toStationField) (@Transfer.Prog.models_empty q20.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q20.run i)) q29
          (Rep.reidx q6 q20) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q20.run i)).dial.n) q30 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q7) _ q27) :);
          have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q20.run i)).bar) q31 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q7) _ q27) :); have q33 := (Transfer.Prog.models_push _
          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ q24 _ q21 q32 q22 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q33 :); have q112 := (fun (q25 : ShelfModel.Sample → Stamp)
          (q26 : Rep q20.stage s q25) => have q111 := (fun (q35 : Reidx q20.stage) (q36 : (i : ShelfModel.Sample) → Atlas.Chip (q21 (q35.run i) (q5 (q20.run (q35.run i))))) (q37 : Rep q35.stage c q36) =>
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ (fun i => q2 (q20.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q20) q35) :);
          have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q7 _ (fun i => (q2 (q20.run (q35.run i))).toScenery)
          (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q7) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q13 _ ((cfg z).k) _ (fun i => (q2
          (q20.run (q35.run i))).toStationField) (@Transfer.Prog.models_empty q35.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q20.run (q35.run i))) q43 (Rep.reidx
          (Rep.reidx q6 q20) q35) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q20.run (q35.run i))).dial.n) q44 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q7) _ q41) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q20.run (q35.run i))).bar) q45 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q7) _ q41) :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q23 _ q24 _ (fun i => q21 (q35.run i)) q46 (@Rep.reidx _ q23 _ q24 q21 q22 q35) :); have q48 := (Transfer.Prog.rep_readType _
          (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q38 _ (fun i => Atlas.Chip (q21 (q35.run i) (q5 (q20.run (q35.run i)))))
          (@Transfer.Prog.models_empty q35.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q49 (@Transfer.tr_std q35.stage Type Prop) :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q20.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q3 q20) q35) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q20.run (q35.run i))) q96 (Rep.reidx (Rep.reidx q6 q20) q35) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q23 _ q24 _ (fun i => q21 (q35.run i)) q97 (Rep.reidx q22 q35) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q25
          (q35.run i)) q98 (Rep.reidx q26 q35) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q95) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q38 (fixed Prop)) _ f _
          (fun i c => ¬Scenery.Safe (q2 (q20.run (q35.run i))).toScenery (q25 (q35.run i)) c) q50 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q38 _ c _ q36 q101 q37 :);
          have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q38 (fixed Prop) f c) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => ¬Scenery.Safe (q2 (q20.run
          (q35.run i))).toScenery (q25 (q35.run i)) (q36 i)) (@Transfer.Prog.models_empty q35.stage) q103 :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q104 :); have q106 := (Transfer.tr_arrow _ (Safe z s c) _ _
          (Transfer.tr_not (c ∈ f) _ q105) (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q38 _ c _ q36 q99 q37)) :); have q109 := (fun (q107 : ShelfModel.Sample) => q0 (q2 (q20.run (q35.run q107))) (q5 (q20.run
          (q35.run q107))) (q21 (q35.run q107)) (q25 (q35.run q107)) (q36 q107) :); (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q106 q109) :) :); (Transfer.discharge _ _ q38 _ _ q34 q111 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q20.stage Type Stamp) q112 :) :); (Transfer.discharge _ _ q23 _ _ q19 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q115 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q117 :)
        exact Transfer.doneClose _ _ q119); clear p s f c; intro capture p capture s c); exact not_not.mp
  have l : heval (z.cfg.cloud p) (z.cfg.shade f) ≤
      2*z.trim + 3*z.cfg.dust p := by
    (suffices q0 : ∀ (P : Production), ∀ (S : Shape
       (Production.frame P).g), (Production.Panel P S) → ∀ (x12 : Nat.Primes), ∀ (capture : (p : Nat.Primes) → Atlas P.toStationField p P.dial.n P.bar), ∀ (x14 : Stamp), let A : Atlas P.toStationField x12 P.dial.n P.bar := capture x12;
       @LE.le Real Real.instLE (@FMeasure.eval (@Atlas.Chip P.toStationField x12 P.dial.n P.bar (capture x12)) (@Atlas.measure P.toStationField x12 P.dial.n P.bar (capture x12)) fun (x : @Atlas.Chip P.toStationField x12 P.dial.n P.bar
       (capture x12)) => @ite Real ((fun (c : @Atlas.Chip P.toStationField x12 P.dial.n P.bar (capture x12)) => Not (@Scenery.Safe P.toScenery x12 (capture x12) x14 c)) x) (Classical.propDecidable ((fun
       (c : @Atlas.Chip P.toStationField x12 P.dial.n P.bar (capture x12)) => Not (@Scenery.Safe P.toScenery x12 (capture x12) x14 c)) x)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 0)
       (@Zero.toOfNat0 Real Real.instZero))) (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 2)) (Scenery.trim P.toScenery))
       (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 3)) (@WPrism.Mesh.err x12 (@Atlas.g P.toStationField x12 P.dial.n P.bar (capture x12))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 _
        let q4 := z.toPlayhouse
        let q5 := q4.p
        have q22 := thePanel._proof_3 q4 z.v
        have q23 := piPresent q4 z.v
        have q24 := thePanel._proof_6 q4 z.v
        let q29 := sceneOf q5
        let q31 := fixed Scenery
        let q34 := fixed StationField
        let q39 := fixed ℝ
        let q45 := Params.atlases (cfg z)
        let q46 := Params.maps (cfg z)
        let q63 := Params.chip (cfg z) p
        let q64 := Params.cloud (cfg z) p
        let q65 := opackOn (HFinset.pred (HMeasure.supp q64)) (Params.shade (cfg z) f)
        have q141 := fun (q97 : ShelfModel.Stage) => have q139 := (fun (q98 : ShelfModel.Sample → Production) (q99 : Rep q97 q5 q98) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q5 _ q98
          (@Transfer.Prog.models_empty q97) q99 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q31 _ q29 _ (fun i => (q98 i).toScenery)
          (@Transfer.Prog.models_empty q97) q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q29) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ ((cfg z).k) _ (fun i =>
          (q98 i).toStationField) (@Transfer.Prog.models_empty q97) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q98 i).dial.n) q104 (@Transfer.Prog.rep_read q97 _ _ _ _ _
          (snapshot._proof_5 q29) _ q102) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ ((cfg z).bar) _ (fun i => (q98 i).bar) q105 (@Transfer.Prog.rep_read q97 _ _ _ _ q39 (snapshot._proof_6 q29) _ q102) :);
          have q107 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q106 :); have q137 := (fun (q108 : Reidx q97) (q109 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q98
          (q108.run i)).toStationField p (q98 (q108.run i)).dial.n (q98 (q108.run i)).bar) => let q111 := (q108.stage :); fun (q110 : Rep q111 q46 q109) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ q4.p _ (fun i => q98 (q108.run i)) (@Transfer.Prog.models_empty q111) (Rep.reidx q99 q108) :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q29) _ (@Transfer.Prog.models_push q111
          (PUnit.{1}) _ q31 _ q29 _ _ (@Transfer.Prog.models_empty q111) (@Transfer.Prog.rep_read q111 _ _ _ _ q31 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push q111 (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q111)
          (Rep.reidx q99 q108)))) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ ((cfg z).k) _ (fun i => (q98 (q108.run i)).toStationField) (@Transfer.Prog.models_empty q111) q120 :);
          have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q29) _ (@Transfer.Prog.models_push q111 (PUnit.{1}) _ q31 _ q29 _ _ (@Transfer.Prog.models_empty q111) (@Transfer.Prog.rep_read q111 _ _ _ _ q31
          (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push q111 (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q111) (Rep.reidx q99 q108)))) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q29) _
          (@Transfer.Prog.models_push q111 (PUnit.{1}) _ q31 _ q29 _ _ (@Transfer.Prog.models_empty q111) (@Transfer.Prog.rep_read q111 _ _ _ _ q31 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push q111 (PUnit.{1}) _ _ _ q5 _ _
          (@Transfer.Prog.models_empty q111) (Rep.reidx q99 q108)))) :); have q135 := (fun (q112 : ShelfModel.Sample → Nat.Primes) (q113 : Rep q111 p q112) => have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ q112 q116 q113 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q45 _ q46 _ q109 q117 q110 :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q112 q121 q113 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q98 (q108.run i)).dial.n) q122 q123 :);
          have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ ((cfg z).bar) _ (fun i => (q98 (q108.run i)).bar) q124 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q45 _ q46 _ q109 q126 q110 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q63 _ (fun i => Atlas.Chip (q109 i (q112 i))) (@Transfer.Prog.models_empty q111) q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i =>
          Prop) q129 (@Transfer.tr_std q111 Type Prop) :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q130 :); have q133 := (fun (q114 : ShelfModel.Sample → Stamp) (q115 : Rep q111 s q114) =>
          have q119 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q114 q118 q115 :); have q132 := (@Transfer.Prog.fits q111
          ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Stamp) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.2) → Prop) (fun ρ c =>
          ¬Scenery.Safe ρ.1.1.1.2.toScenery ρ.2 c) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) (fun ρ => Stamp) (fixed Stamp)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty q5) p) q46) s) (Params.Flag (cfg z) p) (fun i => ⟨⟨⟨⟨PUnit.unit, q98
          (q108.run i)⟩, q112 i⟩, q109 i⟩, q114 i⟩) q119 q131 :); (Transfer.doneBase q111 _ q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 Type Stamp) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q111 Type Nat.Primes) q135 :) :); (@Transfer.discharge.{1} q97 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed Stamp) s) hPrimes p) (Transfer.Prog.Fits
          ((_ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) × Stamp) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.2) → Prop) (fun ρ c =>
          ¬Scenery.Safe ρ.1.1.1.2.toScenery ρ.2 c) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Nat.Primes) × ((p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar)) (fun ρ => Stamp) (fixed Stamp)
          (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Nat.Primes) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty q5) p) q46) s) (Params.Flag (cfg z) p)) q45 q46 (fun i => (p : Nat.Primes) → Atlas (q98 i).toStationField p
          (q98 i).dial.n (q98 i).bar) q107 q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 (Type 2) Production) q139 :)
        have q162 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q163 := 2 * Playhouse.trim q4
        have q164 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
        let q165 := 3 * Params.dust (cfg z) p
        have q166 := @instMulHy._proof_1 ℝ Real.instMul 2 (Playhouse.trim q4)
        have q171 := @instMulHy._proof_1 ℝ Real.instMul 3 (Params.dust (cfg z) p)
        have q208 := fun (q1 : ShelfModel.Stage) => have q206 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q204 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q4 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 _ _ _ q2 q3 q6)) :);
          have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q4 z.v).f) _ (fun i => Production.frame (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q8 :);
          have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q202 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run i)))).g) (q13 : Rep q11.stage
          (String z).val q12) => have q200 := (fun (q14 : Reidx q11.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _
          (fun i => q2 (q6.run (q11.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g)
          (Input.shapes (Playhouse.input q4 z.v)) _ ((Playhouse.wire q4 z.v z.r).val) _ (fun i => q12 (q14.run i)) q16 (@Rep.reidx _ _ _ _ q12 q13 q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Production.Panel ρ.1.2 ρ.2) _ _ q17 :); have q199 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Production.Panel (q2 (q6.run (q11.run (q14.run (q19.run i))))) (q12 (q14.run (q19.run i)))) (q21 : @Rep
          (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
          (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q6 (@Reidx.run
          (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 i))))) (q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14
          (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
          (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
          (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q22) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g)
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq
          (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
          Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2
          (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
          (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
          (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))))
          (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12)
          (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
          (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q23) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
          Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
          (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
          (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q24) q20) => have q197 := (fun (q25 : Reidx q19.stage)
          (q26 : ∀ (i : ShelfModel.Sample), q20 (q25.run i) = q20 (q25.run i)) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _
          (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q14) q19) q25)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q31 _ q29 _ (fun i =>
          (q2 (q6.run (q11.run (q14.run (q19.run (q25.run i)))))).toScenery) (@Transfer.Prog.models_empty q25.stage) q30 :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q29) _ q32 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ ((cfg z).k) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run i)))))).toStationField) (@Transfer.Prog.models_empty q25.stage) q33 :);
          have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q29) _ q32 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run
          (q25.run i)))))).dial.n) q35 q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q29) _ q32 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ ((cfg z).bar) _ (fun i => (q2 (q6.run (q11.run
          (q14.run (q19.run (q25.run i)))))).bar) q37 q38 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q40 :); have q195 := (fun (q27 : ShelfModel.Sample → Nat.Primes)
          (q28 : Rep q25.stage p q27) => have q194 := (fun (q42 : Reidx q25.stage) (q43 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run i))))))).toStationField p (q2 (q6.run
          (q11.run (q14.run (q19.run (q25.run (q42.run i))))))).dial.n (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run i))))))).bar) (q44 : Rep q42.stage q46 q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Production)
          (fixed Production) _ q5 _ (fun i => q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run i))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q6) q11) q14) q19) q25) q42) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q31 _ q29 _ (fun i => (q2 (q6.run (q11.run
          (q14.run (q19.run (q25.run (q42.run i))))))).toScenery) (@Transfer.Prog.models_empty q42.stage) q48 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q29) _ q49 :); have q51 := (Transfer.Prog.models_push _
          (fun ρ => StationField) q34 _ ((cfg z).k) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run i))))))).toStationField) (@Transfer.Prog.models_empty q42.stage) q50 :); have q52 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run i))))))).dial.n) q51 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q29) _ q49) :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ ((cfg z).bar) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run i))))))).bar) q52 (@Transfer.Prog.rep_read _ _ _ _ _ q39
          (snapshot._proof_6 q29) _ q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q45 _ q46 _ q43 q53 q44 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q27 (q42.run i)) q54 (Rep.reidx q28 q42) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.atlas._proof_1 qi1 (cfg z) p) _ q55 :); have q57 := (Transfer.tr_eq _ _ (Params.atlas
          (cfg z) p) (Params.atlas (cfg z) p) _ _ q56 q56 :); have q193 : (∀ (q58 : Reidx q42.stage), (∀ (i : ShelfModel.Sample), q43 (q58.run i) (q27 (q42.run (q58.run i))) = q43 (q58.run i) (q27 (q42.run
                                                                (q58.run i)))) → Transfer.Need q58.stage (Transfer.charge ShelfModel.Stage.first (std Stamp) s) (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd)
                                                                (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q39 (Transfer.Prog.push Unit (fun ρ => ℝ) q39 Transfer.Prog.empty (heval q64 (Params.shade (cfg z) f)))
                                                                (q163 + q165)))) := (fun (q58 : Reidx q42.stage) (q59 : ∀ (i : ShelfModel.Sample), q43 (q58.run i) (q27 (q42.run (q58.run i))) = q43 (q58.run i) (q27 (q42.run (q58.run i)))) =>
          let q60 := (q58.stage :); have q66 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q14) q19) q25) q42) q58 :); have q67 := (Transfer.Prog.models_push _
          (fun ρ => Production) (fixed Production) _ q5 _ (fun i => q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))) (@Transfer.Prog.models_empty q60) q66 :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 q5) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q31 _ q29 _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery)
          (@Transfer.Prog.models_empty q60) q68 :); have q70 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q29) _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ ((cfg z).k) _ (fun i => (q2 (q6.run
          (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toStationField) (@Transfer.Prog.models_empty q60) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q27 (q42.run
          (q58.run i))) q71 (Rep.reidx (Rep.reidx q28 q42) q58) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run
          (q58.run i)))))))).dial.n) q72 (@Transfer.Prog.rep_read q60 _ _ _ _ _ (snapshot._proof_5 q29) _ q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ ((cfg z).bar) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run
          (q25.run (q42.run (q58.run i)))))))).bar) q73 (@Transfer.Prog.rep_read q60 _ _ _ _ q39 (snapshot._proof_6 q29) _ q69) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q45 _ q46 _ (fun i => q43 (q58.run i)) q74 (@Rep.reidx _ q45 _ q46 q43 q44 q58) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q75 :);
          have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q63 _ (fun i => Atlas.Chip (q43 (q58.run i) (q27 (q42.run (q58.run i))))) (@Transfer.Prog.models_empty q60) q76 :);
          have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.cloud._proof_1 qi1 (cfg z) p) _ q75 :); have q79 := (@Transfer.Prog.models_push q60 ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q63)
          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q63) q64 (fun i => ⟨PUnit.unit, Atlas.Chip (q43 (q58.run i) (q27 (q42.run (q58.run i))))⟩) (fun i => Atlas.measure (q43 (q58.run i) (q27
          (q42.run (q58.run i))))) q77 q78 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q60) (@Transfer.tr_std q60 ℝ (Nat.cast 2)) :);
          have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.trim._proof_1 q4) _ (@Transfer.Prog.models_push q60 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q60) q66) :); have q169 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q39 _ (Playhouse.trim q4) _ (fun i => Scenery.trim (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery) q167 q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q163 _
          (fun i => Nat.cast 2 * Scenery.trim (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery) (@Transfer.Prog.models_empty q60) (Transfer.Prog.rep_read _ _ _ _ _ q166 _ q169) :);
          have q172 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ 3 _ (fun i => Nat.cast 3) (@Transfer.Prog.models_empty q60) (@Transfer.tr_std q60 ℝ (Nat.cast 3)) :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q27 (q42.run (q58.run i))) (@Transfer.Prog.models_empty q60) (Rep.reidx (Rep.reidx q28 q42) q58) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ ((cfg z).k) _
          (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toStationField) q173 q70 :); have q175 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q29) _ q69 :);
          have q176 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).dial.n) q174 q175 :);
          have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q29) _ q69 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ ((cfg z).bar) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run
          (q58.run i)))))))).bar) q176 q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q45 _ q46 _ (fun i => q43 (q58.run i)) q178 (@Rep.reidx _ q45 _ q46 q43 q44 q58) :);
          have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.dust._proof_1 qi1 (cfg z) p) _ q179 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (Params.dust (cfg z) p) _ (fun i => WPrism.Mesh.err (q43 (q58.run i) (q27
          (q42.run (q58.run i)))).g) q172 q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ q165 _ (fun i => Nat.cast 3 * WPrism.Mesh.err (q43 (q58.run i) (q27 (q42.run (q58.run i)))).g) q170
          (Transfer.Prog.rep_read _ _ _ _ _ q171 _ q181) :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q163 q165) _ q182 :); have q191 := (fun (q61 : ShelfModel.Sample → Stamp)
          (q62 : Rep q60 s q61) => have q157 := (fun (q80 : NSA.Obj.El q63) (q81 : Reidx q60) (q82 : (i : ShelfModel.Sample) → Atlas.Chip (q43 (q58.run (q81.run i)) (q27 (q42.run (q58.run (q81.run i)))))) (q83 : Rep q81.stage q80 q82) =>
          have q84 := (@ite_internal q39 (q80 ∈ f) (Classical.propDecidable (q80 ∈ f)) 1 0 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q39 _ (fun i => ℝ) (@Transfer.Prog.models_empty q81.stage)
          (@Transfer.tr_std q81.stage Type ℝ) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q31 _ q29 _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run (q81.run i))))))))).toScenery)
          (@Transfer.Prog.models_empty q81.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q31 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q81.stage)
          (@Rep.reidx q60 _ _ _ _ q66 q81))) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q29) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => StationField) q34 _ ((cfg z).k) _ (fun i => (q2 (q6.run
          (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run (q81.run i))))))))).toStationField) (@Transfer.Prog.models_empty q81.stage) q87 :); have q89 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q42) q58) q81 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q27 (q42.run (q58.run (q81.run i)))) q88 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2
          (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run (q81.run i))))))))).dial.n) q90 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q29) _ q86) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _
          ((cfg z).bar) _ (fun i => (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run (q81.run i))))))))).bar) q91 (@Transfer.Prog.rep_read _ _ _ _ _ q39 (snapshot._proof_6 q29) _ q86) :);
          have q93 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q45 _ q46 _ (fun i => q43 (q58.run (q81.run i))) q92 (@Rep.reidx q60 q45 _ q46 _ (@Rep.reidx _ q45 _ q46 q43 q44 q58) q81) :);
          have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q63 _ (fun i => Atlas.Chip (q43 (q58.run (q81.run i))
          (q27 (q42.run (q58.run (q81.run i)))))) (@Transfer.Prog.models_empty q81.stage) q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q95
          (@Transfer.tr_std q81.stage Type Prop) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run (q81.run i)))))))))
          (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx q60 _ _ _ _ q66 q81) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q27 (q42.run (q58.run (q81.run i)))) q142 q89 :);
          have q144 := (Rep.reidx (@Rep.reidx _ q45 _ q46 q43 q44 q58) q81 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q45 _ q46 _ (fun i => q43 (q58.run
          (q81.run i))) q143 q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q61 (q81.run i)) q145 (Rep.reidx q62 q81) :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _
          (Transfer.doneClose _ _ q141) _ q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q63 (fixed Prop)) _ f _ (fun i c => ¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run
          (q81.run i))))))))).toScenery (q61 (q81.run i)) c) q96 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q63 _ q80 _ q82 q148 q83 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q63
          (fixed Prop) f q80) _ q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f q80) _ (fun i => ¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run
          (q81.run i))))))))).toScenery (q61 (q81.run i)) (q82 i)) (@Transfer.Prog.models_empty q81.stage) q150 :); have q152 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
          Prop) (fixed Prop) _ (truthData (q80 ∈ f)) _ (fun i => ¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run (q81.run i))))))))).toScenery (q61 (q81.run i)) (q82 i)) q85 (Transfer.rep_truthData
          (q80 ∈ f) _ q152) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q39 _ 1 _ (fun i => 1) q153 (@Transfer.tr_std q81.stage ℝ 1) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q39 _ 0 _ (fun i =>
          0) q154 (@Transfer.tr_std q81.stage ℝ 0) :); have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@icond._proof_1 q39 (truthData (q80 ∈ f)) 1 0) _ q155 :); (Transfer.rep_rewrite _ _ _ q84 _ _ q156 :) :); have q158 := (opackOn_rep q63 _
          (Params.shade (cfg z) f) _ _ (fun (i : ShelfModel.Sample) => fun (x : Atlas.Chip (q43 (q58.run i) (q27 (q42.run (q58.run i))))) => @ite ℝ (¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run
          (q58.run i)))))))).toScenery (q61 i) x) (Classical.propDecidable ¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery (q61 i) x) 1 0) q76 (@Transfer.tr_std q60 Type ℝ) q157
          (HFinset.pred (HMeasure.supp q64)) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q63 q39) _ q65 _ (fun (i : ShelfModel.Sample) => fun (x : Atlas.Chip (q43 (q58.run i) (q27 (q42.run (q58.run i))))) =>
          @ite ℝ (¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery (q61 i) x) (Classical.propDecidable ¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run
          (q58.run i)))))))).toScenery (q61 i) x) 1 0) q79 q158 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q63 q64 q65) _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (heval q64
          (Params.shade (cfg z) f)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Atlas.Chip (q43 (q58.run i) (q27 (q42.run (q58.run i))))) (Atlas.measure (q43 (q58.run i) (q27 (q42.run (q58.run i))))) (fun (x : Atlas.Chip (q43
          (q58.run i) (q27 (q42.run (q58.run i))))) => @ite ℝ (¬Scenery.Safe (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery (q61 i) x) (Classical.propDecidable ¬Scenery.Safe (q2 (q6.run (q11.run
          (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery (q61 i) x) 1 0)) (@Transfer.Prog.models_empty q60) q160 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q39 _ (q163 + q165) _ (fun i =>
          Nat.cast 2 * Scenery.trim (q2 (q6.run (q11.run (q14.run (q19.run (q25.run (q42.run (q58.run i)))))))).toScenery + Nat.cast 3 * WPrism.Mesh.err (q43 (q58.run i) (q27 (q42.run (q58.run i)))).g) q161 q183 :);
          have q185 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q184 :);
          have q189 : (∀ (q186 : ShelfModel.Sample), let A : Atlas (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))
                                                       (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14
                                                       (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run
                                                       (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar := q43 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
                                                       (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))); @LE.le Real Real.instLE (@FMeasure.eval (@Atlas.Chip (q2 (@Reidx.run q1 q6 (@Reidx.run
            (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar (q43 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))))) (@Atlas.measure (q2 (@Reidx.run q1 q6
            (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar (q43 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))))) fun (x : @Atlas.Chip (q2
            (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar (q43 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))))) => @ite Real ((fun (c : @Atlas.Chip (q2
            (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar (q43 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))))) => Not (@Scenery.Safe (q2
            (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toScenery (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q43 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))) (q61 q186) c)) x) (Classical.propDecidable ((fun (c : @Atlas.Chip (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2
            (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar (q43 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))))) => Not (@Scenery.Safe (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toScenery (q27
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q43 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))) (q61 q186) c)) x)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))
            (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 2)) (Scenery.trim (q2 (@Reidx.run q1 q6 (@Reidx.run
            (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toScenery)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (nat_lit 3)) (@WPrism.Mesh.err (q27 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (@Atlas.g (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).toStationField (q27 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))) (q2 (@Reidx.run q1 q6 (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).dial.n (q2 (@Reidx.run q1 q6
            (@Reidx.run (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186)))))))).bar (q43 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186) (q27
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q14) q19) q25) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
            (@Reidx.stage q1 q6) q11) q14) q19) q25) q42) q58 q186))))))))) := (fun (q186 : ShelfModel.Sample) => let q187 := (q14.run (q19.run (q25.run (q42.run (q58.run q186)))) :); (q0 (q2 (q6.run (q11.run q187))) (q12 q187) (q20
          (q25.run (q42.run (q58.run q186)))) (q27 (q42.run (q58.run q186))) (q43 (q58.run q186)) (q61 q186) :) :); (Transfer.doneBase q60 _ (Transfer.finish _ _ q185 q189) :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q60 Type Stamp) q191 :) :); (Transfer.dischargeProof _ _ _ rfl _ q57 q193 :) :); (Transfer.discharge _ _ q45 _ _ q41 q194 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q25.stage Type Nat.Primes) q195 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q20 q20 q21 q21) q197 :) :); (Transfer.discharge _ _ _ _ _ q18 q199 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q12 q12 q13 q13) q200 :) :); (Transfer.discharge _ _ (Input.shapes (Playhouse.input q4 z.v)) _ _ q10 q202 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q206 :)
        exact Transfer.doneClose _ _ q208); clear p s f r; intro P S F p capture s A)
    push_cast
    refine le_trans (A.measure.mono_on ?_) (P.safe_charge A s)
    intro c _
    split_ifs <;> exact le_rfl
  refine ⟨f,?_,Eventually.of_forall fun ω => r ω.cell⟩
  unfold Params.Dry
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := Scale.v (cfg z).G
   let q3 := heval (Params.cloud (cfg z) p) (Params.shade (cfg z) f)
   have q4 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Step.one q6
   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q7) (@Iff.refl _) (Q_gap q4)
   let q9 := Scale.v (cfg z).h
   have q10 := Tropic.Step.cmp_link q6 q9 (Q 400000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
   let q11 := Ej 0
   have q12 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 55) q11) (Ej 17)) (Ej 50))
   have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
   let q14 := Ej 75
   let q15 := Q 510000000
   let q16 := Tropic.Op.sub q6 q11 q14
   let q17 := z.toPlayhouse
   let q18 := Tropic.Step.cost q6 (Scale.v (EjS 50))
   let q19 := q3 - 0
   let q20 := max q19 0
   let q21 := (Playhouse.fader q17)⁻¹
   let q22 := Tropic.Step.zero q6
   let q23 := Tropic.Op.sub q6 q20 q22
   let q24 := Scale.v (Playhouse.high q17).sharp
   have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q26 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q27 : (Hy ℝ) := hnatCast (cfg z).n
   let q28 := hexp (-q27)
   let q29 : (Tropic.Basis q6) := { base := 1009, env := Tropic.fork q6 20 (Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q14) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11)
                                      (Tropic.fork q6 3 (fun h => q11) fun h => q15))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Ej 17) fun h => Tropic.Step.cost q6 (Ej 17)) (Tropic.fork q6 7 (fun h => Ej 50) (Tropic.fork q6 8 (fun h =>
                                      Tropic.Step.cost q6 (Ej 50)) fun h => Ej 55)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 (Ej 55)) fun h => Tropic.Op.sub q6 q11 q15) (Tropic.fork q6 12
                                      (fun h => q16) (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (Playhouse.fader q17) q14) fun h => Playhouse.fader q17))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => q18) (Tropic.fork q6 16 (fun h =>
                                      Scale.v (EjS 50)) fun h => Tropic.Step.cost q6 q2)) (Tropic.fork q6 18 (fun h => q2) (Tropic.fork q6 19 (fun h => q20) fun h => q21))))) (Tropic.fork q6 31 (Tropic.fork q6 25 (Tropic.fork q6 22
     (Tropic.fork q6 21 (fun h => q21 ^ 100) fun h => q23) (Tropic.fork q6 23 (fun h => q24) (Tropic.fork q6 24 (fun h => Tropic.Op.sub q6 q24 (Scale.v (EjS 50))) fun h => q19))) (Tropic.fork q6 28 (Tropic.fork q6 26 (fun h => q22)
     (Tropic.fork q6 27 (fun h => q3) fun h => Tropic.Op.sub q6 q20 q19)) (Tropic.fork q6 29 (fun h => 2 * Playhouse.trim q17) (Tropic.fork q6 30 (fun h => Playhouse.trim q17) fun h => 3 * Params.dust (cfg z) p)))) (Tropic.fork q6 36
     (Tropic.fork q6 33 (Tropic.fork q6 32 (fun h => Params.dust (cfg z) p) fun h => 2 * Playhouse.trim q17 + 3 * Params.dust (cfg z) p) (Tropic.fork q6 34 (fun h => Tropic.Op.sub q6 q3 (2 * Playhouse.trim q17 + 3 * Params.dust (cfg z) p))
     (Tropic.fork q6 35 (fun h => Tropic.Op.sub q6 (Playhouse.trim q17) (q21 ^ 100)) fun h => Tropic.Op.sub q6 (Params.dust (cfg z) p) q28))) (Tropic.fork q6 39 (Tropic.fork q6 37 (fun h => q28) (Tropic.fork q6 38 (fun h =>
     Tropic.Op.sub q6 q28 q27⁻¹) fun h => q27⁻¹)) (Tropic.fork q6 40 (fun h => hnatCast (Playhouse.high q17).T ^ 4) (Tropic.fork q6 41 (fun h => hnatCast (Playhouse.n q17)) fun h => hnatCast (Playhouse.high q17).T))))) }
   have q30 := Tropic.spot_intro q6 q29 2 (Tropic.Step.cost q6 q11) 1009 rfl rfl
   have q31 := Tropic.Mag.marked _ _ _ _ _ q30 (Tropic.Mag.rightMark _ _ _ _ q13)
   have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 1009 rfl rfl))) _ q31
   have q34 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 11 _ 1009 rfl rfl) q15 _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) q11 _
     (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) (@Tropic.Op.subRow q6 q11 q15)))
   have q36 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q11 q15)) (Tropic.Op.eqSub q6 q11 q15) (And.left (And.right (Ej_trigger 50)))
   have q37 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q29 11 _ 1009 rfl rfl) (Tropic.Step.of_zero _ _ false q36)
   have q40 := fun (q33 : ¬Tropic.Promo q6 true q15 q11) => have q35 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) q33 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1009 3))) q35 (Tropic.Pack.spot (Nat.pow 1009 11)) q37 :); (Tropic.Lin.finish q6 q29 true q15 true (Tropic.Pack.spot (Nat.pow 1009 4)) (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 11)) (Tropic.Pack.spot (Nat.pow 1009 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 1009 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3))) (Tropic.Pack.spot (Nat.pow 1009 11))))
                                                                            (Tropic.Lin.plus _ _ _ _ _ q34 _ q38) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q22 q15) (@And.left _ _ (@Q_large _))) :)
   have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
   have q42 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q43 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q15 q7) (@Iff.refl _) (Q_gap q42)
   let q44 := Tropic.Step.two q6
   have q45 := Tropic.Step.cmp_link _ q44 _ _ q41 (Tropic.Step.cmp_z _ _ _ _ q43)
   have q46 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 55) q11) (Ej 17)) (Ej 50))
   have q47 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) _ _ q30 (Tropic.Step.cost_lb q6 q11) q45 q46
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q16 _ (@Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) q14 _ (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) q11 _
     (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) (@Tropic.Op.subRow q6 q11 q14))) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 11 _ 1009 rfl rfl) q15 _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) q11 _
     (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) (@Tropic.Op.subRow q6 q11 q15))
   have q54 := And.right (And.right (Settings.gaps ((cfg z).toSettings)))
   have q55 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q2 q7) (@Iff.refl _) (And.right (And.right (And.right q54)))
   have q56 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl)
   have q57 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q56)
   have q62 := Tropic.Mag.ofUnit _ _ q9 _ q56
   have q64 := fun (q53 : Tropic.Cmp q6 q44 (Tropic.Step.cost q6 q2) q7) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q6 q29 q9 q44 _ _ (@Tropic.spot_intro q6 q29 17 _ 1009 rfl rfl) q7 _
     (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) q53 (@Tropic.Step.cmp_link q6 q44 q2 _ (@Tropic.Step.cost_lb q6 q2) (@Tropic.Step.cmp_z q6 q9 q2 q7 q55)) (@Tropic.Mag.twoMark q6 q9)) :); have q59 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q6 q29 17 _ 1009 rfl rfl) _ q58 (@Tropic.checked q6 q29 _ 1009 rfl rfl) :); have q60 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 17 _ 1009 rfl rfl) q59 :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _
     (@Tropic.Mag.weak q6 q29 q9 q44 q2 _ (Tropic.spot_intro q6 q29 18 q2 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 17 _ 1009 rfl rfl) (@Tropic.Step.cost_lb q6 q2) (@Tropic.Step.cmp_z q6 q9 q2 q7 q55) (@Tropic.Mag.twoMark q6 q9)) :);
     have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 18 q2 1009 rfl rfl) q55 q10 _ (Tropic.Mag.plus _ _ _ _ q62 _ q61) (@Tropic.checked q6 q29 _ 1009 rfl rfl) :);
     (Tropic.Mag.finish _ _ q63 :)
   have q65 := Tropic.spot_intro q6 q29 17 (Tropic.Step.cost q6 q2) 1009 rfl rfl
   have q66 := Tropic.Step.cmp_link _ q44 _ _ (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q55)
   let q67 := Tropic.Mag.join q6 (Ej 55) (Ej 50)
   have q68 := Tropic.Mag.weak _ _ _ q44 _ _ q65 _ _ (Tropic.spot_intro q6 q29 18 q2 1009 rfl rfl) (Tropic.Step.cost_ub _ _ q64) q66 (Tropic.Mag.twoMark q6 q67)
   have q69 := Tropic.Mag.ofUnit _ _ q67 _ (Tropic.Mag.negUnit _ _ _ q56)
   have q70 := Tropic.spot_intro q6 q29 16 (Scale.v (EjS 50)) 1009 rfl rfl
   have q72 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q56)
   have q75 := fun (q73 : Tropic.Good q6 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q73)
   have q81 := Tropic.Lin.ofGood _ _ false q24 true _ _ (@Tropic.spot_intro q6 q29 24 _ 1009 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q24 _) rfl)
   have q84 := Iff.refl (¬Grow (Scale.v (Playhouse.high q17).h) (Scale.v (Playhouse.high q17).G) 1)
   have q85 := And.left (Settings.on_h ((Playhouse.high q17).toSettings))
   have q86 := Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ (¬Tropic.Cmp q6 q9 q24 q7) q84 q85)
   have q88 := fun (q80 : ¬Tropic.Cmp q6 q44 q24 (Scale.v (EjS 50))) => have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 16))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q70 q80) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1009 24))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q24 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 24 _ 1009 rfl rfl) _ _ q70 q24 _
     (Tropic.spot_intro q6 q29 23 q24 1009 rfl rfl) (@Tropic.Op.subRow q6 q24 _))) _ q82 :); (Tropic.Lin.finish q6 q29 false q24 true (Tropic.Pack.spot (Nat.pow 1009 23)) (Tropic.spot_intro q6 q29 23 q24 1009 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 24)) (Tropic.Pack.spot (Nat.pow 1009 16))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 1009 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 16))) (Tropic.Pack.swap
                                                                                                (Tropic.Pack.spot (Nat.pow 1009 24))))) q83 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q86 :)
   have q89 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q88) q86
   have q90 := Tropic.Mag.weak _ _ _ q44 _ _ q70 _ _ (Tropic.spot_intro q6 q29 15 q18 1009 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v (EjS 50))) q89 (Tropic.Mag.rootMark q6 q44)
   have q91 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 23 q24 1009 rfl rfl) _ _ q70 (Classical.byContradiction q88) q86 (Tropic.Mag.rootMark q6 q44)
   have q93 := Iff.refl (¬Grow 2 (Scale.v (Playhouse.high q17).G) 1)
   have q94 := And.left (Settings.on_G ((Playhouse.high q17).toSettings))
   have q95 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 16)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1009 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 23))))))) 1009 rfl rfl
   have q97 := fun (q71 : Tropic.Cmp q6 q44 q18 q7) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 15 q18 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) q71 q75 (Tropic.Mag.rootMark q6 q44) :);
     have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 15 q18 1009 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q76) (@Tropic.checked q6 q29 _ 1009 rfl rfl) :); have q78 := (Tropic.Mag.marked _ _ _ _ _
     (Tropic.spot_intro q6 q29 15 q18 1009 rfl rfl) q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q56) _ q78 :); have q92 := (Tropic.Mag.plus _ _ _ _ q79 _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) :);
     have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 23 q24 1009 rfl rfl) (@Iff.mp _ (¬Tropic.Cmp q6 q44 q24 q7) q93 q94) q10 _ q92 q95 :);
     (Tropic.Mag.finish _ _ q96 :)
   have q98 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 15 q18 1009 rfl rfl) _ _ q70 (Tropic.Step.cost_ub _ _ q97) q75 (Tropic.Mag.twoMark q6 q67)
   have q99 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q67)
   have q100 := Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q89 q99
   have q101 := Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q98 _ q100)
   have q102 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q29 15 q18 1009 rfl rfl) _ q101 (@Tropic.checked q6 q29 _ 1009 rfl rfl)
   have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 18 q2 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) (And.right (View.range z.v)) (Tropic.Step.cmp_z _ _ _ _ q55) q102
   have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (@Tropic.Mag.negUnit q6 q29 _ (@Tropic.Mag.ofOne q6 q29 _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q68 _ q103)
   have q105 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q29 17 _ 1009 rfl rfl) _ q104 (@Tropic.checked q6 q29 _ 1009 rfl rfl)
   have q108 := Tropic.spot_intro q6 q29 14 (Playhouse.fader q17) 1009 rfl rfl
   have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q19 _ (@Tropic.spot_intro q6 q29 25 q19 1009 rfl rfl) q22 _ (@Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) q3 _
     (@Tropic.spot_intro q6 q29 27 q3 1009 rfl rfl) (@Tropic.Op.subRow q6 q3 q22))) _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 28 _ 1009 rfl rfl) q19 _ (@Tropic.spot_intro q6 q29 25 q19 1009 rfl rfl) q20 _
     (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (@Tropic.Op.subRow q6 q20 q19))
   have q112 := Tropic.spot_intro q6 q29 29 (2 * Playhouse.trim q17) 1009 rfl rfl
   have q113 := Tropic.spot_intro q6 q29 30 (Playhouse.trim q17) 1009 rfl rfl
   have q114 := Tropic.Op.scaleMul q6 2 (Playhouse.trim q17) (2 * Playhouse.trim q17) 1 2 rfl (Tropic.Op.castRow q6 2)
   have q115 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q112 _ _ q113 _ _ q114)
   have q116 := Tropic.spot_intro q6 q29 31 (3 * Params.dust (cfg z) p) 1009 rfl rfl
   have q117 := Tropic.spot_intro q6 q29 32 (Params.dust (cfg z) p) 1009 rfl rfl
   have q118 := Tropic.Op.scaleMul q6 3 (Params.dust (cfg z) p) (3 * Params.dust (cfg z) p) 1 3 rfl (Tropic.Op.castRow q6 3)
   have q119 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q116 _ _ q117 _ _ q118)
   have q120 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q23 _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) q22 _ (@Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) q20 _
     (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ (Tropic.Lin.rzPlus _ _ _ q115 _ q119)
   have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 36 _ 1009 rfl rfl) q28 _ (@Tropic.spot_intro q6 q29 37 q28 1009 rfl rfl) _ _ q117
     (@Tropic.Op.subRow q6 _ q28)) 3) _ (@Tropic.Lin.rzTimes q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 38 _ 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 39 _ 1009 rfl rfl) q28 _
     (@Tropic.spot_intro q6 q29 37 q28 1009 rfl rfl) (@Tropic.Op.subRow q6 q28 _)) 3)
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 35 _ 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 21 _ 1009 rfl rfl) _ _ q113
     (@Tropic.Op.subRow q6 _ _)) 2) _ q121
   have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ q112 _ _ q116 _ _ (@Tropic.spot_intro q6 q29 33 _ 1009 rfl rfl) rfl) _ (@Tropic.Lin.radd q6 q29 _ _
     (@Tropic.spot_intro q6 q29 34 _ 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 33 _ 1009 rfl rfl) q3 _ (@Tropic.spot_intro q6 q29 27 q3 1009 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q122
   have q124 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q111 _ q120) _ q123
   have q125 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22)
   have q126 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) q125
   have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 1009 26)) q126 2
   have q128 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q124) _ q127
   have q130 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 q23 _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) q22 _ (Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) q20 _
     (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (@Tropic.Op.subRow q6 q20 q22)))
   have q131 := Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) rfl
   have q139 := Tropic.spot_intro q6 q29 34 (Tropic.Op.sub q6 q3 (2 * Playhouse.trim q17 + 3 * Params.dust (cfg z) p)) 1009 rfl rfl
   have q140 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 (2 * Playhouse.trim q17 + 3 * Params.dust (cfg z) p))) (@Tropic.Op.leSub q6 q3 _) l
   have q144 := And.right (@And.right _ _ (@And.right _ _ (@Playhouse.weather q17 qi2)))
   have q145 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Playhouse.trim q17) (q21 ^ 100)) :) (@Tropic.Op.eqSub q6 _ _) (And.left q144)
   have q146 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q6 q29 35 _ 1009 rfl rfl) (Tropic.Step.of_zero _ _ true q145)
   have q147 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 35))) q146 2
   have q148 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Params.dust (cfg z) p) q28)) (Tropic.Op.leSub q6 (Params.dust (cfg z) p) q28) (@And.left _ _ (@And.right _ _ (@Params.dust_fine qi1 _ p)))
   have q149 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q6 q29 36 _ 1009 rfl rfl) q148
   have q150 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 36))) q149 3
   have q152 := Tropic.spot_intro q6 q29 41 (hnatCast (Playhouse.n q17)) 1009 rfl rfl
   have q154 := Iff.refl (¬Grow (Scale.v (cfg z).sharp) (hnatCast (cfg z).T) 1)
   have q155 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (hnatCast (Playhouse.high q17).T) q7) q154 (And.left (Settings.bounds ((cfg z).toSettings)))
   have q157 := fun (q153 : (Tropic.Good q6 false false (hnatCast (Playhouse.high q17).T ^ 4) :)) => have q156 := (@Iff.mp (Tropic.Good q6 false false (hnatCast (Playhouse.high q17).T ^ 4) :) (Tropic.Good q6 false false (hnatCast
     (Playhouse.high q17).T)) (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q153 :); (Tropic.Step.cmp_z _ _ _ _ q155 q156 :)
   have q158 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q2 _ q56) 5
   have q160 := Tropic.Mag.ofInv _ _ _ _ q152 _ _ (@Tropic.spot_intro q6 q29 39 _ 1009 rfl rfl) rfl (@Tropic.Step.cmp_z q6 q2 _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (Settings.bounds ((cfg z).toSettings)))))
   have q161 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q160)
   have q163 := Tropic.Mag.ofUnit _ _ q2 _ (@Tropic.Mag.negUnit q6 q29 _ (@Tropic.Mag.ofPow q6 q29 _ _ (@Tropic.spot_intro q6 q29 42 _ 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 40 _ 1009 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q6 q2 _ q7 q155)))
   have q164 := Tropic.Mag.plus _ _ _ _ q163 _ (@Tropic.Mag.times q6 q29 q2 _ (@Tropic.Mag.strong q6 q29 q2 q2 q7 _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 42 _ 1009 rfl rfl) q155 q10) 4)
   have q170 := Tropic.Lin.ofGood _ _ false q20 true _ _ (Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) rfl
   have q178 := Tropic.spot_intro q6 q29 40 ((hnatCast (Playhouse.high q17).T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 1009 rfl rfl
   have q179 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (hnatCast (Playhouse.n q17)) (hnatCast (Playhouse.high q17).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (Settings.bounds ((cfg z).toSettings)))
   have q180 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 41)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 40)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 1009 0)) 5) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 41))
     (Tropic.Pack.spot (Nat.pow 1009 39)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 42)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 40)))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) 4)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 39)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1009 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 19)))))))) 1009 rfl rfl
   have q185 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q28 q27⁻¹)) (@Tropic.Op.leSub q6 q28 _) (@And.right _ _ (@And.right _ _ (@Params.dust_fine qi1 _ p)))
   have q186 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q6 q29 38 _ 1009 rfl rfl) q185
   have q187 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 38))) q186 3
   have q209 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
   have q210 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 55) q14 q7) (@Iff.refl _) q209
   have q211 := Tropic.Mag.strong _ _ q67 _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) q210 q10
   have q214 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) (Tropic.Op.subRow q6 q11 q14)
   have q215 := Tropic.Lin.rzPlus _ _ _ q214 _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 11 _ 1009 rfl rfl) q15 _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) q11 _
     (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) (@Tropic.Op.subRow q6 q11 q15)))
   have q216 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q29 _ (@Tropic.Lin.radd q6 q29 _ _ (@Tropic.spot_intro q6 q29 13 _ 1009 rfl rfl) q14 _ (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) _ _ q108
     (@Tropic.Op.subRow q6 _ q14))) _ q215
   have q218 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q14) (@And.left _ _ (@Playhouse.weather q17 qi2)))
   have q219 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q6 q29 13 _ 1009 rfl rfl) q218
   have q222 := fun (q220 : ¬Tropic.Good q6 true false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q22 q15) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q220)
   have q223 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) (Classical.byContradiction q222)
   have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1009 4)) q223 (Tropic.Pack.spot (Nat.pow 1009 11)) (@Tropic.Lin.ofGood q6 q29 _ q16 _ _ _ (@Tropic.spot_intro q6 q29 11 _ 1009 rfl rfl) (Tropic.Step.of_zero _ _ false q36))
   have q225 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1009 13)) q219 _ q224
   have q237 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 1009 0)) 101) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1009 14)) (Tropic.Pack.spot (Nat.pow 1009 20)))) 100) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 20)) 100) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 21))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) 99) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1009 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 1)))) 100)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 12)))) 100)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 22)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1009 19))))))))) 1009 rfl rfl
   have q239 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q67)
   have q240 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q29 10 _ 1009 rfl rfl) q239
   have q241 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
   have q242 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 50) (Ej 55) q7) (@Iff.refl _) q241
   have q243 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 9 (Ej 55) 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 10 _ 1009 rfl rfl) (Tropic.Step.cost_lb q6 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q242) (Tropic.Mag.twoMark q6 q67)
   have q244 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q56) _ (Tropic.Mag.plus _ _ _ _ q240 _ q243)
   have q245 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 9))))))) 1009 rfl rfl
   have q246 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 9 (Ej 55) 1009 rfl rfl) q242 q10 _ q244 q245
   have q252 := Tropic.spot_intro q6 q29 11 (Tropic.Op.sub q6 q11 q15) 1009 rfl rfl
   have q253 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q252 (Tropic.Step.of_zero _ _ true q36)
   have q256 := @Iff.mp _ (Tropic.Good q6 true true q16) (Tropic.Op.leSub q6 q11 q14) (@And.left _ _ (@Ej_trigger _))
   have q257 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) q256
   have q258 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 12))) q257 (Tropic.Pack.spot (Nat.pow 1009 11)) q37
   have q262 := fun (q255 : ¬Tropic.Promo q6 true q15 q14) => have q259 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) q255 :); have q260 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q6 q29 _ q15 _ q215) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 1))) q259 :);
     (Tropic.Lin.finish q6 q29 true q15 true (Tropic.Pack.spot (Nat.pow 1009 4)) (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 1009 12)) (Tropic.Pack.spot (Nat.pow 1009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 11)) (Tropic.Pack.spot
        (Nat.pow 1009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 12))) (Tropic.Pack.spot
        (Nat.pow 1009 11)))) (Tropic.Lin.plus _ _ _ _ _ q260 _ q258) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q22 q15) (@And.left _ _ (@Q_large _))) :)
   have q263 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q262)
   have q269 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1009 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 4)))))))) 1009 rfl rfl
   have q271 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
   have q272 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Ej 17) q7) (@Iff.refl _) q271
   have q273 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 5 (Ej 17) 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 6 _ 1009 rfl rfl) (Tropic.Step.cost_lb q6 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q272) q46
   have q274 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 _ _ _ (@Tropic.spot_intro q6 q29 6 _ 1009 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ q273
   have q275 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q56) _ q274
   have q276 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 5))))))) 1009 rfl rfl
   have q277 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 5 (Ej 17) 1009 rfl rfl) q272 q10 _ q275 q276
   have q278 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
   have q279 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 17) (Ej 50) q7) (@Iff.refl _) q278
   have q280 := Tropic.Mag.weak _ _ _ q44 _ _ (Tropic.spot_intro q6 q29 7 (Ej 50) 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 8 _ 1009 rfl rfl) (Tropic.Step.cost_lb q6 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q279) q46
   have q281 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q29 _ _ _ (@Tropic.spot_intro q6 q29 8 _ 1009 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q12)) _ q280
   have q282 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q56) _ q281
   have q283 := Tropic.checked q6 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 7))))))) 1009 rfl rfl
   have q284 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 7 (Ej 50) 1009 rfl rfl) q279 q10 _ q282 q283
   have q286 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ q56) _ (@Tropic.Mag.plus q6 q29 _ _ (@Tropic.Mag.marked q6 q29 _ _ _ (@Tropic.spot_intro q6 q29 10 _ 1009 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q11 q13)) _
     (@Tropic.Mag.weak q6 q29 _ q44 _ _ (Tropic.spot_intro q6 q29 9 (Ej 55) 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 10 _ 1009 rfl rfl) (Tropic.Step.cost_lb q6 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q242) q46))
   have q287 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 9 (Ej 55) 1009 rfl rfl) q242 q10 _ q286 q245
   have q289 := fun (q1 : ¬AlmostLE q2 q3 0) => have q52 := (fun (q51 : ¬Tropic.Cmp q6 q2 q7 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q51) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (Classical.byContradiction q52) q10 q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q29 _ _ (@Tropic.Mag.ofUnit q6 q29 _ _ (@Tropic.Mag.ofOne q6 q29 _
     (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl))) 101) _ q106 :); have q134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q10 :); have q136 := (fun (q129 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q20 q19)) =>
     have q132 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) (Tropic.Op.maxComp q6 q19 q22 q129) :); have q133 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1009 26)) q131
     (Tropic.Pack.spot (Nat.pow 1009 22)) q132 :); (Tropic.Lin.finish q6 q29 false q20 false (Tropic.Pack.spot (Nat.pow 1009 19)) (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 22)) (Tropic.Pack.spot (Nat.pow 1009 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 19))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 26)) (Tropic.Pack.spot
     (Nat.pow 1009 22)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q133) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q134 :) :); have q137 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q136) :);
     have q138 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q6 q29 28 _ 1009 rfl rfl) q137 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 28))) q138 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1009 34))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q139 q140) :); have q159 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl)
     (Classical.byContradiction q52) q10 (Tropic.Mag.rootMark q6 q2) :); have q162 := (Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.plus _ _ _ _ q159 _ q161) :); have q167 := (fun (q165 : Tropic.Good q6 false false q23) =>
     Tropic.Lin.finish q6 q29 false q20 false (Tropic.Pack.spot (Nat.pow 1009 19)) (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 22))
     (Tropic.Pack.spot (Nat.pow 1009 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 19))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 26)) (Tropic.Pack.spot (Nat.pow 1009 22)))) (@Tropic.Lin.plus q6 q29 _ q20 _ q130 _
     (@Tropic.Lin.plus q6 q29 _ q20 _ q131 _ (@Tropic.Lin.ofGood q6 q29 _ q20 _ q23 _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) q165))) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q134 :); have q175 := (fun
     (q169 : ¬Tropic.Cmp q6 q44 q20 q23) => have q171 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) q169 :); have q172 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1009 26))) q170 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 22))) q171 :); have q173 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q29 _ q20 _ (@Tropic.Lin.radd q6 q29 q23 _
     (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) q22 _ (Tropic.spot_intro q6 q29 26 q22 1009 rfl rfl) q20 _ (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (@Tropic.Op.subRow q6 q20 q22))) _ q172 :);
     (Tropic.Lin.finish q6 q29 false q20 true (Tropic.Pack.spot (Nat.pow 1009 19)) (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 22)) (Tropic.Pack.spot
     (Nat.pow 1009 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 22))))) q173 0
     (@Tropic.checked q6 q29 _ 1009 rfl rfl) q134 :) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) (Classical.byContradiction q175) q134
     (Tropic.Mag.twoMark q6 q2) :); have q182 := (fun (q151 : Tropic.Cmp q6 q44 q23 q27⁻¹) => have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) _ _
     (@Tropic.spot_intro q6 q29 39 _ 1009 rfl rfl) q151 q167 (Tropic.Mag.twoMark q6 q2) :); have q177 := (Tropic.Mag.plus _ _ _ _ q164 _ (Tropic.Mag.plus _ _ _ _ q168 _ q176) :);
     have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ q178 _ _ q152 q179 q157 _ (Tropic.Mag.plus _ _ _ _ q162 _ q177) q180 :); (Tropic.Mag.finish _ _ q181 :) :); have q183 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q6 q29 39 _ 1009 rfl rfl) q182 :); have q184 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 39))) q183 3 :); have q188 := (Tropic.Lin.plus _ _ _ _ _ q150 _
     (Tropic.Lin.plus _ _ _ _ _ q184 _ q187) :); have q196 := (fun (q191 : Tropic.Good q6 true true q23) => have q192 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q6 q19 q22) q191 :);
     have q193 := (Tropic.Lin.ofGood _ _ false q20 false _ _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) q192 :); have q194 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 1009 26)) q131 (Tropic.Pack.spot
     (Nat.pow 1009 22)) q193 :); (Tropic.Lin.finish q6 q29 false q20 false (Tropic.Pack.spot (Nat.pow 1009 19)) (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1009 22)) (Tropic.Pack.spot (Nat.pow 1009 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 19))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 26)) (Tropic.Pack.spot (Nat.pow 1009 22))))
     (Tropic.Lin.plus _ _ _ _ _ q130 _ q194) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q134 :) :); have q198 := (fun (q110 : (¬Tropic.Cmp q6 q44 q23 (q21 ^ 100) :)) => have q142 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (@Tropic.spot_intro q6 q29 21 _ 1009 rfl rfl) q110 :); have q143 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 21))) q142 2 :); have q189 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q143 _ q147) _ q188 :); have q190 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q128 _ q141) _ q189 :); (Tropic.Lin.finish q6 q29 true q23 true (Tropic.Pack.spot (Nat.pow 1009 22))
     (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 1009 25)) (Tropic.Pack.spot (Nat.pow 1009 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 28)) (Tropic.Pack.spot (Nat.pow 1009 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 22)) (Tropic.Pack.spot (Nat.pow 1009 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1009 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 30)) 2))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 32)) 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 29)) (Tropic.Pack.spot (Nat.pow 1009 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 34))
     (Tropic.Pack.spot (Nat.pow 1009 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 27))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 35)) (Tropic.Pack.spot
     (Nat.pow 1009 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 30)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 36)) (Tropic.Pack.spot (Nat.pow 1009 37)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 32)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 38)) (Tropic.Pack.spot (Nat.pow 1009 39))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1009 37)))) 3))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 1009 26)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 34)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 21))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 35))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 36))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 39))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1009 38))) 3))))) q190 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q196 :) :); have q201 := (fun (q109 : Tropic.Good q6 false false (Playhouse.fader q17)) => have q199 := (@Iff.mpr (Tropic.Good q6 false false (q21 ^ 100) :)
     (Tropic.Good q6 false false q21) (@Tropic.Step.pow_zero_link q6 q21 _ 99 rfl) (@Iff.mpr _ _ (@Tropic.Step.inv_good q6 _ q21 rfl _ _) q109) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q167 q199 :) :);
     have q202 := (Tropic.Mag.ofInv _ _ _ _ q108 _ _ (Tropic.spot_intro q6 q29 20 q21 1009 rfl rfl) rfl q201 :); have q203 := (Tropic.Mag.ofUnit _ _ q67 _ (Tropic.Mag.negUnit _ _ _ q202) :); have q206 := (fun
     (q204 : Tropic.Good q6 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q198) q167 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q21 _ 99 rfl) q204) :); have q207 := (Tropic.Mag.ofPow _ _ _ _
     (Tropic.spot_intro q6 q29 20 q21 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 21 _ 1009 rfl rfl) _ rfl q206 :); have q208 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q203 100) _ (Tropic.Mag.ofUnit _ _ q67 _ q207) :);
     have q248 := (fun (q50 : Tropic.Cmp q6 q44 q14 q16) => have q212 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q211 99) _ (@Tropic.Mag.times q6 q29 q67 _ (@Tropic.Mag.weak q6 q29 q67 q44 q14 _
     (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) q16 _ (Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) q50 (@Tropic.Step.cmp_z q6 _ q14 q7 q210) (Tropic.Mag.twoMark q6 q67)) 100) :); have q229 := (fun
     (q226 : Tropic.Good q6 true false q16) => have q227 := (Tropic.Step.sign_zero _ _ q226 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q11 q14) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q50
     (Tropic.Step.cmp_z _ _ _ _ q210) q227 :) :); have q231 := (fun (q213 : ¬Tropic.Promo q6 true q16 (Playhouse.fader q17)) => have q217 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q216) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 1009 14))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q108 q213) :); (Tropic.Lin.finish q6 q29 true q16 false (Tropic.Pack.spot (Nat.pow 1009 12)) (Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 13)) (Tropic.Pack.spot (Nat.pow 1009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 14)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 12)) (Tropic.Pack.spot (Nat.pow 1009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 11)) (Tropic.Pack.spot (Nat.pow 1009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 14)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 1009 13)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 4)) (Tropic.Pack.spot (Nat.pow 1009 11))))) (Tropic.Lin.plus _ _ _ _ _ q217 _ q225) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q229 :) :);
     have q232 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q231) :); have q233 := (Tropic.Step.cmp_link _ _ _ _ q50 (Tropic.Step.cmp_z _ _ _ _ q210) :); have q234 := (Tropic.Mag.weak _ _ _ q44 _ _
     (Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) _ _ q108 q232 q233 (Tropic.Mag.twoMark q6 q67) :); have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q234 100) _ (@Tropic.Mag.plus q6 q29 q67 _
     (@Tropic.Mag.weak q6 q29 q67 q44 q23 _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) _ _ (@Tropic.spot_intro q6 q29 21 _ 1009 rfl rfl) (Classical.byContradiction q198) q167 (Tropic.Mag.twoMark q6 q67)) _
     (@Tropic.Mag.weak q6 q29 q67 q44 q20 _ (Tropic.spot_intro q6 q29 19 q20 1009 rfl rfl) q23 _ (Tropic.spot_intro q6 q29 22 q23 1009 rfl rfl) (Classical.byContradiction q175) q134 (Tropic.Mag.twoMark q6 q67))) :);
     have q236 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q208) _ (Tropic.Mag.plus _ _ _ _ q212 _ q235) :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) q210 q10 _ q236 q237 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q238 q246) :) :); have q249 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q6 q29 12 q16 1009 rfl rfl) q248 :); have q250 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q49) (Tropic.Pack.spot (Nat.pow 1009 12)) q249 :); have q265 := (fun
     (q48 : ¬Tropic.Cmp q6 q44 q14 q15) => have q251 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) q48 :); have q254 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 1009 4))) q251 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 11))) q253 :); (Tropic.Lin.finish q6 q29 true q14 true (Tropic.Pack.spot (Nat.pow 1009 1)) (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 12)) (Tropic.Pack.spot (Nat.pow 1009 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 1009 11)) (Tropic.Pack.spot (Nat.pow 1009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 3))))) (Tropic.Pack.spot (Nat.pow 1009 12))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 1009 11))))) (Tropic.Lin.plus _ _ _ _ _ q250 _ q254) 0 (@Tropic.checked q6 q29 _ 1009 rfl rfl) q263 :) :);
     have q266 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) _ _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) (Classical.byContradiction q265) (Tropic.Step.cmp_z _ _ _ _ q210) q46 :);
     have q267 := (Tropic.Mag.plus _ _ _ _ q266 _ (@Tropic.Mag.weak q6 q29 _ q44 q15 _ (Tropic.spot_intro q6 q29 4 q15 1009 rfl rfl) q11 _ (Tropic.spot_intro q6 q29 3 q11 1009 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q43) q46) :);
     have q268 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q47 _ q267) :); have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q29 0 q7 1009 rfl rfl) _ _
     (Tropic.spot_intro q6 q29 1 q14 1009 rfl rfl) q210 q10 _ q268 q269 :); have q285 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q270 q277) q284 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q285 q287) :)
   exact Classical.byContradiction q289)

end Run

end OAI.NumberTheory.EllipticRank.Casting
