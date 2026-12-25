-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Tonal
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Waveband
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Dyestuff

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

namespace Run.Bench
variable [PrismAPI] {z : Run} {p : HPrime}
    (b : z.Bench) (D : z.specimen p b.x)

set_option maxHeartbeats 4000000 in
lemma wave_diff {f g h} (e : b.dye h = b.dye f - b.dye g) :
    z.wave D h = z.wave D f - z.wave D g := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {p : Nat.Primes} (capture : (p : Nat.Primes) → Atlas P.toStationField p P.dial.n P.bar) (capture_1 : Shape (Production.frame P).g)
     (capture_2 : Bundle (Production.frame P).C capture_1) {h f g : Shape.Hom capture_1 S}, Production.Panel.dye capture_2 F h = Production.Panel.dye capture_2 F f - Production.Panel.dye capture_2 F g → ∀ (D : Production.Trial P
     (capture p) capture_2 (Production.Panel.Seats F)), let A := capture p; Production.Panel.wave F D h = Atlas.vecSub (Production.Panel.wave F D f) (Production.Panel.wave F D g) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q9 := (Playhouse.showing q5 z.v).p
      let q12 := fixed Frame
      let q18 := Input.shapes (Playhouse.input q5 z.v)
      let q27 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)
      have q28 := thePanel._proof_3 q5 z.v
      have q29 := piPresent q5 z.v
      have q30 := thePanel._proof_6 q5 z.v
      let q35 := sceneOf q6
      let q48 := Params.atlases (cfg z)
      let q49 := Params.maps (cfg z)
      let q71 := Input.shapes (feed z)
      let q88 := Input.Map (feed z) b.R (String z)
      have q115 := @Swab._proof_2 z
      have q116 := @Swab._proof_5 z
      have q117 := @Swab._proof_6 z
      have q121 := Wire.instSub._proof_1 (Swab b) (dye b f) (dye b g)
      have q143 := specimen._proof_1 z
      have q144 := specimen._proof_4 z
      have q145 := specimen._proof_5 z
      let q146 := @thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production)
        (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q143) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q144) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q145)
      have q158 := wave._proof_1 z
      have q159 := wave._proof_4 z
      have q160 := wave._proof_5 z
      let q166 := (cfg z).L
      have q167 := @Params.instSubElVec._proof_1 qi1 (cfg z) p q166 (cell z D) (wave z D f) (wave z D g)
      let q187 := Params.vec (cfg z) (cell z D) q166
      have q219 := fun (q1 : ShelfModel.Stage) => have q217 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q215 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q9) _ q10 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q11 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q13 :); have q214 := (fun (q15 : Reidx q7.stage) (q16 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q15.run i)))).g) (q17 : Rep q15.stage
        (String z).val q16) => have q212 := (fun (q19 : Reidx q15.stage) (q20 : ∀ (i : ShelfModel.Sample), q16 (q19.run i) = q16 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q15.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q18 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q16 (q19.run i)) q21 (@Rep.reidx _ q18 _ _ q16 q17 q19) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q22 :); have q211 := (fun
        (q24 : Reidx q19.stage) (q25 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q15.run (q19.run (q24.run i))))) (q16 (q19.run (q24.run i)))) (q26 : @Rep q24.stage q27 (fun i => Production.Panel (q2 (q7.run (q15.run (q19.run
        (q24.run i))))) (q16 (q19.run (q24.run i)))) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ =>
        Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q28) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q29) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q30)) q25) => have q209 := (fun (q31 : Reidx q24.stage) (q32 : ∀ (i : ShelfModel.Sample), q25 (q31.run i) = q25 (q31.run i)) =>
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q7) q15) q19) q24) q31)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q35 _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run i)))))).toScenery)
        (@Transfer.Prog.models_empty q31.stage) q36 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q35) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _
        (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run i)))))).toStationField) (@Transfer.Prog.models_empty q31.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q35) _ q37 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run i)))))).dial.n) q39 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_6 q35) _ q37 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run i)))))).bar) q41 q42 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q43 :); have q207 := (fun (q33 : ShelfModel.Sample → Nat.Primes) (q34 : Rep q31.stage p q33) => have q206 := (fun
        (q45 : Reidx q31.stage) (q46 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run i))))))).toStationField p (q2 (q7.run (q15.run (q19.run (q24.run (q31.run
        (q45.run i))))))).dial.n (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run i))))))).bar) (q47 : Rep q45.stage q49 q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q15.run
        (q19.run (q24.run (q31.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) q24) q31) q45) :);
        have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q35 _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run
        (q45.run i))))))).toScenery) (@Transfer.Prog.models_empty q45.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q35) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run i))))))).toStationField) (@Transfer.Prog.models_empty q45.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run i))))))).dial.n) q54 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q35) _ q52) :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run i))))))).bar) q55 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q35) _ q52) :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q48 _ q49 _ q46 q56 q47 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q33 (q45.run i)) q57
        (Rep.reidx q34 q45) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.atlas._proof_1 qi1 (cfg z) p) _ q58 :); have q60 := (Transfer.tr_eq _ _ (Params.atlas (cfg z) p) (Params.atlas (cfg z) p) _ _ q59 q59 :);
        have q81 := (Rep.reidx (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q16 q17 q19) q24) q31) q45 :); have q205 := (fun (q61 : Reidx q45.stage) (q62 : ∀ (i : ShelfModel.Sample), q46 (q61.run i) (q33 (q45.run
        (q61.run i))) = q46 (q61.run i) (q33 (q45.run (q61.run i)))) => have q63 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q15) q19) q24) q31) q45) q61 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run i)))))))) (@Transfer.Prog.models_empty q61.stage) q63 :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q31.run
        (q45.run (q61.run i))))))))) (@Transfer.Prog.models_empty q61.stage) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q66 :); have q204 := (fun (q68 : Reidx q61.stage)
        (q69 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run i)))))))))).g) (q70 : Rep q68.stage b.R.val q69) => have q72 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run i)))))))))) (@Transfer.Prog.models_empty q68.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q12
        (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ q63 q68))) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q71 _ b.R.val _ q69 q72 q70 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q73 :); have q113 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _
        (@Rep.reidx _ q27 _ _ q25 q26 q31) q45) q61) q68 :); have q131 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q45) q61) q68 :); have q203 := (fun (q75 : Reidx q68.stage) (q76 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q7.run
        (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run i))))))))))).C (q69 (q75.run i))) (q77 : Rep q75.stage b.x q76) => have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q63 q68) q75)) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _
        ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run i))))))))))) (@Transfer.Prog.models_empty q75.stage) q78 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q71 _ b.R.val _ (fun i => q69 (q75.run i)) q79 (@Rep.reidx _ q71 _ _ q69 q70 q75) :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q81 q61) q68) q75 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q71 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run i)))))))) q80 q82 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q83 :);
        have q202 := (fun (q85 : Reidx q75.stage) (q86 : (i : ShelfModel.Sample) → Shape.Hom (q69 (q75.run (q85.run i))) (q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run i)))))))))) (q87 : Rep q85.stage h q86) =>
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run i))))))))))) (@Transfer.Prog.models_empty q85.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q63 q68) q75) q85) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run i)))))))))))) (@Transfer.Prog.models_empty q85.stage) q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q71 _ b.R.val _ (fun i => q69 (q75.run (q85.run i))) q91 (@Rep.reidx _ q71 _ _ _ (@Rep.reidx _ q71 _ _ q69 q70 q75) q85) :); have q93 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q71 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run i))))))))) q92 (@Rep.reidx _ q18 _ _ _ q82 q85) :); have q94 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q93 :); have q135 := (Rep.reidx (@Rep.reidx _ q48 _ q49 _ (@Rep.reidx _ q48 _ q49 _ (@Rep.reidx _ q48 _ q49 q46 q47 q61) q68) q75) q85 :); have q201 := (fun (q95 : Reidx q85.stage)
        (q96 : (i : ShelfModel.Sample) → Shape.Hom (q69 (q75.run (q85.run (q95.run i)))) (q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run i))))))))))) (q97 : Rep q95.stage f q96) =>
        have q98 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q63 q68) q75) q85) q95 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q15.run (q19.run
        (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run i)))))))))))) (@Transfer.Prog.models_empty q95.stage) q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q99 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Frame) q12 _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run i)))))))))))))
        (@Transfer.Prog.models_empty q95.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q71 _ b.R.val _ (fun i => q69 (q75.run (q85.run (q95.run i)))) q101 (@Rep.reidx _ q71 _ _ _ (@Rep.reidx _ q71 _ _ _
        (@Rep.reidx _ q71 _ _ q69 q70 q75) q85) q95) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q71 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run
        (q95.run i)))))))))) q102 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ q82 q85) q95) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q103 :); have q114 := (Rep.reidx (Rep.reidx
        (Rep.reidx q113 q75) q85) q95 :); have q132 := (Rep.reidx (Rep.reidx (Rep.reidx q131 q75) q85) q95 :); have q200 := (fun (q105 : Reidx q95.stage) (q106 : (i : ShelfModel.Sample) → Shape.Hom (q69 (q75.run (q85.run (q95.run
        (q105.run i))))) (q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i)))))))))))) (q107 : Rep q105.stage g q106) => have q108 := (Rep.reidx (@Rep.reidx _ q71 _ _ _ (@Rep.reidx _ q71 _ _ _
        (@Rep.reidx _ q71 _ _ q69 q70 q75) q85) q95) q105 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run
        (q95.run (q105.run i))))))))))))) (@Transfer.Prog.models_empty q105.stage) (@Rep.reidx _ q4 _ _ _ q98 q105) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q71 _ b.R.val _ (fun i => q69
        (q75.run (q85.run (q95.run (q105.run i))))) q109 q108 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q76 (q85.run (q95.run (q105.run i)))) q110
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q76 q77 q85) q95) q105) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16
        (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))))) q111 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ q82 q85) q95) q105) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.2 ρ.2) q27 _ (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g)
        (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q115) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q116) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q117)) _ (fun i => q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))) q112
        (Rep.reidx q114 q105) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q88 _ h _ (fun i => q86 (q95.run (q105.run i))) q118 (@Rep.reidx _ q88 _ h _ (@Rep.reidx _ q88 _ h q86 q87 q95) q105) :);
        have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b h) _ q119 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@Swab._proof_7 z b) _ q118 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => StdWire)
        (fixed StdWire) _ (Swab b) _ (fun i => { G := Production.Panel.Swab (q76 (q85.run (q95.run (q105.run i)))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))), group := Pi.addCommGroup })
        (@Transfer.Prog.models_empty q105.stage) q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b f) _ (@Transfer.Prog.models_push _ _ _ q88 _ f _ _ q118 (@Rep.reidx _ q88 _ f q96 q97 q105)) :);
        have q125 := (@Transfer.Prog.models_push q105.stage ((_ : PUnit.{1}) × StdWire) (fun ρ => ρ.2.G) (Wire.G (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (dye b f) (fun i =>
        ⟨PUnit.unit, { G := Production.Panel.Swab (q76 (q85.run (q95.run (q105.run i)))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))), group := Pi.addCommGroup }⟩) (fun i => Production.Panel.dye
        (q76 (q85.run (q95.run (q105.run i)))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))) (q96 (q105.run i))) q123 q124 :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b g) _
        (@Transfer.Prog.models_push _ _ _ q88 _ g _ q106 q118 q107) :); have q127 := (@Transfer.Prog.models_push q105.stage ((ρ : (_ : PUnit.{1}) × StdWire) × ρ.2.G) (fun ρ => ρ.1.2.G) (Wire.G (Swab b)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StdWire) (fun ρ => ρ.2.G) (Wire.G (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (dye b f)) (dye b g) (fun i =>
        ⟨⟨PUnit.unit, { G := Production.Panel.Swab (q76 (q85.run (q95.run (q105.run i)))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))), group := Pi.addCommGroup }⟩, Production.Panel.dye (q76
        (q85.run (q95.run (q105.run i)))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))) (q96 (q105.run i))⟩) (fun i => Production.Panel.dye (q76 (q85.run (q95.run (q105.run i)))) (q25 (q31.run
        (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run i))))))))) (q106 i)) q125 q126 :); have q128 := (Transfer.tr_eq _ _ (dye b h) _ _ _ q120 (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q127) :); have q199 := (fun
        (q129 : Reidx q105.stage) (q130 : ∀ (i : ShelfModel.Sample), Production.Panel.dye (q76 (q85.run (q95.run (q105.run (q129.run i))))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i))))))))))
        (q86 (q95.run (q105.run (q129.run i)))) = Production.Panel.dye (q76 (q85.run (q95.run (q105.run (q129.run i))))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i)))))))))) (q96 (q105.run
        (q129.run i))) - Production.Panel.dye (q76 (q85.run (q95.run (q105.run (q129.run i))))) (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i)))))))))) (q106 (q129.run i))) =>
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i))))))))))))))
        (@Transfer.Prog.models_empty q129.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q98 q105) q129) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q33 (q45.run (q61.run (q68.run
        (q75.run (q85.run (q95.run (q105.run (q129.run i))))))))) q133 (Rep.reidx (Rep.reidx q132 q105) q129) :); have q136 := (Rep.reidx (Rep.reidx (Rep.reidx q135 q95) q105) q129 :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q48 _ q49 _ (fun i => q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i)))))))) q134 q136 :); have q138 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.1.1.2).g) q71 _ b.R.val _ (fun i => q69 (q75.run (q85.run (q95.run (q105.run (q129.run i)))))) q137 (@Rep.reidx _ q71 _ _ _ q108 q129) :); have q139 := (Rep.reidx (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q76 q77 q85) q95) q105) q129 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q76 (q85.run (q95.run
        (q105.run (q129.run i))))) q138 q139 :); have q141 := (Rep.reidx (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ q82 q85) q95) q105) q129 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i)))))))))))) q140 q141 :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.2) q27 _ q146 _ (fun i => q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run i)))))))))) q142
        (@Rep.reidx _ q27 _ _ _ (Rep.reidx q114 q105) q129) :); have q148 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2 (Production.Panel.Seats ρ.2)) _ _ q147 :);
        have q197 := (fun (q149 : Reidx q129.stage) (q150 : (i : ShelfModel.Sample) → Production.Trial (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))))))))) (q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i)))))))) (q33 (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))) (q76 (q85.run
        (q95.run (q105.run (q129.run (q149.run i)))))) (Production.Panel.Seats (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))) (q151 : Rep q149.stage D q150) =>
        have q152 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))))))))) (@Transfer.Prog.models_empty q149.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q98 q105) q129) q149) :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q33 (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i)))))))))) q152 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q132 q105) q129) q149) :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q48 _ q49 _ (fun i => q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))) q153 (@Rep.reidx _ q48 _ q49 _ q136 q149) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q71 _ b.R.val _ (fun i => q69 (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))) q154 (@Rep.reidx _ q71 _ _ _ (@Rep.reidx _ q71 _ _ _ q108 q129) q149) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run
        (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))) q155 (@Rep.reidx _ q18 _ _ _ q141 q149) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q76 (q85.run (q95.run (q105.run (q129.run (q149.run i)))))) q156 (@Rep.reidx _ _ _ b.x _ q139 q149) :); have q161 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Panel ρ.1.1.1.1.1.2 ρ.1.2) q27 _ (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ =>
        Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q18
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q158) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q18 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q159) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q18 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q160)) _ (fun i => q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))) q157
        (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q114 q105) q129) q149) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2
        (Production.Panel.Seats ρ.2)) (specimen z p b.x) _ D _ q150 q161 q151 :); have q163 := (Rep.reidx (@Rep.reidx _ q88 _ h _ (@Rep.reidx _ q88 _ h _ (@Rep.reidx _ q88 _ h q86 q87 q95) q105) q129) q149 :);
        have q164 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) q88 _ h _ (fun i => q86 (q95.run (q105.run (q129.run (q149.run i))))) q162 q163 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _
        (@wave._proof_6 qi1 z b.R b.x p D h) _ q164 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run
        (q105.run (q129.run (q149.run i))))))))))))))) (@Transfer.Prog.models_empty q149.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q98 q105) q129) q149) :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q35 _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run
        (q105.run (q129.run (q149.run i))))))))))))))).toScenery) (@Transfer.Prog.models_empty q149.stage) q169 :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q35) _ q170 :); have q172 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))))))))).toStationField) (@Transfer.Prog.models_empty q149.stage) q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q33 (q45.run (q61.run (q68.run (q75.run (q85.run
        (q95.run (q105.run (q129.run (q149.run i)))))))))) q172 (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q132 q105) q129) q149) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run
        (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).dial.n) q173 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q35) _ q170) :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))))))))).bar) q174 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q35) _ q170) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q48 _ q49 _ (fun i =>
        q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))) q175 (@Rep.reidx _ q48 _ q49 _ q136 q149) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q166 _
        (fun i => (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).L) q176 (@Transfer.Prog.rep_readType _ _ _ _ _ q170) :);
        have q178 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q76 (q85.run (q95.run (q105.run (q129.run (q149.run i)))))) q155 (@Rep.reidx _ _ _ b.x _ q139 q149) :);
        have q179 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q18 _ ((String z).val) _ (fun i => q16 (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))))))) q178 (Rep.reidx q141 q149) :); have q180 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (Rep.reidx q114 q105) q129) q149 :); have q181 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Panel ρ.1.1.1.1.1.2 ρ.2) q27 _ q146 _ (fun i => q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))) q179 q180 :); have q182 := (Transfer.Prog.models_push _
        (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2 (Production.Panel.Seats ρ.2)) (specimen z p b.x) _ D _ q150 q181 q151 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _
        (@cell._proof_1 qi1 z b.R p b.x D) _ q182 :); have q184 := (@Transfer.Prog.models_push q149.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (Params.chip (cfg z) p) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q48 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q49) q166) (cell z D) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run
        (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).toStationField⟩, q33 (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i)))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run
        (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).dial.n⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))))))))).bar⟩, q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run
        (q105.run (q129.run (q149.run i))))))))))))))).L⟩) (fun i => (q150 i).c) q177 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) q88 _ f _ (fun i => q96 (q105.run (q129.run
        (q149.run i)))) q162 (@Rep.reidx _ q88 _ f _ (@Rep.reidx _ q88 _ f _ (@Rep.reidx _ q88 _ f q96 q97 q105) q129) q149) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@wave._proof_6 qi1 z b.R b.x p D f) _ q185 :);
        have q188 := (@Transfer.Prog.models_push q149.stage ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q187 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) (Params.chip (cfg z) p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q48 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q49) q166) (cell z D)) (wave z D f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2
        (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).toStationField⟩, q33 (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run
        (q129.run (q149.run i)))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).dial.n⟩, (q2 (q7.run (q15.run (q19.run (q24.run
        (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).bar⟩, q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))⟩, (q2 (q7.run (q15.run
        (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).L⟩, (q150 i).c⟩) (fun i => Production.Panel.wave (q25 (q31.run (q45.run (q61.run (q68.run (q75.run
        (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))) (q150 i) (q96 (q105.run (q129.run (q149.run i))))) q184 q186 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@wave._proof_6 qi1 z b.R b.x p D g) _
        (@Transfer.Prog.models_push _ _ _ q88 _ g _ _ q162 (@Rep.reidx _ q88 _ g _ (@Rep.reidx _ q88 _ g q106 q107 q129) q149)) :); have q190 := (@Transfer.Prog.models_push q149.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Chip.Vec ρ.2 ρ.1.2) (fun ρ =>
        Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q187 (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q187 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (Params.chip (cfg z) p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q48 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q49) q166) (cell z D)) (wave z D f)) (wave z D g) (fun i =>
        ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).toStationField⟩, q33 (q45.run (q61.run (q68.run (q75.run
        (q85.run (q95.run (q105.run (q129.run (q149.run i)))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).dial.n⟩, (q2 (q7.run
        (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).bar⟩, q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
        (q149.run i))))))))⟩, (q2 (q7.run (q15.run (q19.run (q24.run (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))))))).L⟩, (q150 i).c⟩, Production.Panel.wave (q25 (q31.run (q45.run
        (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run i))))))))))) (q150 i) (q96 (q105.run (q129.run (q149.run i))))⟩) (fun i => Production.Panel.wave (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run
        (q95.run (q105.run (q129.run (q149.run i))))))))))) (q150 i) (q106 (q129.run (q149.run i)))) q188 q189 :); have q191 := (Transfer.tr_eq _ _ (wave z D h) _ _ _ q165 (Transfer.Prog.rep_read _ _ _ _ _ q167 _ q190) :);
        have q195 : (∀ (q192 : ShelfModel.Sample), let A := q46 (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run q192)))))))) (q33 (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run
          (q149.run q192)))))))))); Production.Panel.wave (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run q192))))))))))) (q150 q192) (q86 (q95.run (q105.run (q129.run
          (q149.run q192))))) = Atlas.vecSub (Production.Panel.wave (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run q192))))))))))) (q150 q192) (q96 (q105.run (q129.run (q149.run q192)))))
          (Production.Panel.wave (q25 (q31.run (q45.run (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run q192))))))))))) (q150 q192) (q106 (q129.run (q149.run q192))))) := (fun (q192 : ShelfModel.Sample) =>
        let q193 := (q61.run (q68.run (q75.run (q85.run (q95.run (q105.run (q129.run (q149.run q192))))))) :); (@q0 _ _ _ (q33 (q45.run q193)) (q46 q193) _ _ _ _ _ (q130 (q149.run q192)) (q150 q192) :) :); (Transfer.doneBase q149.stage _
        (Transfer.finish _ _ q191 q195) :) :); (Transfer.discharge _ _ (specimen z p b.x) _ _ q148 q197 :) :); (Transfer.dischargeProof _ _ _ e _ q128 q199 :) :); (Transfer.discharge _ _ q88 _ _ q104 q200 :) :);
        (Transfer.discharge _ _ q88 _ _ q94 q201 :) :); (Transfer.discharge _ _ q88 _ _ q84 q202 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q74 q203 :) :); (Transfer.discharge _ _ q71 _ _ q67 q204 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q60 q205 :) :); (Transfer.discharge _ _ q48 _ _ q44 q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage Type Nat.Primes) q207 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q25 q25 q26 q26) q209 :) :); (Transfer.discharge _ _ _ _ _ q23 q211 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q18 _ _ _ q16 q16 q17 q17) q212 :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q214 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q215 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q217 :)
      exact Transfer.doneClose _ _ q219); clear p D wave_diff f g h e; intro P S F p capture capture capture h f g e D A); exact F.wave_diff D e

set_option maxHeartbeats 4000000 in
lemma wave_nib {M : z.cfg.mat} {f g}
    (e : b.dye g = b.belt (z.cfg.vert M) (b.dye f)) :
    z.wave D g = (z.cfg.nib M).hit (z.wave D f) := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {p : Nat.Primes} (capture : (p : Nat.Primes) → Atlas P.toStationField p P.dial.n P.bar) (capture_1 : Shape (Production.frame P).g)
     (capture_2 : Bundle (Production.frame P).C capture_1) {g : Shape.Hom capture_1 S} {M : Matrix P.L P.L P.K} {f : Shape.Hom capture_1 S}, Production.Panel.dye capture_2 F g = Production.Panel.belt F (fun x => M)
     (Production.Panel.dye capture_2 F f) → ∀ (D : Production.Trial P (capture p) capture_2 (Production.Panel.Seats F)) (capture_3 : Finite P.L), let A := capture p; Production.Panel.wave F D g = Atlas.Rod.hit (Atlas.nib (capture p) M)
     (Production.Panel.wave F D f) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q9 := (Playhouse.showing q5 z.v).p
      let q17 := Input.shapes (Playhouse.input q5 z.v)
      let q26 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)
      have q27 := thePanel._proof_3 q5 z.v
      have q28 := piPresent q5 z.v
      have q29 := thePanel._proof_6 q5 z.v
      let q34 := sceneOf q6
      let q36 := fixed Scenery
      let q39 := fixed StationField
      let q49 := Params.atlases (cfg z)
      let q50 := Params.maps (cfg z)
      let q72 := Input.shapes (feed z)
      let q89 := Input.Map (feed z) b.R (String z)
      let q94 := (cfg z).L
      have q119 := @Swab._proof_2 z
      have q120 := @Swab._proof_5 z
      have q121 := @Swab._proof_6 z
      have q125 := @belt._proof_3 z b (Params.vert (cfg z) M) (dye b f)
      have q150 := specimen._proof_1 z
      have q151 := specimen._proof_4 z
      have q152 := specimen._proof_5 z
      let q153 := @thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production)
        (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q150) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q151) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q152)
      have q174 := wave._proof_1 z
      have q175 := wave._proof_4 z
      have q176 := wave._proof_5 z
      have q182 := @Params.Rod.hit._proof_1 qi1 (cfg z) p q94 q94 (cell z D) (Params.nib (cfg z) M) (wave z D f)
      have q241 := fun (q1 : ShelfModel.Stage) => have q239 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q237 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q9) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q11 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q12 :); have q236 := (fun (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q14.run i)))).g) (q16 : Rep q14.stage
        (String z).val q15) => have q234 := (fun (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), q15 (q18.run i) = q15 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q15 (q18.run i)) q20 (@Rep.reidx _ q17 _ _ q15 q16 q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q21 :); have q233 := (fun
        (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q14.run (q18.run (q23.run i))))) (q15 (q18.run (q23.run i)))) (q25 : @Rep q23.stage q26 (fun i => Production.Panel (q2 (q7.run (q14.run (q18.run
        (q23.run i))))) (q15 (q18.run (q23.run i)))) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ =>
        Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q27) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q28) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q29)) q24) => have q231 := (fun (q30 : Reidx q23.stage) (q31 : ∀ (i : ShelfModel.Sample), q24 (q30.run i) = q24 (q30.run i)) =>
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q30)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q36 _ q34 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run i)))))).toScenery)
        (@Transfer.Prog.models_empty q30.stage) q35 :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q34) _ q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) q39 _ ((cfg z).k) _ (fun i => (q2
        (q7.run (q14.run (q18.run (q23.run (q30.run i)))))).toStationField) (@Transfer.Prog.models_empty q30.stage) q38 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q34) _ q37 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run i)))))).dial.n) q40 q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_6 q34) _ q37 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run i)))))).bar) q42 q43 :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q44 :); have q229 := (fun (q32 : ShelfModel.Sample → Nat.Primes) (q33 : Rep q30.stage p q32) => have q228 := (fun
        (q46 : Reidx q30.stage) (q47 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run i))))))).toStationField p (q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q46.run i))))))).dial.n (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run i))))))).bar) (q48 : Rep q46.stage q50 q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run
        (q18.run (q23.run (q30.run (q46.run i))))))) (@Transfer.Prog.models_empty q46.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q30) q46) :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q36 _ q34 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q46.run i))))))).toScenery) (@Transfer.Prog.models_empty q46.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q34) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q39 _
        ((cfg z).k) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run i))))))).toStationField) (@Transfer.Prog.models_empty q46.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        ((cfg z).n) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run i))))))).dial.n) q55 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q34) _ q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run i))))))).bar) q56 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_6 q34) _ q53) :); have q58 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q49 _ q50 _ q47 q57 q48 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q32 (q46.run i)) q58 (Rep.reidx q33 q46) :);
        have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.atlas._proof_1 qi1 (cfg z) p) _ q59 :); have q61 := (Transfer.tr_eq _ _ (Params.atlas (cfg z) p) (Params.atlas (cfg z) p) _ _ q60 q60 :); have q82 := (Rep.reidx
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q18) q23) q30) q46 :); have q227 := (fun (q62 : Reidx q46.stage) (q63 : ∀ (i : ShelfModel.Sample), q47 (q62.run i) (q32 (q46.run (q62.run i))) = q47
        (q62.run i) (q32 (q46.run (q62.run i)))) => have q64 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q14) q18) q23) q30) q46) q62 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run i)))))))) (@Transfer.Prog.models_empty q62.stage) q64 :);
        have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run
        (q30.run (q46.run (q62.run i))))))))) (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q67 :); have q226 := (fun (q69 : Reidx q62.stage)
        (q70 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run i)))))))))).g) (q71 : Rep q69.stage b.R.val q70) => have q73 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run i)))))))))) (@Transfer.Prog.models_empty q69.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ _ _ q64 q69))) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q72 _ b.R.val _ q70 q73 q71 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q74 :); have q117 := (Rep.reidx (@Rep.reidx _ q26 _ _ _
        (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ q24 q25 q30) q46) q62) q69 :); have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q46) q62) q69 :); have q225 := (fun (q76 : Reidx q69.stage) (q77 : (i : ShelfModel.Sample) → Bundle
        (Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run i))))))))))).C (q70 (q76.run i))) (q78 : Rep q76.stage b.x q77) => have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q9) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q9 _ _ (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q64 q69) q76)) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run i))))))))))) (@Transfer.Prog.models_empty q76.stage) q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q72 _ b.R.val _ (fun i => q70 (q76.run i)) q80 (@Rep.reidx _ q72 _ _ q70 q71 q76) :); have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q82 q62) q69) q76 :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q72 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run i)))))))) q81 q83 :); have q85 := (Transfer.Prog.rep_readType _
        (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q84 :); have q224 := (fun (q86 : Reidx q76.stage) (q87 : (i : ShelfModel.Sample) → Shape.Hom (q70 (q76.run (q86.run i))) (q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run i)))))))))) (q88 : Rep q86.stage g q87) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run i))))))))))) (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q64 q69) q76) q86) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q36 _ q34 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run i))))))))))).toScenery)
        (@Transfer.Prog.models_empty q86.stage) q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q94 _ (fun i => (q2 (q7.run
        (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run i))))))))))).L) (@Transfer.Prog.models_empty q86.stage) q93 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q94 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run i))))))))))).L) q95 q93 :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q39 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run i))))))))))).toStationField) q96 (@Transfer.Prog.rep_read _ _ _ _ _ q39
        (snapshot._proof_1 q34) _ q92) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q97 :); have q142 := (Rep.reidx (@Rep.reidx _ q49 _ q50 _ (@Rep.reidx _ q49 _ q50 _
        (@Rep.reidx _ q49 _ q50 q47 q48 q62) q69) q76) q86 :); have q222 := (fun (q99 : Reidx q86.stage) (q100 : (i : ShelfModel.Sample) → Matrix (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run
        (q99.run i)))))))))))).L (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run i)))))))))))).L (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run i)))))))))))).K) (q101 : Rep q99.stage M q100) => have q102 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q64 q69) q76) q86) q99 :); have q103 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ q9 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run i)))))))))))) (@Transfer.Prog.models_empty q99.stage) q102 :);
        have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q9) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q14.run (q18.run
        (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run i))))))))))))) (@Transfer.Prog.models_empty q99.stage) q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q72 _ b.R.val _ (fun i => q70
        (q76.run (q86.run (q99.run i)))) q105 (@Rep.reidx _ q72 _ _ _ (@Rep.reidx _ q72 _ _ _ (@Rep.reidx _ q72 _ _ q70 q71 q76) q86) q99) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q72 _ ((String z).val) _
        (fun i => q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run i)))))))))) q106 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ q83 q86) q99) :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q107 :); have q118 := (Rep.reidx (Rep.reidx (Rep.reidx q117 q76) q86) q99 :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q138 q76) q86) q99 :); have q221 := (fun (q109 : Reidx q99.stage)
        (q110 : (i : ShelfModel.Sample) → Shape.Hom (q70 (q76.run (q86.run (q99.run (q109.run i))))) (q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))))))
        (q111 : Rep q109.stage f q110) => have q112 := (Rep.reidx (@Rep.reidx _ q72 _ _ _ (@Rep.reidx _ q72 _ _ _ (@Rep.reidx _ q72 _ _ q70 q71 q76) q86) q99) q109 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))))))) (@Transfer.Prog.models_empty q109.stage)
        (@Rep.reidx _ q4 _ _ _ q102 q109) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q72 _ b.R.val _ (fun i => q70 (q76.run (q86.run (q99.run (q109.run i))))) q113 q112 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q77 (q86.run (q99.run (q109.run i)))) q114 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q77 q78 q86) q99) q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run
        (q76.run (q86.run (q99.run (q109.run i))))))))))) q115 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ q83 q86) q99) q109) :); have q122 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Panel ρ.1.1.1.2 ρ.2) q26 _ (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read
        ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q119) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q120) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q121)) _ (fun i => q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))) q116
        (Rep.reidx q118 q109) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q89 _ g _ (fun i => q87 (q99.run (q109.run i))) q122 (@Rep.reidx _ q89 _ g _ (@Rep.reidx _ q89 _ g q87 q88 q99) q109) :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b g) _ q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q36 _ q34 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))))))).toScenery) (@Transfer.Prog.models_empty q109.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q36 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
        (@Transfer.Prog.models_empty q109.stage) (@Rep.reidx _ q4 _ _ _ q102 q109))) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q34) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q39 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))))))).toStationField)
        (@Transfer.Prog.models_empty q109.stage) q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))))))).L) q128 (@Transfer.Prog.rep_readType _ _ _ _ _ q126) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (Params.mat (cfg z)) _ M _ (fun i =>
        q100 (q109.run i)) q129 (@Rep.reidx _ _ _ M q100 q101 q109) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.vert._proof_1 (cfg z) M) _ q130 :); have q132 := (@Transfer.Prog.models_push q109.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) (fun ρ =>
        Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K) (Playhouse.Col q5) (@Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ => Production.Panel ρ.1.1.1.2 ρ.2) q26 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2)
        (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q72 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) b.R.val) b.x) (String z).val)
        (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ =>
        Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q119) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q120) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q121))) (Params.vert (cfg z) M) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run
        (q76.run (q86.run (q99.run (q109.run i))))))))))))⟩, q70 (q76.run (q86.run (q99.run (q109.run i))))⟩, q77 (q86.run (q99.run (q109.run i)))⟩, q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run
        (q109.run i))))))))))⟩, q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))⟩) (fun i x => q100 (q109.run i)) q122 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b f) _
        (@Transfer.Prog.models_push _ _ _ q89 _ f _ q110 q122 q111) :); have q134 := (@Transfer.Prog.models_push q109.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) × (Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K)) (fun
        (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape
        (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) × (Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K)) => @StdWire.G ({ G := Production.Panel.Swab ρ.1.1.1.2 ρ.1.2, group := Pi.addCommGroup }))
        (Wire.G (Swab b)) (@Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape
        (Production.frame ρ.1.1.2).g) × Production.Panel ρ.1.1.1.2 ρ.2) (fun ρ => Gal(ρ.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2.L ρ.1.1.1.1.2.L ρ.1.1.1.1.2.K) (Playhouse.Col q5) (@Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ => Production.Panel ρ.1.1.1.2 ρ.2) q26 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q17 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q72 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty q6) b.R.val) b.x) (String z).val) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.solo).val)) q119) (fun (_ : Unit) =>
        Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q120) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q121))) (Params.vert (cfg z) M)) (dye b f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))))))⟩, q70 (q76.run (q86.run (q99.run (q109.run i))))⟩, q77 (q86.run (q99.run (q109.run i)))⟩, q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run
        (q99.run (q109.run i))))))))))⟩, q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))⟩, fun x => q100 (q109.run i)⟩) (fun i => Production.Panel.dye (q77 (q86.run (q99.run (q109.run i)))) (q24
        (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run i))))))))) (q110 i)) q132 q133 :); have q135 := (Transfer.tr_eq _ _ (dye b g) (belt b (Params.vert (cfg z) M) (dye b f)) _ _ q124
        (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q134) :); have q220 := (fun (q136 : Reidx q109.stage) (q137 : ∀ (i : ShelfModel.Sample), Production.Panel.dye (q77 (q86.run (q99.run (q109.run (q136.run i))))) (q24 (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run i)))))))))) (q87 (q99.run (q109.run (q136.run i)))) = Production.Panel.belt (q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run i))))))))))
        (fun x => q100 (q109.run (q136.run i))) (Production.Panel.dye (q77 (q86.run (q99.run (q109.run (q136.run i))))) (q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run i)))))))))) (q110
        (q136.run i)))) => have q140 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run
        (q136.run i)))))))))))))) (@Transfer.Prog.models_empty q136.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q102 q109) q136) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q32
        (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run i))))))))) q140 (Rep.reidx (Rep.reidx q139 q109) q136) :); have q143 := (Rep.reidx (Rep.reidx (Rep.reidx q142 q99) q109) q136 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q49 _ q50 _ (fun i => q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run
        (q136.run i)))))))) q141 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q72 _ b.R.val _ (fun i => q70 (q76.run (q86.run (q99.run (q109.run (q136.run i)))))) q144
        (@Rep.reidx _ q72 _ _ _ q112 q136) :); have q146 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q77 q78 q86) q99) q109) q136 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q77 (q86.run (q99.run (q109.run (q136.run i))))) q145 q146 :); have q148 := (Rep.reidx (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ q83 q86) q99) q109) q136 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run i)))))))))))) q147 q148 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.2) q26 _ q153 _ (fun i => q24 (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run i)))))))))) q149 (@Rep.reidx _ q26 _ _ _ (Rep.reidx q118 q109) q136) :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2
        (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2 (Production.Panel.Seats ρ.2)) _ _ q154 :); have q218 := (fun (q156 : Reidx q136.stage) (q157 : (i : ShelfModel.Sample) → Production.Trial (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run
        (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run i))))))))))))))) (q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run i)))))))) (q32 (q46.run (q62.run (q69.run (q76.run (q86.run
        (q99.run (q109.run (q136.run (q156.run i))))))))))) (q77 (q86.run (q99.run (q109.run (q136.run (q156.run i)))))) (Production.Panel.Seats (q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run
        (q156.run i))))))))))))) (q158 : Rep q156.stage D q157) => have q159 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run i))))))))))))))) (@Transfer.Prog.models_empty q156.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q102 q109) q136) q156) :);
        have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q36 _ q34 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run i))))))))))))))).toScenery) (@Transfer.Prog.models_empty q156.stage) q160 :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q161 :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q94 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run
        (q156.run i))))))))))))))).L) (@Transfer.Prog.models_empty q156.stage) q162 :); have q164 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q163 :); have q179 := (Rep.reidx (@Rep.reidx _ q89 _ g _ (@Rep.reidx _ q89 _ g _
        (@Rep.reidx _ q89 _ g q87 q88 q99) q109) q136) q156 :); have q216 := (fun (q165 : Reidx q156.stage) (q166 : ∀ (i : ShelfModel.Sample), Finite (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L) => have q167 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q102 q109) q136) q156) q165 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i)))))))))))))))) (@Transfer.Prog.models_empty q165.stage) q167 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run
        (q109.run (q136.run (q156.run (q165.run i))))))))))) q168 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q139 q109) q136) q156) q165) :); have q170 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.2.toStationField p ρ.1.2.dial.n ρ.1.2.bar) q49 _ q50 _ (fun i => q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))) q169 (@Rep.reidx _ q49 _ q50 _
        (@Rep.reidx _ q49 _ q50 _ q143 q156) q165) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q72 _ b.R.val _ (fun i => q70 (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i)))))))) q170 (@Rep.reidx _ q72 _ _ _ (@Rep.reidx _ q72 _ _ _ (@Rep.reidx _ q72 _ _ _ q112 q136) q156) q165) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.2).g) q17 _
        ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))) q171 (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ q148 q156) q165) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q77 (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i))))))) q172 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ q146 q156) q165) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.1.2) q26 _ (@thePanel.match_1 (fun x => NSA.Obj.El
        (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun ρ => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g)
        (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6)
        (Playhouse.wire q5 z.v Rack.solo).val)) q174) (fun (_ : Unit) => Transfer.Prog.read { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
                                                                                                (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 } (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g // ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2 }) => Eq.rec (motive := fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : (Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) = x) => Production.Panel ρ.1.1.1.2 x) (Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)) (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), ρ.2 = Shape.pi fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), ρ.2 = Shape.pi fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun
        (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
        (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) q6) (Playhouse.wire q5 z.v Rack.big).val)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape
        (Production.frame ρ.1.2).g) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6)
        (EjN (OfNat.ofNat (nat_lit 12)))) (Playhouse.wire q5 z.v Rack.big).val) q175) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v Rack.big).val)) q176)) _ (fun i => q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i)))))))))))) q173 (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q118 q109) q136) q156) q165) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2
        (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 (Production.Panel.Seats ρ.2)) (specimen z p b.x) _ D _ (fun i => q157 (q165.run i)) q177 (@Rep.reidx _ _ _ D q157 q158 q165) :); have q180 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) q89 _ g _ (fun i => q87 (q99.run (q109.run (q136.run (q156.run (q165.run i)))))) q178 (Rep.reidx q179 q165) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _
        (@wave._proof_6 qi1 z b.R b.x p D g) _ q180 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q34) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q36 _ q34 _ _ (@Transfer.Prog.models_empty q165.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q36 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q165.stage) q167))) :); have q184 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q39 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).toStationField)
        (@Transfer.Prog.models_empty q165.stage) q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i))))))))))) q184 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx (Rep.reidx q139 q109) q136) q156) q165) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q34) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q36 _ q34 _ _ (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q36 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _
        (@Transfer.Prog.models_empty q165.stage) q167))) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ ((cfg z).n) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).dial.n) q185 q186 :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q34) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q36 _ q34 _ _
        (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q36 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q165.stage) q167))) :);
        have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ ((cfg z).bar) _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i)))))))))))))))).bar) q187 q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q49 _ q50 _ (fun i => q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run
        (q136.run (q156.run (q165.run i)))))))))) q189 (@Rep.reidx _ q49 _ q50 _ (@Rep.reidx _ q49 _ q50 _ q143 q156) q165) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q36 _ q34 _ (fun i => (q2 (q7.run (q14.run (q18.run
        (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).toScenery) (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q36
        (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q165.stage) q167)) :); have q192 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q191 :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q94 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run
        (q156.run (q165.run i)))))))))))))))).L) q190 q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q94 _ (fun i => (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run
        (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L) q193 q192 :); have q195 := (Rep.reidx (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M _ (@Rep.reidx _ _ _ M q100 q101 q109) q136) q156) q165 :);
        have q196 := (@Transfer.Prog.models_assumeProof q165.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Finite ρ.2) _
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q49 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q39 Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q50) q94) (Params.nib._proof_2 (cfg z)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).toStationField⟩, q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))))))⟩, (q2 (q7.run (q14.run
        (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).dial.n⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).bar⟩, q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L⟩) q166 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q190 q192) :); have q197 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ρ.1.1.1.1.1.1.2.K) (Params.mat (cfg z)) _ M _ (fun i => q100 (q109.run (q136.run (q156.run (q165.run i))))) q196 q195 :); have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.nib._proof_3 qi1
        (cfg z) p M) _ q197 :); have q199 := (@Transfer.Prog.models_push q165.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Params.rods (cfg z) p q94 q94) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q49 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q39 Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q50) q94) q94) (Params.nib (cfg z) M) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).toStationField⟩, q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))))))⟩, (q2 (q7.run (q14.run
        (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).dial.n⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run
        (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).bar⟩, q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run
        (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run
        (q136.run (q156.run (q165.run i)))))))))))))))).L⟩) (fun i => Atlas.nib (q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))))) (q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run
        (q109.run (q136.run (q156.run (q165.run i)))))))))))) (q100 (q109.run (q136.run (q156.run (q165.run i)))))) q194 q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.2)
        (Pool z b.R) _ b.x _ (fun i => q77 (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))) q171 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ q146 q156) q165) :); have q201 := (Rep.reidx
        (@Rep.reidx _ q17 _ _ _ q148 q156) q165 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.1.1.2).g) q17 _ ((String z).val) _ (fun i => q15 (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run
        (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))) q200 q201 :); have q203 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.1.1.1.1.2 ρ.2) q26 _ q153 _ (fun i => q24 (q30.run (q46.run
        (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))) q202 (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (@Rep.reidx _ q26 _ _ _ (Rep.reidx q118 q109) q136) q156) q165) :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => Production.Trial ρ.1.1.1.1.1.1.2 (ρ.1.1.1.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2 (Production.Panel.Seats ρ.2)) (specimen z p b.x) _ D _ (fun i => q157 (q165.run i)) q203
        (@Rep.reidx _ _ _ D q157 q158 q165) :); have q205 := (Transfer.Prog.rep_read _ _ _ _ _ (@cell._proof_1 qi1 z b.R p b.x D) _ q204 :); have q206 := (@Transfer.Prog.models_push q165.stage
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (Params.chip (cfg z) p) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Params.rods (cfg z) p q94 q94) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q49 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q39 Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q50) q94) q94) (Params.nib (cfg z) M)) (cell z D) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run
        (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).toStationField⟩, q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))))))⟩, (q2 (q7.run
        (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).dial.n⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run
        (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).bar⟩, q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))⟩, (q2 (q7.run (q14.run (q18.run (q23.run
        (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run
        (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L⟩, Atlas.nib (q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))))) (q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run
        (q109.run (q136.run (q156.run (q165.run i)))))))))))) (q100 (q109.run (q136.run (q156.run (q165.run i)))))⟩) (fun i => (q157 (q165.run i)).c) q199 q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape.Hom ρ.1.1.1.1.2 ρ.1.1.1.2) q89 _ f _ (fun i => q110 (q136.run (q156.run (q165.run i)))) q178 (@Rep.reidx _ q89 _ f _ (@Rep.reidx _ q89 _ f _ (@Rep.reidx _ q89 _ f q110 q111 q136) q156) q165) :);
        have q208 := (Transfer.Prog.rep_read _ _ _ _ _ (@wave._proof_6 qi1 z b.R b.x p D f) _ q207 :); have q209 := (@Transfer.Prog.models_push q165.stage
        ((ρ : (ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) × Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (Params.vec (cfg z) (cell z D) q94) (Transfer.Prog.push
        ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (Params.chip (cfg z) p) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
        (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Params.rods (cfg z) p q94 q94) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q49 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q39 Transfer.Prog.empty (cfg z).k) p) (cfg z).n) (cfg z).bar) q50) q94) q94) (Params.nib (cfg z) M)) (cell z D)) (wave z D f) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run
        (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).toStationField⟩, q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run
        (q165.run i))))))))))⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).dial.n⟩, (q2 (q7.run (q14.run (q18.run (q23.run
        (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).bar⟩, q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))⟩, (q2
        (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L⟩, (q2 (q7.run (q14.run (q18.run (q23.run (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))))))).L⟩, Atlas.nib (q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i))))))))) (q32 (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))) (q100 (q109.run (q136.run (q156.run (q165.run i)))))⟩, (q157 (q165.run i)).c⟩) (fun i => Production.Panel.wave (q24 (q30.run (q46.run (q62.run
        (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run i)))))))))))) (q157 (q165.run i)) (q110 (q136.run (q156.run (q165.run i))))) q206 q208 :); have q210 := (Transfer.tr_eq _ _ (wave z D g) (Params.Rod.hit
        (Params.nib (cfg z) M) (wave z D f)) _ _ q181 (Transfer.Prog.rep_read _ _ _ _ _ q182 _ q209) :);
        have q214 : (∀ (q211 : ShelfModel.Sample), let A := q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run q211))))))))) (q32 (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run
          (q136.run (q156.run (q165.run q211))))))))))); Production.Panel.wave (q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run q211)))))))))))) (q157 (q165.run q211)) (q87 (q99.run
          (q109.run (q136.run (q156.run (q165.run q211)))))) = Atlas.Rod.hit (Atlas.nib (q47 (q62.run (q69.run (q76.run (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run q211))))))))) (q32 (q46.run (q62.run (q69.run (q76.run
          (q86.run (q99.run (q109.run (q136.run (q156.run (q165.run q211)))))))))))) (q100 (q109.run (q136.run (q156.run (q165.run q211)))))) (Production.Panel.wave (q24 (q30.run (q46.run (q62.run (q69.run (q76.run (q86.run (q99.run
          (q109.run (q136.run (q156.run (q165.run q211)))))))))))) (q157 (q165.run q211)) (q110 (q136.run (q156.run (q165.run q211)))))) := (fun (q211 : ShelfModel.Sample) => let q212 := (q62.run (q69.run (q76.run (q86.run (q99.run
        (q109.run (q136.run (q156.run (q165.run q211)))))))) :); (@q0 _ _ _ (q32 (q46.run q212)) (q47 q212) _ _ _ _ _ (q137 (q156.run (q165.run q211))) (q157 (q165.run q211)) (q166 q211) :) :); (Transfer.doneBase q165.stage _
        (Transfer.finish _ _ q210 q214) :) :); (Transfer.dischargeProof _ _ _ (id (Params.nib._proof_2 (cfg z))) _ (Transfer.tr_fact (IsHFinite q94) _ q164) q216 :) :); (Transfer.discharge _ _ (specimen z p b.x) _ _ q155 q218 :) :);
        (Transfer.dischargeProof _ _ _ e _ q135 q220 :) :); (Transfer.discharge _ _ q89 _ _ q108 q221 :) :); (Transfer.discharge _ _ (Params.mat (cfg z)) _ _ q98 q222 :) :); (Transfer.discharge _ _ q89 _ _ q85 q224 :) :);
        (Transfer.discharge _ _ (Pool z b.R) _ _ q75 q225 :) :); (Transfer.discharge _ _ q72 _ _ q68 q226 :) :); (Transfer.dischargeProof _ _ _ rfl _ q61 q227 :) :); (Transfer.discharge _ _ q49 _ _ q45 q228 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type Nat.Primes) q229 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q24 q24 q25 q25) q231 :) :); (Transfer.discharge _ _ _ _ _ q22 q233 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q17 _ _ _ q15 q15 q16 q16) q234 :) :); (Transfer.discharge _ _ q17 _ _ q13 q236 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q237 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q239 :)
      exact Transfer.doneClose _ _ q241); clear p D wave_nib M f g e; intro P S F p capture capture capture g M f e D capture A); exact F.wave_nib D e

end Run.Bench

end OAI.NumberTheory.EllipticRank.Casting
