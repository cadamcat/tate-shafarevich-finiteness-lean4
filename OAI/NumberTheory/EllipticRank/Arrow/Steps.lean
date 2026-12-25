-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Ensemble
public import OAI.NumberTheory.EllipticRank.Arrow.Prelude

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire hall HX.Zone.obj

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

set_option maxHeartbeats 4000000 in
/-- Echoes with Slide lyric (at good worlds) force `sa=bt`.
Use with Voice commitments below for four action properties! -/
private theorem slide {a b} (ha : z.Valid a) (hb : z.Valid b)
    (s t : z.input.sig.Arr z.padWire z.padWire)
    (h : ∀ w, z.input.Good w →
      (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery
         (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) × Shape.Hom (g := (Production.frame
         (delta% (delta% (delta% ρ.1).1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo (Production.toProgram
         (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)).dial.d) (Production.toProgram
         (delta% (delta% (delta% (delta% ρ.1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).dial.d) (Production.toProgram
         (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).stock) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo
         (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) × Shape.Hom
         (g := (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo
         (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)).dial.d)
         (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).dial.d) (Production.toProgram
         (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).stock) => Slides (g := Stage.g (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))).toStage (Production.shard
         (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))) (Production.db (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))
         (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.s (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (Script.Mark.gate (delta% (delta% ρ.1).2))
         (Script.Mark.gate (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo (Production.toProgram
        (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) × Shape.Hom (g := (Production.frame
        (delta% (delta% (delta% ρ.1).1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo (Production.toProgram
        (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)).dial.d) (Production.toProgram
        (delta% (delta% (delta% (delta% ρ.1).1).1).2)).stock) (fun (ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo (Production.toProgram
        (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) × Shape.Hom (g := (Production.frame
        (delta% (delta% (delta% ρ.1).1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo (Production.toProgram
        (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)).dial.d) (Production.toProgram
        (delta% (delta% (delta% (delta% ρ.1).1).1).2)).stock) => Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).dial.d) (Production.toProgram
        (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).stock) (Table z) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g)
        (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard
        (delta% (delta% ρ.1).2)))) × Shape.Hom (g := (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard
        (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) (fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard
        (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) × Shape.Hom (g := (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g)
        (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery
        (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) => Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)).dial.d) (Production.toProgram
        (delta% (delta% (delta% (delta% ρ.1).1).1).2)).stock) (Table z) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo
        (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) (fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard
        (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) => Shape.Hom (g := (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g)
        (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery (Production.shard (delta% (delta% (delta% ρ.1).1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% (delta% ρ.1).1).2)).toScenery
        (Production.shard (delta% (delta% (delta% ρ.1).1).2)))) (FQ.Input.Map (input z) (padWire z) (padWire z)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun
        (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom (g := (Production.frame (delta% (delta% ρ.1).2)).g) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard
        (delta% (delta% ρ.1).2))) (Scenery.Stereo (Production.toProgram (delta% (delta% ρ.1).2)).toScenery (Production.shard (delta% (delta% ρ.1).2)))) (FQ.Input.Map (input z) (padWire z) (padWire z)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty
        (delta% z.1)) w) s) t) a) b))) :
    letI := z.instWholeHall m
    ((z.hall m).byMap (z.hall m) s).comp (z.play m a) =
      (z.play m b).comp ((z.hall m).byMap (z.hall m) t) := by
  have := z.instWholeHall m
  apply Chime.slides
  apply z.quartet m ha hb ha ha
  intro w hw
  have hr := h w hw
  (suffices q0 : ∀ (capture : Production) (w : Oracle.World) (s t : Shape.Hom (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture)) (Scenery.Stereo capture.toScenery
     (Production.shard capture))) {a b : Housing.Stock.Table (d := capture.dial.d) capture.stock}, Slides (Production.db capture w) capture.dial.s s t (Script.Mark.gate a)
     (Script.Mark.gate b) → Lyric.Echo { ua := LinearMap.fst (Grid.𝕜 (Production.frame capture).g) (Shape.Sig (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture))) (Shape.Sig
                                           (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture))), ub := t ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame capture).g) (Shape.Sig
                                           (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture))) (Shape.Sig (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery
                                           (Production.shard capture))), a := LinearMap.inr (Grid.𝕜 (Production.frame capture).g) (Shape.Sig (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture)))
                                           (Shape.Sig (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture))) ∘ₗ s, b := -LinearMap.inr (Grid.𝕜 (Production.frame capture).g) (Shape.Sig
                                           (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture))) (Shape.Sig (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery
                                           (Production.shard capture))) : Lyric (g := (Production.frame capture).g) (Scenery.Stereo capture.toScenery (Production.shard capture)) } (Production.db capture w) capture.dial.s
     (Script.Mark.gate a) (Script.Mark.gate a) (Script.Mark.gate a) (Script.Mark.gate b) (Script.Mark.gate a) (Script.Mark.gate a) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q9 := input z
      let q13 := FQ.Input.shapes q9
      let q20 := FQ.Input.Map q9 (padWire z) (padWire z)
      let q32 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z))
      let q38 := Table z
      have q58 := tune._proof_1 z
      let q59 := hall z m
      have q60 := FQ.Input.instLightGMarks q9
      have q61 := @FQ.Input.tune._proof_1 q9 m.C q59 (Chime.slide q59 s t)
      let q63 : (FQ.Input.Reg q9) := q59.wire
      let q65 : (FQ.Input.Reg q9) := q59.wire
      let q69 : (FQ.Input.Reg q9) := (Du q59).wire
      let q70 := FQ.Input.Map q9 q69 q63
      let q72 : (FQ.Input.Reg q9) := (Du q59).wire
      have q73 := @FQ.Input.knobs._proof_3 ((q9 : FQ.Input) :) ((q72 : ((FQ.Input.sig q9).Wire)) :) ((q65 : ((FQ.Input.sig q9).Wire)) :) ((q65 : ((FQ.Input.sig q9).Wire)) :) ((t : ((FQ.Input.sig q9).Arr (padWire z) (padWire z))) :)
        ((Chime.fst : (AW (Du q59) q59)) :)
      let q80 := FQ.Input.Map q9 q65 q65
      have q90 := @FQ.Input.knobs._proof_3 ((q9 : FQ.Input) :) ((q65 : ((FQ.Input.sig q9).Wire)) :) ((q65 : ((FQ.Input.sig q9).Wire)) :) ((q72 : ((FQ.Input.sig q9).Wire)) :) ((Chime.inr : (AW q59 (Du q59))) :) ((s : ((FQ.Input.sig q9).Arr
        (padWire z) (padWire z))) :)
      let q92 := FQ.Input.Map q9 q65 q72
      let q97 := FQ.Input.Map q9 q63 q69
      have q99 := FQ.Input.instNegElMap._proof_1 ((q9 : FQ.Input) :) ((q65 : ((FQ.Input.sig q9).Wire)) :) ((q72 : ((FQ.Input.sig q9).Wire)) :) ((Chime.inr : (AW q59 (Du q59))) :)
      let q105 := tune z m (Chime.slide q59 s t)
      have q109 := _root_.OAI.NumberTheory.EllipticRank.Casting.Performance.s._proof_1 z
      have q131 := fun (q1 : ShelfModel.Stage) => have q129 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame
        (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
        (padWire._proof_1 z) _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 i).toScenery (Production.shard (q2 i))) q10 q12 :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 i).toScenery (Production.shard (q2 i))) q14 q12 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q15 :); have q127 := (fun (q5 : ShelfModel.Sample → Oracle.World) (q6 : Rep q1 w q5) => have q126 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Shape.Hom (g := (Production.frame (q2
        (q17.run i))).g) (Scenery.Stereo (q2 (q17.run i)).toScenery (Production.shard (q2 (q17.run i)))) (Scenery.Stereo (q2 (q17.run i)).toScenery (Production.shard (q2 (q17.run i))))) (q19 : Rep q17.stage s q18) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q2 (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q1 q4 _ z.p q2 q3 q17))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _
        ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q17.run i)).toScenery (Production.shard (q2 (q17.run i)))) q21 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
        (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx q1 q4 _ z.p q2 q3 q17))) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q17.run i)).toScenery
        (Production.shard (q2 (q17.run i)))) q22 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q17.stage)
        (@Rep.reidx q1 q4 _ z.p q2 q3 q17))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q23 :); have q125 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → Shape.Hom
        (g := (Production.frame (q2 (q17.run (q25.run i)))).g) (Scenery.Stereo (q2 (q17.run (q25.run i))).toScenery (Production.shard (q2 (q17.run (q25.run i))))) (Scenery.Stereo (q2 (q17.run (q25.run i))).toScenery (Production.shard (q2
        (q17.run (q25.run i)))))) (q27 : Rep q25.stage t q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q17.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
        (Rep.reidx q3 q17) q25) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q17.run
        (q25.run i))).dial.toEnv) (@Transfer.Prog.models_empty q25.stage) q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q28 :); have q33 := (@Transfer.Prog.models_push q25.stage ((_ : PUnit.{1}) × Housing.Env)
        (fun ρ => Housing.Stock ρ.2.d) q32 (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 (q17.run (q25.run i))).dial.toEnv⟩) (fun i => (q2 (q17.run
        (q25.run i))).stock) q30 q31 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q33 :); have q124 := (fun (q35 : Reidx q25.stage) (q36 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q17.run
        (q25.run (q35.run i)))).stock) (q37 : Rep q35.stage a q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q17.run (q25.run (q35.run i)))).dial.toEnv)
        (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
        (Rep.reidx q3 q17) q25) q35))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q17.run (q25.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q25) q35) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q40 :); have q42 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q32
        (Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)) (stock z) (fun i => ⟨PUnit.unit, (q2 (q17.run (q25.run (q35.run i)))).dial.toEnv⟩) (fun i => (q2 (q17.run (q25.run
        (q35.run i)))).stock) q39 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q42 :); have q123 := (fun (q44 : Reidx q35.stage) (q45 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q17.run
        (q25.run (q35.run (q44.run i))))).stock) (q46 : Rep q44.stage b q45) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q17) q25) q35) q44 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q25) q35) q44 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q17.run (q25.run (q35.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ (fun i => q5 (q17.run (q25.run (q35.run (q44.run i))))) q49 q47 :); have q51 := (Transfer.Prog.models_push _ (fun
        (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
        (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) q20 _ s _ (fun i => q18 (q25.run (q35.run (q44.run i)))) q50 (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s q18 q19 q25) q35) q44) :);
        have q52 := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery
        (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) => Shape.Hom (g := (Production.frame ρ.1.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery
        (Production.shard ρ.1.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) q20 _ t _ (fun i => q26 (q35.run (q44.run i))) q51 (@Rep.reidx _ q20 _ t _ (@Rep.reidx _ q20 _ t q26 q27 q35) q44) :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.2.stock) q38 _ a _ (fun i => q36 (q44.run i)) q52 (@Rep.reidx _ q38 _ a q36 q37 q44) :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Housing.Stock.Table ρ.1.1.1.1.2.stock) q38 _ b _ q45 q53 q46 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => Slides (Production.db ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) ρ.1.1.1.1.1.2.dial.s ρ.1.1.1.2 ρ.1.1.2 (Script.Mark.gate ρ.1.2)
        (Script.Mark.gate ρ.2)) _ _ q54 :); have q122 := (fun (q56 : Reidx q44.stage) (q57 : ∀ (i : ShelfModel.Sample), Slides (Production.db (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))) (q5 (q17.run (q25.run (q35.run (q44.run
        (q56.run i))))))) (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).dial.s (q18 (q25.run (q35.run (q44.run (q56.run i))))) (q26 (q35.run (q44.run (q56.run i)))) (Script.Mark.gate (q36 (q44.run (q56.run i)))) (Script.Mark.gate
        (q45 (q56.run i)))) => have q62 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ q9.f _ (fun i => Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))
        (@Transfer.Prog.models_empty q56.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q56.stage)
        (@Rep.reidx _ q4 _ z.p _ q48 q56))) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ q63.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard
        (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) q62 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q56.stage)
        (@Rep.reidx _ q4 _ z.p _ q48 q56))) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ q65.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard
        (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) q62 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q56.stage)
        (@Rep.reidx _ q4 _ z.p _ q48 q56))) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ q65.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard
        (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) q66 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q56.stage)
        (@Rep.reidx _ q4 _ z.p _ q48 q56))) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_6 q9 q65 q65) _ q67 :); have q71 := (@Transfer.Prog.models_push q56.stage ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g)
        (fun ρ => Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) q63.val)
        ((Chime.slide q59 s t).ua) (fun i => ⟨⟨PUnit.unit, Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2
        (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run
        (q35.run (q44.run (q56.run i)))))))).Sig) q64 q68 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ q65.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) q62 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
        (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ z.p _ q48 q56))) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ q65.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) q74 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
        (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ z.p _ q48 q56))) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.pairShape._proof_1 q9 q65.val q65.val) _ q75 :); have q77 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q13 _ q72.val _ (fun i => Shape.prod (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))))
        (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))))) q62 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q13 _ q65.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) q77
        (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ z.p _ q48 q56))) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q13 _ q65.val _ (fun i => Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run
        (q44.run (q56.run i)))))))) q78 (@Transfer.Prog.rep_read _ _ _ _ _ q13 (padWire._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ z.p _ q48 q56))) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) q80 _ t _ (fun i => q26 (q35.run (q44.run (q56.run i)))) q79 (@Rep.reidx _ q20 _ t _ (@Rep.reidx _ q20 _ t _ (@Rep.reidx _ q20 _ t q26 q27 q35) q44) q56) :);
        have q82 := (@Transfer.Prog.models_push ((q56.stage : ShelfModel.Stage) :) ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (((fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) : ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2 → Type)) :) (((FQ.Input.Map q9 q72 q65) : Obj) :) (((Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q80 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q13 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) q72.val) q65.val) q65.val) t) : (Transfer.Prog.Env
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2))) :) ((Chime.fst : (AW (Du q59) q59)) :) (((fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q17.run (q25.run
        (q35.run (q44.run (q56.run i))))))⟩, Shape.prod (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) (Scenery.Stereo (q2
        (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))))⟩, q26 (q35.run (q44.run (q56.run i)))⟩) : (ShelfModel.Sample → (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2)) :) (((fun i => LinearMap.fst
        (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig) : ((i : ShelfModel.Sample) → (Scenery.Stereo
        (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig × (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g] (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig)) :) q81 q68 :); have q83 := (@Transfer.Prog.models_push q56.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) q70 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ =>
        Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) q63.val)
        (Chime.slide q59 s t).ua) ((Chime.slide q59 s t).ub) (fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2
        (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig⟩) (fun i => q26 (q35.run (q44.run (q56.run i))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g)
        (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig) q71 (Transfer.Prog.rep_read _ _ _ _ _ q73 _ q82) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
        (FQ.Input.instZeroElMap._proof_1 q9 q72 q65) _ q78 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) q70 _ ((Chime.slide q59 s t).uc) _ (fun i => 0) q83 q84 :);
        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.instZeroElMap._proof_1 q9 q65 q65) _ q67 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (FQ.Input.Map q9 q63 q63) _
        ((Chime.slide q59 s t).ac) _ (fun i => 0) q85 q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.instZeroElMap._proof_1 q9 q72 q72) _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ _ q77 q76) :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (FQ.Input.Map q9 q69 q69) _ ((Chime.slide q59 s t).x) _ (fun i => 0) q87 q88 :);
        have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_9 q9 q65 q65) _ q67 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q13 _ q72.val _ (fun i => Shape.prod (Scenery.Stereo (q2 (q17.run
        (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard
        (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))))) q67 q76 :); have q94 := (@Transfer.Prog.models_push ((q56.stage : ShelfModel.Stage) :)
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (((fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) : ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g → Type)) :) ((q92 : Obj) :) (((Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q13 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q13 (Transfer.Prog.push
        ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) q65.val) q65.val) q72.val) : (Transfer.Prog.Env
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g))) :) ((Chime.inr : (AW q59 (Du q59))) :) (((fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run
        (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))⟩, Shape.prod (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2
        (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i))))))))⟩) : (ShelfModel.Sample → (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g)) :) (((fun i => LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run
        (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run
        (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig) : ((i : ShelfModel.Sample) → (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig →ₗ[Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g] (Scenery.Stereo (q2 (q17.run
        (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig × (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig)) :) q93 q91 :); have q95 := (Rep.reidx (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s _ (@Rep.reidx _ q20 _ s q18 q19 q25) q35) q44) q56 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q80 _ s _ (fun i => q18 (q25.run (q35.run (q44.run (q56.run i))))) q94 q95 :); have q98 := (@Transfer.Prog.models_push q56.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom
        (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) × Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (fun ρ => Shape.Hom ρ.1.1.1.1.1.2
        (Shape.prod ρ.1.1.1.1.1.2 ρ.1.1.1.1.1.2)) q97 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom
        (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2) (Shape.prod ρ.1.1.1.1.2 ρ.1.1.1.1.2)) (FQ.Input.Map q9 q69 q69) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) × Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.1.2) (FQ.Input.Map q9 q63 q63) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) × Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) (fun ρ =>
        Shape.Hom (Shape.prod ρ.1.1.2 ρ.1.1.2) ρ.1.1.2) q70 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) × Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) (fun ρ => Shape.Hom (Shape.prod ρ.1.2 ρ.1.2) ρ.1.2) q70
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × FQ.Frame) × Shape ρ.2.g) (fun ρ => Shape.Hom (Shape.prod ρ.2 ρ.2) ρ.2) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × FQ.Frame) (fun ρ => Shape ρ.2.g) q13
        (Transfer.Prog.push PUnit.{1} (fun ρ => FQ.Frame) (fixed FQ.Frame) Transfer.Prog.empty q9.f) q63.val) (Chime.slide q59 s t).ua) (Chime.slide q59 s t).ub) (Chime.slide q59 s t).uc) (Chime.slide q59 s t).ac) (Chime.slide q59 s t).x)
        ((Chime.slide q59 s t).a) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))⟩, Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard
        (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run
        (q35.run (q44.run (q56.run i)))))))).Sig⟩, q26 (q35.run (q44.run (q56.run i))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run
        (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run
        (q25.run (q35.run (q44.run (q56.run i)))))))).Sig⟩, 0⟩, 0⟩, 0⟩) (fun i => LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run
        (q35.run (q44.run (q56.run i)))))))).Sig ∘ₗ q18 (q25.run (q35.run (q44.run (q56.run i))))) q89 (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q96) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ q99 _
        (@Transfer.Prog.models_push _ _ _ q92 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ _ q66 q76) q91) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.1.1.1.2
        (Shape.prod ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2)) q97 _ ((Chime.slide q59 s t).b) _ (fun i => -LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run
        (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2
        (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig) q98 q100 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.instZeroElMap._proof_1 q9 q65 q72) _ (@Transfer.Prog.models_push _ _ _ q13 _ _ _ _ q66 q76) :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.1.1.1.1.2 (Shape.prod ρ.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)) q97 _ ((Chime.slide q59 s t).c) _ (fun i => 0) q101 q102 :); have q104 := (Transfer.Prog.models_push _
        (fun ρ => Shape.Hom ρ.1.1.1.1.1.1.1.1.2 (Shape.prod ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.1.2)) q97 _ ((Chime.slide q59 s t).d) _ (fun i => 0) q103 q102 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
        (fun i => q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))) (@Transfer.Prog.models_empty q56.stage) (@Rep.reidx _ q4 _ z.p _ q48 q56) :); have q107 := (@Transfer.Prog.models_push q56.stage ((_ : PUnit.{1}) × Production)
        (fun ρ => Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q105 (fun i => ⟨PUnit.unit, q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))⟩) (fun i => { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
                                        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run
                                        (q25.run (q35.run (q44.run (q56.run i)))))))).Sig, ub := q26 (q35.run (q44.run (q56.run i))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g)
                                        (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run
                                        (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig, a := LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run
                                        (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                                        (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig ∘ₗ q18
                                        (q25.run (q35.run (q44.run (q56.run i)))), b := -LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run
                                        (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
                                        (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig }) q106 (Transfer.Prog.rep_read _ _ _ _ _ q61 _ q104) :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        Oracle.World) Oracle.Worlds _ w _ (fun i => q5 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))) q107 (@Rep.reidx _ _ _ w _ q47 q56) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Performance.s z) _
        (fun i => (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).dial.s) q108 (Transfer.Prog.rep_read _ _ _ _ _ q109 _ q106) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (gate._proof_1 z a) _
        (@Transfer.Prog.models_push _ _ _ q38 _ a _ _ q106 (@Rep.reidx _ q38 _ a _ (@Rep.reidx _ q38 _ a q36 q37 q44) q56)) :); have q112 := (@Transfer.Prog.models_push q56.stage ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) (fun ρ => Script.Mark (Program.script ρ.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (fun ρ =>
        Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty z.p) q105) w) (Performance.s z)) (gate z a) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))⟩, { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2
                              (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                              (q56.run i)))))))).Sig, ub := q26 (q35.run (q44.run (q56.run i))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run
                              (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
                              (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig, a := LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2
                              (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
                              (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig ∘ₗ q18 (q25.run (q35.run (q44.run (q56.run i)))), b := -LinearMap.inr (Grid.𝕜 (Production.frame (q2
                              (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                              (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig }⟩, q5 (q17.run
        (q25.run (q35.run (q44.run (q56.run i)))))⟩, (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).dial.s⟩) (fun i => Script.Mark.gate (q36 (q44.run (q56.run i)))) q110 q111 :); have q113 := (@Transfer.Prog.models_push q56.stage
        ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) (fun ρ => Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) (fun ρ => Script.Mark
        (Program.script ρ.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q105) w) (Performance.s z)) (gate z a)) (gate z a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2
        (q17.run (q25.run (q35.run (q44.run (q56.run i)))))⟩, { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig, ub := q26 (q35.run (q44.run (q56.run i))) ∘ₗ LinearMap.fst
                                                                  (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
                                                                  (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
                                                                  (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig, a := LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i)))))))).Sig ∘ₗ q18 (q25.run (q35.run (q44.run (q56.run i)))), b := -LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                                                                  (q56.run i)))))))).Sig }⟩, q5 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))⟩, (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).dial.s⟩, Script.Mark.gate (q36
        (q44.run (q56.run i)))⟩) (fun i => Script.Mark.gate (q36 (q44.run (q56.run i)))) q112 q111 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.2.stock) q38 _ a _ (fun i => q36 (q44.run
        (q56.run i))) q113 (@Rep.reidx _ q38 _ a _ (@Rep.reidx _ q38 _ a q36 q37 q44) q56) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) q38 _ b _ (fun i => q45 (q56.run i)) q114
        (@Rep.reidx _ q38 _ b q45 q46 q56) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock) q38 _ a _ (fun i => q36 (q44.run (q56.run i))) q115 (@Rep.reidx _ q38 _ a _
        (@Rep.reidx _ q38 _ a q36 q37 q44) q56) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.1.2.stock) q38 _ a _ (fun i => q36 (q44.run (q56.run i))) q116 (@Rep.reidx _ q38 _ a _
        (@Rep.reidx _ q38 _ a q36 q37 q44) q56) :); have q118 := (@Transfer.Prog.tr_readProp q56.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.1.1.2.stock)
        (fun ρ => Lyric.Echo ρ.1.1.1.1.1.1.1.1.2 (Production.db ρ.1.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 (Script.Mark.gate ρ.1.1.1.2) (Script.Mark.gate ρ.1.1.2) (Script.Mark.gate ρ.1.2)
        (Script.Mark.gate ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark
        (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock)
        (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.1.2.stock) q38 (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) × Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.1.2.stock) q38 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark
        (Program.script ρ.1.1.1.1.2.toProgram)) × Housing.Stock.Table ρ.1.1.1.1.1.2.stock) (fun ρ => Housing.Stock.Table ρ.1.1.1.1.1.1.2.stock) q38 (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric
        (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark (Program.script ρ.1.1.1.2.toProgram)) × Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) (fun ρ =>
        Housing.Stock.Table ρ.1.1.1.1.1.2.stock) q38 (Transfer.Prog.push ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) × Oracle.World) × ℝ) × Script.Mark
        (Program.script ρ.1.1.1.2.toProgram)) (fun ρ => Script.Mark (Program.script ρ.1.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2))) × Oracle.World) × ℝ) (fun ρ => Script.Mark (Program.script ρ.1.1.1.2.toProgram)) (Mark z) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery
        (Production.shard ρ.2))) × Oracle.World) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (fun ρ => Oracle.World) Oracle.Worlds
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Lyric (Scenery.Stereo ρ.2.toScenery (Production.shard ρ.2))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q105) w)
        (Performance.s z)) (gate z a)) (gate z a)) a) b) a) a) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q25.run (q35.run (q44.run
        (q56.run i)))))⟩, { ua := LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2
                              (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                              (q56.run i)))))))).Sig, ub := q26 (q35.run (q44.run (q56.run i))) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run
                              (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery
                              (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig, a := LinearMap.inr (Grid.𝕜 (Production.frame (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2
                              (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run
                              (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig ∘ₗ q18 (q25.run (q35.run (q44.run (q56.run i)))), b := -LinearMap.inr (Grid.𝕜 (Production.frame (q2
                              (q17.run (q25.run (q35.run (q44.run (q56.run i))))))).g) (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run
                              (q56.run i)))))))).Sig (Scenery.Stereo (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).toScenery (Production.shard (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))))).Sig }⟩, q5 (q17.run
        (q25.run (q35.run (q44.run (q56.run i)))))⟩, (q2 (q17.run (q25.run (q35.run (q44.run (q56.run i)))))).dial.s⟩, Script.Mark.gate (q36 (q44.run (q56.run i)))⟩, Script.Mark.gate (q36 (q44.run (q56.run i)))⟩, q36 (q44.run
        (q56.run i))⟩, q45 (q56.run i)⟩, q36 (q44.run (q56.run i))⟩, q36 (q44.run (q56.run i))⟩) q117 :); have q120 := (fun (q119 : ShelfModel.Sample) => q0 _ _ _ _ (q57 q119) :); have q121 := (Transfer.finish (Echo z w q105 (gate z a)
        (gate z a) a b a a (Performance.s z)) _ q118 q120 :); (Transfer.doneBase q56.stage _ q121 :) :); (Transfer.dischargeProof _ _ _ hr _ q55 q122 :) :); (Transfer.discharge _ _ q38 _ _ q43 q123 :) :);
        (Transfer.discharge _ _ q38 _ _ q34 q124 :) :); (Transfer.discharge _ _ q20 _ _ q24 q125 :) :); (Transfer.discharge _ _ q20 _ _ q16 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Oracle.World) q127 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q129 :)
      exact Transfer.doneClose _ _ q131); clear a b ha hb s t h w hw hr; intro capture w s t a b hr)
  exact hr

def post (u : z.Scalar) (a : z.Table) : z.Table := Housing.Stencil.Post z.env z.stock u a
def pre (a : z.Table) (u : z.Scalar) : z.Table := Housing.Stencil.Pre z.env z.stock a u

theorem play_post {a u} (hu : z.Admits u) (ha : z.Valid a) :
    z.play m (z.post u a) = (z.button m u).comp (z.play m a) := by
  have hp : z.Valid (z.post u a) := by (suffices q0 : ∀ (capture : Production) {u : Housing.Stock.Scalar capture.stock}, Housing.Scalar capture.stock u → ∀ {a : Housing.Stock.Table capture.stock}, Housing.Gate capture.stock a → Housing.Gate capture.stock
                                          (Housing.Stock.post capture.stock u a) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           let q6 := fixed Housing.Env
                                           let q7 := env z
                                           let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q6 Transfer.Prog.empty q7
                                           let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10
                                           let q12 := stock z
                                           let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12
                                           let q23 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) q22
                                           let q40 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q22
                                           have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                             (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q4 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Housing.Env) q6 _ q7 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q4 :);
                                             have q13 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q8 q9 :);
                                             have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q13 :); have q59 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2
                                             (q15.run i)).stock) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run i)).dial.toEnv)
                                             (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q15.stage)
                                             (@Rep.reidx q1 _ _ z.p q2 q3 q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                             (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                             Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run i)).dial.toEnv⟩) (fun i => (q2 (q15.run i)).stock) q18 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Housing.Stock.Scalar ρ.2) q23 _ u _ q16 q21 q17 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q24 :); have q58 := (fun (q26 : Reidx q15.stage)
                                             (q27 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q15.run (q26.run i))).stock (q16 (q26.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2
                                             (q15.run (q26.run i))).dial.toEnv) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
                                             (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q15) q26))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i =>
                                             q2 (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q29 :);
                                             have q31 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q26.run i))).dial.toEnv⟩)
                                             (fun i => (q2 (q15.run (q26.run i))).stock) q28 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q31 :); have q57 := (fun (q33 : Reidx q26.stage)
                                             (q34 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q15.run (q26.run (q33.run i)))).stock) (q35 : Rep q33.stage a q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run (q26.run (q33.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q15) q26) q33))) :);
                                             have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run (q26.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx
                                             (Rep.reidx (Rep.reidx q3 q15) q26) q33) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q37 :); have q39 := (@Transfer.Prog.models_push q33.stage
                                             ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q26.run (q33.run i)))).dial.toEnv⟩) (fun i => (q2 (q15.run (q26.run
                                             (q33.run i)))).stock) q36 q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q40 _ a _ q34 q39 q35 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                             Housing.Gate ρ.1.2 ρ.2) _ _ q41 :); have q56 := (fun (q43 : Reidx q33.stage) (q44 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock (q34
                                             (q43.run i))) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run (q26.run (q33.run (q43.run i))))).dial.toEnv)
                                             (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q43.stage)
                                             (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q33) q43))) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _
                                             (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q33) q43)) :);
                                             have q47 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q26.run (q33.run
                                             (q43.run i))))).dial.toEnv⟩) (fun i => (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.2) q23 _ u _
                                             (fun i => q16 (q26.run (q33.run (q43.run i)))) q47 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q26) q33) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Housing.Stock.Table ρ.1.2) q40 _ a _ (fun i => q34 (q43.run i)) q48 (@Rep.reidx _ _ _ a q34 q35 q43) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (Housing.Stencil.Post._proof_1 q7 q12 u a) _ q49 :); have q51 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ =>
                                             Housing.Stock.Table ρ.2) q40 q22 (post z u a) (fun i => ⟨⟨PUnit.unit, (q2 (q15.run (q26.run (q33.run (q43.run i))))).dial.toEnv⟩, (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock⟩) (fun i =>
                                             Housing.Stock.post (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock (q16 (q26.run (q33.run (q43.run i)))) (q34 (q43.run i))) q47 q50 :); have q52 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                             Housing.Gate ρ.1.2 ρ.2) _ _ q51 :); have q54 := (fun (q53 : ShelfModel.Sample) => q0 _ (q27 (q33.run (q43.run q53))) (q44 q53) :); (Transfer.doneBase q43.stage _ (Transfer.finish (Valid z
                                             (post z u a)) _ q52 q54) :) :); (Transfer.dischargeProof _ _ _ ha _ q42 q56 :) :); (Transfer.discharge _ _ (Table z) _ _ q32 q57 :) :); (Transfer.dischargeProof _ _ _ hu _ q25 q58 :) :);
                                             (Transfer.discharge _ _ (Scalar z) _ _ q14 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q60 :)
                                           exact Transfer.doneClose _ _ q62); clear a u hu ha; intro capture u hu a ha); exact ha.post hu
  rw [z.button_eq m hu, z.slide m ha hp (z.slot u) (Knobs.id _) ?_]
  · exact (Hom.comp_id _).symm
  intro w hw; (suffices q0 : ∀ (P : Production) {u : Housing.Stock.Scalar P.stock}, Housing.Scalar P.stock u → ∀ {a : Housing.Stock.Table P.stock}, Housing.Gate P.stock a → Housing.Gate P.stock
                 (Housing.Stock.post P.stock u a) → ∀ (w : Oracle.World), FQ.Frame.Good (Production.frame P) w → Slides (Production.db P w) P.dial.s (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) u) LinearMap.id
                 (Script.Mark.gate a) (Script.Mark.gate (Housing.Stock.post P.stock u a)) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q4 := fixed Production
                  let q9 := fixed Housing.Env
                  let q10 := env z
                  let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q9 Transfer.Prog.empty q10
                  let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q13
                  let q15 := stock z
                  let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15
                  let q26 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) q25
                  let q42 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q25
                  let q73 := FQ.Input.Map (input z) (padWire z) (padWire z)
                  have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q101 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2
                    (q5.run i)) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                    (env._proof_1 z) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run i)).dial.toEnv) (@Transfer.Prog.models_empty q5.stage) q8 :);
                    have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q7 :); have q16 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i =>
                    ⟨PUnit.unit, (q2 (q5.run i)).dial.toEnv⟩) (fun i => (q2 (q5.run i)).stock) q11 q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q16 :); have q100 := (fun (q18 : Reidx q5.stage)
                    (q19 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q5.run (q18.run i))).stock) (q20 : Rep q18.stage u q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run
                    (q18.run i))).dial.toEnv) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q18.stage)
                    (@Rep.reidx _ q4 _ z.p _ (Rep.reidx q3 q5) q18))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                    (Rep.reidx q3 q5) q18) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q22 :); have q24 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                    Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run i))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run i))).stock) q21 q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                    Housing.Stock.Scalar ρ.2) q26 _ u _ q19 q24 q20 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q27 :); have q99 := (fun (q29 : Reidx q18.stage)
                    (q30 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q5.run (q18.run (q29.run i)))).stock (q19 (q29.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run
                    (q29.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q29.stage)
                    (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q18) q29))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q29.run i))))
                    (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q32 :); have q34 := (@Transfer.Prog.models_push q29.stage
                    ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run i)))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run i)))).stock) q31 q33 :);
                    have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q34 :); have q98 := (fun (q36 : Reidx q29.stage) (q37 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q5.run (q18.run (q29.run
                    (q36.run i))))).stock) (q38 : Rep q36.stage a q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q29.run (q36.run i))))).dial.toEnv)
                    (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _
                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36))) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
                    (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36)) :); have q41 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                    Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run (q36.run i))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run (q36.run i))))).stock) q39 q40 :);
                    have q43 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q42 _ a _ q37 q41 q38 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q43 :); have q97 := (fun
                    (q45 : Reidx q36.stage) (q46 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock (q37 (q45.run i))) => have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45)) :);
                    have q48 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).dial.toEnv) (@Transfer.Prog.models_empty q45.stage) q47 :);
                    have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _
                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45)) :); have q50 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2
                    (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                    Housing.Stock.Scalar ρ.2) q26 _ u _ (fun i => q19 (q29.run (q36.run (q45.run i)))) q50 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q19 q20 q29) q36) q45) :); have q52 := (Transfer.Prog.models_push _
                    (fun ρ => Housing.Stock.Table ρ.1.2) q42 _ a _ (fun i => q37 (q45.run i)) q51 (@Rep.reidx _ _ _ a q37 q38 q45) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (Housing.Stencil.Post._proof_1 q10 q15 u a) _ q52 :);
                    have q54 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q42 q25 (post z u a) (fun i => ⟨⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run
                    (q36.run (q45.run i)))))).dial.toEnv⟩, (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock⟩) (fun i => Housing.Stock.post (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock (q19 (q29.run (q36.run
                    (q45.run i)))) (q37 (q45.run i))) q50 q53 :); have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q54 :); have q96 := (fun (q56 : Reidx q45.stage) (q57 : ∀ (i : ShelfModel.Sample), Housing.Gate
                    (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run i))))))).stock (Housing.Stock.post (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run i))))))).stock (q19 (q29.run (q36.run (q45.run (q56.run i))))) (q37
                    (q45.run (q56.run i))))) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run i))))))) (@Transfer.Prog.models_empty q56.stage)
                    (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45) q56) :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _
                    (frameOf._proof_1 z.p) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run (q18.run (q29.run (q36.run (q45.run
                    (q56.run i)))))))) (@Transfer.Prog.models_empty q56.stage) q61 :); have q70 := (Rep.reidx (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q19 q20 q29) q36) q45) q56 :); have q94 := (fun
                    (q58 : ShelfModel.Sample → Oracle.World) (q59 : Rep q56.stage w q58) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q58 q62 q59 :); have q64 := (Transfer.Prog.tr_readProp _
                    (fun ρ => FQ.Frame.Good ρ.1.2 ρ.2) _ _ q63 :); have q93 := (fun (q65 : Reidx q56.stage) (q66 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run
                    (q65.run i))))))))) (q58 (q65.run i))) => have q67 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45) q56) q65 :);
                    have q68 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))) (@Transfer.Prog.models_empty q65.stage) q67 :);
                    have q69 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ (fun i => q58 (q65.run i)) q68 (Rep.reidx q59 q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ =>
                    Housing.Stock.Scalar ρ.2.stock) (Scalar z) _ u _ (fun i => q19 (q29.run (q36.run (q45.run (q56.run (q65.run i)))))) q68 (Rep.reidx q70 q65) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@slot._proof_1 _ qi1 u) _ q71 :); have q74 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom
                    (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) q73 (Transfer.Prog.push
                    ((_ : PUnit.{1}) × Production) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) w) (slot z u) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q18.run (q29.run
                    (q36.run (q45.run (q56.run (q65.run i)))))))⟩, q58 (q65.run i)⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))).toScenery) (Production.shard (q2 (q5.run
                    (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i))))))))) (q19 (q29.run (q36.run (q45.run (q56.run (q65.run i))))))) q69 q72 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q68 :);
                    have q76 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))))
                    (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q65.stage) q67)) :);
                    have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run
                    (q65.run i)))))))).toScenery (Production.shard (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))))) q76 q75 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 (input z)
                    (padWire z)) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo
                    (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) => Shape.Hom (g := (Production.frame ρ.1.1.2).g) (Scenery.Stereo
                    (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) q73 _ (@Knobs.id ((FQ.Input.sig (input z)).toKnobs)
                    (padWire z)) _ (fun i => LinearMap.id) q74 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.2.stock) (Table z) _ a _ (fun i => q37 (q45.run (q56.run (q65.run i)))) q79
                    (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q37 q38 q45) q56) q65) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q29.run (q36.run
                    (q45.run (q56.run (q65.run i)))))))).dial.toEnv) (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ q68) :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
                    (stock._proof_1 z) _ q68 :); have q83 := (@Transfer.Prog.models_push q65.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run (q36.run
                    (q45.run (q56.run (q65.run i)))))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))).stock) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
                    Housing.Stock.Scalar ρ.2) q26 _ u _ (fun i => q19 (q29.run (q36.run (q45.run (q56.run (q65.run i)))))) q83 (Rep.reidx q70 q65) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.2) q42 _ a _
                    (fun i => q37 (q45.run (q56.run (q65.run i)))) q84 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q37 q38 q45) q56) q65) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Housing.Stencil.Post._proof_1 q10 q15 u a) _ q85 :); have q87 := (@Transfer.Prog.models_push q65.stage ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g)
                    (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) × Shape.Hom (g := (Production.frame ρ.1.1.2).g)
                    (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) × Housing.Stock.Table
                    (d := (Production.toProgram ρ.1.1.1.2).dial.d) (Production.toProgram ρ.1.1.1.2).stock) (fun ρ => Housing.Stock.Table ρ.1.1.1.1.2.stock) (Table z) (@Transfer.Prog.push (@Sigma (@Sigma
                    ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))
                    (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)))) (fun (ρ : @Sigma ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom
                    ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)))) => @Shape.Hom ((Production.frame ρ.1.1.2).g)
                    (Scenery.Stereo ρ.1.1.2.toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo ρ.1.1.2.toScenery (Production.shard ρ.1.1.2)))) (fun ρ => Housing.Stock.Table ρ.1.1.1.2.stock) (Table z) (@Transfer.Prog.push (@Sigma
                    ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))
                    (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)))) (fun (ρ : @Sigma ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom
                    ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)))) => @Shape.Hom ((Production.frame ρ.1.1.2).g)
                    (Scenery.Stereo ρ.1.1.2.toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo ρ.1.1.2.toScenery (Production.shard ρ.1.1.2))) q73 (@Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun
                    (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) q73
                    (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) w) (slot z u)) (@Knobs.id ((FQ.Input.sig
                    (input z)).toKnobs) (padWire z))) a) (post z u a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))⟩, q58 (q65.run i)⟩, Stage.slotMul (Scenery.stage (q2 (q5.run (q18.run
                    (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))).toScenery) (Production.shard (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i))))))))) (q19 (q29.run (q36.run (q45.run (q56.run
                    (q65.run i))))))⟩, LinearMap.id⟩, q37 (q45.run (q56.run (q65.run i)))⟩) (fun i => Housing.Stock.post (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q56.run (q65.run i)))))))).stock (q19 (q29.run (q36.run (q45.run
                    (q56.run (q65.run i)))))) (q37 (q45.run (q56.run (q65.run i))))) q80 q86 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => Slides (Production.db ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) ρ.1.1.1.1.1.2.dial.s ρ.1.1.1.2 ρ.1.1.2
                    (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2)) _ _ q87 :); have q91 := (fun (q89 : ShelfModel.Sample) => q0 _ (q30 (q36.run (q45.run (q56.run (q65.run q89))))) (q46 (q56.run (q65.run q89))) (q57 (q65.run q89)) _
                    (q66 q89) :); (Transfer.doneBase q65.stage _ (Transfer.finish _ _ q88 q91) :) :); (Transfer.dischargeProof _ _ _ hw _ q64 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _
                    (@Transfer.tr_std q56.stage Type Oracle.World) q94 :) :); (Transfer.dischargeProof _ _ _ hp _ q55 q96 :) :); (Transfer.dischargeProof _ _ _ ha _ q44 q97 :) :); (Transfer.discharge _ _ (Table z) _ _ q35 q98 :) :);
                    (Transfer.dischargeProof _ _ _ hu _ q28 q99 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q17 q100 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q101 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q103 :)
                  exact Transfer.doneClose _ _ q105); clear a u hu ha hp w hw; intro P u hu a ha hp w hw)
  exact (P.voice hw).post u a hu ha hp

theorem play_pre {a u} (ha : z.Valid a) (hu : z.Admits u) :
    z.play m (z.pre a u) = (z.play m a).comp (z.button m u) := by
  have hp : z.Valid (z.pre a u) := by (suffices q0 : ∀ (capture : Production) {u : Housing.Stock.Scalar capture.stock}, Housing.Scalar capture.stock u → ∀ {a : Housing.Stock.Table capture.stock}, Housing.Gate capture.stock a → Housing.Gate capture.stock
                                         (Housing.Stock.pre capture.stock a u) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          let q6 := fixed Housing.Env
                                          let q7 := env z
                                          let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q6 Transfer.Prog.empty q7
                                          let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10
                                          let q12 := stock z
                                          let q22 := Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12
                                          let q23 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) q22
                                          let q40 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q22
                                          have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                            (fixed Production) _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q4 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Env) q6 _ q7 _ (fun i => (q2 i).dial.toEnv) (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q4 :);
                                            have q13 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 i).dial.toEnv⟩) (fun i => (q2 i).stock) q8 q9 :);
                                            have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q13 :); have q60 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2
                                            (q15.run i)).stock) (q17 : Rep q15.stage u q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run i)).dial.toEnv)
                                            (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q15.stage)
                                            (@Rep.reidx q1 _ _ z.p q2 q3 q15))) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                            (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q19 :); have q21 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                                            Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run i)).dial.toEnv⟩) (fun i => (q2 (q15.run i)).stock) q18 q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Stock.Scalar ρ.2) q23 _ u _ q16 q21 q17 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q24 :); have q59 := (fun (q26 : Reidx q15.stage)
                                            (q27 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q15.run (q26.run i))).stock (q16 (q26.run i))) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2
                                            (q15.run (q26.run i))).dial.toEnv) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _
                                            (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q15) q26))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                            (q15.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q15) q26) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q29 :);
                                            have q31 := (@Transfer.Prog.models_push q26.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q26.run i))).dial.toEnv⟩)
                                            (fun i => (q2 (q15.run (q26.run i))).stock) q28 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q31 :); have q58 := (fun (q33 : Reidx q26.stage)
                                            (q34 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q15.run (q26.run (q33.run i)))).stock) (q35 : Rep q33.stage a q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                            Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run (q26.run (q33.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _
                                            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx q3 q15) q26) q33))) :);
                                            have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q15.run (q26.run (q33.run i)))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx
                                            (Rep.reidx (Rep.reidx q3 q15) q26) q33) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q37 :); have q39 := (@Transfer.Prog.models_push q33.stage
                                            ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q26.run (q33.run i)))).dial.toEnv⟩) (fun i => (q2 (q15.run (q26.run
                                            (q33.run i)))).stock) q36 q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q40 _ a _ q34 q39 q35 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                            Housing.Gate ρ.1.2 ρ.2) _ _ q41 :); have q57 := (fun (q43 : Reidx q33.stage) (q44 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock (q34
                                            (q43.run i))) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q6 _ q7 _ (fun i => (q2 (q15.run (q26.run (q33.run (q43.run i))))).dial.toEnv)
                                            (@Transfer.Prog.models_empty q43.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q6 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q43.stage)
                                            (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q33) q43))) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _
                                            (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q26) q33) q43)) :);
                                            have q47 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 q12 (fun i => ⟨PUnit.unit, (q2 (q15.run (q26.run (q33.run
                                            (q43.run i))))).dial.toEnv⟩) (fun i => (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q40 _ a _
                                            (fun i => q34 (q43.run i)) q47 (@Rep.reidx _ _ _ a q34 q35 q43) :); have q49 := (Rep.reidx (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q16 q17 q26) q33) q43 :);
                                            have q50 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q23 _ u _ (fun i => q16 (q26.run (q33.run (q43.run i)))) q48 q49 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _
                                            (Housing.Stencil.Pre._proof_1 q7 q12 a u) _ q50 :); have q52 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ =>
                                            Housing.Stock.Table ρ.2) q40 q22 (pre z a u) (fun i => ⟨⟨PUnit.unit, (q2 (q15.run (q26.run (q33.run (q43.run i))))).dial.toEnv⟩, (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock⟩) (fun i =>
                                            Housing.Stock.pre (q2 (q15.run (q26.run (q33.run (q43.run i))))).stock (q34 (q43.run i)) (q16 (q26.run (q33.run (q43.run i))))) q47 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                            Housing.Gate ρ.1.2 ρ.2) _ _ q52 :); have q55 := (fun (q54 : ShelfModel.Sample) => q0 _ (q27 (q33.run (q43.run q54))) (q44 q54) :); (Transfer.doneBase q43.stage _ (Transfer.finish (Valid z
                                            (pre z a u)) _ q53 q55) :) :); (Transfer.dischargeProof _ _ _ ha _ q42 q57 :) :); (Transfer.discharge _ _ (Table z) _ _ q32 q58 :) :); (Transfer.dischargeProof _ _ _ hu _ q25 q59 :) :);
                                            (Transfer.discharge _ _ (Scalar z) _ _ q14 q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q61 :)
                                          exact Transfer.doneClose _ _ q63); clear a u ha hu; intro capture u hu a ha); exact ha.pre hu
  rw [z.button_eq m hu, ← z.slide m hp ha (Knobs.id _) (z.slot u) ?_]
  · exact (Hom.id_comp _).symm
  intro w hw; (suffices q0 : ∀ (P : Production) {u : Housing.Stock.Scalar P.stock}, Housing.Scalar P.stock u → ∀ {a : Housing.Stock.Table P.stock}, Housing.Gate P.stock a → Housing.Gate P.stock
                 (Housing.Stock.pre P.stock a u) → ∀ (w : Oracle.World), FQ.Frame.Good (Production.frame P) w → Slides (Production.db P w) P.dial.s LinearMap.id (Stage.slotMul (Scenery.stage P.toScenery) (Production.shard P) u)
                 (Script.Mark.gate (Housing.Stock.pre P.stock a u)) (Script.Mark.gate a) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q4 := fixed Production
                  let q9 := fixed Housing.Env
                  let q10 := env z
                  let q13 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) q9 Transfer.Prog.empty q10
                  let q14 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q13
                  let q15 := stock z
                  let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15
                  let q26 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Scalar ρ.2) q25
                  let q42 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q25
                  let q75 := FQ.Input.Map (input z) (padWire z) (padWire z)
                  have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q101 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2
                    (q5.run i)) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
                    (env._proof_1 z) _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run i)).dial.toEnv) (@Transfer.Prog.models_empty q5.stage) q8 :);
                    have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q7 :); have q16 := (@Transfer.Prog.models_push q5.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i =>
                    ⟨PUnit.unit, (q2 (q5.run i)).dial.toEnv⟩) (fun i => (q2 (q5.run i)).stock) q11 q12 :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Scalar ρ.2) _ _ q16 :); have q100 := (fun (q18 : Reidx q5.stage)
                    (q19 : (i : ShelfModel.Sample) → Housing.Stock.Scalar (q2 (q5.run (q18.run i))).stock) (q20 : Rep q18.stage u q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run
                    (q18.run i))).dial.toEnv) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q18.stage)
                    (@Rep.reidx _ q4 _ z.p _ (Rep.reidx q3 q5) q18))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx
                    (Rep.reidx q3 q5) q18) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q22 :); have q24 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                    Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run i))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run i))).stock) q21 q23 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                    Housing.Stock.Scalar ρ.2) q26 _ u _ q19 q24 q20 :); have q28 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Scalar ρ.1.2 ρ.2) _ _ q27 :); have q99 := (fun (q29 : Reidx q18.stage)
                    (q30 : ∀ (i : ShelfModel.Sample), Housing.Scalar (q2 (q5.run (q18.run (q29.run i)))).stock (q19 (q29.run i))) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run
                    (q29.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q29.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q29.stage)
                    (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q18) q29))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q29.run i))))
                    (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q32 :); have q34 := (@Transfer.Prog.models_push q29.stage
                    ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run i)))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run i)))).stock) q31 q33 :);
                    have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Housing.Stock.Table ρ.2) _ _ q34 :); have q98 := (fun (q36 : Reidx q29.stage) (q37 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q5.run (q18.run (q29.run
                    (q36.run i))))).stock) (q38 : Rep q36.stage a q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q29.run (q36.run i))))).dial.toEnv)
                    (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _
                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36))) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
                    (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36)) :); have q41 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                    Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run (q36.run i))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run (q36.run i))))).stock) q39 q40 :);
                    have q43 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q42 _ a _ q37 q41 q38 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q43 :); have q97 := (fun
                    (q45 : Reidx q36.stage) (q46 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock (q37 (q45.run i))) => have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45)) :);
                    have q48 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).dial.toEnv) (@Transfer.Prog.models_empty q45.stage) q47 :);
                    have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _
                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45)) :); have q50 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2
                    (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                    Housing.Stock.Table ρ.2) q42 _ a _ (fun i => q37 (q45.run i)) q50 (@Rep.reidx _ _ _ a q37 q38 q45) :); have q52 := (Rep.reidx (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u q19 q20 q29) q36) q45 :);
                    have q53 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q26 _ u _ (fun i => q19 (q29.run (q36.run (q45.run i)))) q51 q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _
                    (Housing.Stencil.Pre._proof_1 q10 q15 a u) _ q53 :); have q55 := (@Transfer.Prog.models_push q45.stage ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) q42 q25 (pre z a u)
                    (fun i => ⟨⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).dial.toEnv⟩, (q2 (q5.run (q18.run (q29.run (q36.run (q45.run i)))))).stock⟩) (fun i => Housing.Stock.pre (q2 (q5.run (q18.run (q29.run
                    (q36.run (q45.run i)))))).stock (q37 (q45.run i)) (q19 (q29.run (q36.run (q45.run i))))) q50 q54 :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q55 :); have q96 := (fun
                    (q57 : Reidx q45.stage) (q58 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run i))))))).stock (Housing.Stock.pre (q2 (q5.run (q18.run (q29.run (q36.run (q45.run
                    (q57.run i))))))).stock (q37 (q45.run (q57.run i))) (q19 (q29.run (q36.run (q45.run (q57.run i))))))) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q29.run
                    (q36.run (q45.run (q57.run i))))))) (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45) q57) :);
                    have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run
                    (q18.run (q29.run (q36.run (q45.run (q57.run i)))))))) (@Transfer.Prog.models_empty q57.stage) q62 :); have q94 := (fun (q59 : ShelfModel.Sample → Oracle.World) (q60 : Rep q57.stage w q59) =>
                    have q64 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q59 q63 q60 :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Frame.Good ρ.1.2 ρ.2) _ _ q64 :); have q93 := (fun
                    (q66 : Reidx q57.stage) (q67 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i))))))))) (q59 (q66.run i))) => have q68 := (Rep.reidx
                    (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q29) q36) q45) q57) q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                    Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))) (@Transfer.Prog.models_empty q66.stage) q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                    Oracle.World) Oracle.Worlds _ w _ (fun i => q59 (q66.run i)) q69 (Rep.reidx q60 q66) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                    FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i))))))))) (@Transfer.Prog.models_empty q66.stage)
                    (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q66.stage) q68)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                    Shape ρ.2.g) (FQ.Input.shapes (input z)) _ ((padWire z).val) _ (fun i => Scenery.Stereo (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))).toScenery (Production.shard (q2 (q5.run (q18.run
                    (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))))) q72 q71 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 (input z) (padWire z)) _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun
                    (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
                    (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) q75 _ (@Knobs.id ((FQ.Input.sig (input z)).toKnobs) (padWire z)) _ (fun i => LinearMap.id) q70 q74 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
                    (@slot._proof_1 _ qi1 u) _ (@Transfer.Prog.models_push _ _ _ _ _ u _ _ q69 (@Rep.reidx _ _ _ u _ (@Rep.reidx _ _ _ u _ q52 q57) q66)) :); have q78 := (@Transfer.Prog.models_push q66.stage
                    ((ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
                    (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo
                    (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) => Shape.Hom (g := (Production.frame ρ.1.1.2).g) (Scenery.Stereo
                    (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) q75 (@Transfer.Prog.push
                    ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))
                    (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) q75 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ =>
                    Production) q4 Transfer.Prog.empty z.p) w) (@Knobs.id ((FQ.Input.sig (input z)).toKnobs) (padWire z))) (slot z u) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))⟩, q59
                    (q66.run i)⟩, LinearMap.id⟩) (fun i => Stage.slotMul (Scenery.stage (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))).toScenery) (Production.shard (q2 (q5.run (q18.run (q29.run (q36.run (q45.run
                    (q57.run (q66.run i))))))))) (q19 (q29.run (q36.run (q45.run (q57.run (q66.run i))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) q9 _ q10 _ (fun i => (q2 (q5.run (q18.run (q29.run
                    (q36.run (q45.run (q57.run (q66.run i)))))))).dial.toEnv) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (env._proof_1 z) _ q69) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
                    (stock._proof_1 z) _ q69 :); have q81 := (@Transfer.Prog.models_push q66.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q14 q13 q15 (fun i => ⟨PUnit.unit, (q2 (q5.run (q18.run (q29.run (q36.run
                    (q45.run (q57.run (q66.run i)))))))).dial.toEnv⟩) (fun i => (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))).stock) q79 q80 :); have q82 := (Rep.reidx (@Rep.reidx _ _ _ a _
                    (@Rep.reidx _ _ _ a q37 q38 q45) q57) q66 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q42 _ a _ (fun i => q37 (q45.run (q57.run (q66.run i)))) q81 q82 :);
                    have q84 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Scalar ρ.1.2) q26 _ u _ (fun i => q19 (q29.run (q36.run (q45.run (q57.run (q66.run i)))))) q83 (@Rep.reidx _ _ _ u _
                    (@Rep.reidx _ _ _ u _ q52 q57) q66) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Housing.Stencil.Pre._proof_1 q10 q15 a u) _ q84 :); have q86 := (@Transfer.Prog.models_push q66.stage
                    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
                    (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) × Shape.Hom (g := (Production.frame ρ.1.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo
                    (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) (fun ρ => Housing.Stock.Table ρ.1.1.1.2.stock) (Table z) (@Transfer.Prog.push (@Sigma ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun
                    (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))))
                    (fun (ρ : @Sigma ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery
                    (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)))) => @Shape.Hom ((Production.frame ρ.1.1.2).g) (Scenery.Stereo ρ.1.1.2.toScenery (Production.shard ρ.1.1.2))
                    (Scenery.Stereo ρ.1.1.2.toScenery (Production.shard ρ.1.1.2))) q75 (@Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => @Shape.Hom
                    ((Production.frame ρ.1.2).g) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2)) (Scenery.Stereo ρ.1.2.toScenery (Production.shard ρ.1.2))) q75 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                    Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) w) (@Knobs.id ((FQ.Input.sig (input z)).toKnobs) (padWire z))) (slot z u)) (pre z a u) (fun i =>
                    ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))⟩, q59 (q66.run i)⟩, LinearMap.id⟩, Stage.slotMul (Scenery.stage (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run
                    (q66.run i)))))))).toScenery) (Production.shard (q2 (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i))))))))) (q19 (q29.run (q36.run (q45.run (q57.run (q66.run i))))))⟩) (fun i => Housing.Stock.pre (q2
                    (q5.run (q18.run (q29.run (q36.run (q45.run (q57.run (q66.run i)))))))).stock (q37 (q45.run (q57.run (q66.run i)))) (q19 (q29.run (q36.run (q45.run (q57.run (q66.run i))))))) q78 q85 :);
                    have q87 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.2.stock) (Table z) _ a _ (fun i => q37 (q45.run (q57.run (q66.run i)))) q86 q82 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                    Slides (Production.db ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) ρ.1.1.1.1.1.2.dial.s ρ.1.1.1.2 ρ.1.1.2 (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2)) _ _ q87 :); have q91 := (fun (q89 : ShelfModel.Sample) => q0 _ (q30 (q36.run
                    (q45.run (q57.run (q66.run q89))))) (q46 (q57.run (q66.run q89))) (q58 (q66.run q89)) _ (q67 q89) :); (Transfer.doneBase q66.stage _ (Transfer.finish _ _ q88 q91) :) :); (Transfer.dischargeProof _ _ _ hw _ q65 q93 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage Type Oracle.World) q94 :) :); (Transfer.dischargeProof _ _ _ hp _ q56 q96 :) :); (Transfer.dischargeProof _ _ _ ha _ q44 q97 :) :); (Transfer.discharge _ _
                    (Table z) _ _ q35 q98 :) :); (Transfer.dischargeProof _ _ _ hu _ q28 q99 :) :); (Transfer.discharge _ _ (Scalar z) _ _ q17 q100 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q101 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q103 :)
                  exact Transfer.doneClose _ _ q105); clear a u ha hu hp w hw; intro P u hu a ha hp w hw)
  exact (P.voice hw).pre u a hu ha hp

theorem play_lane (a k) :
    (z.channel m k).comp (z.play m a) = (z.play m a).comp (z.channel m k) := by
  by_cases ha : z.Valid a
  · apply z.slide m ha ha (z.lane k) (z.lane k)
    intro w hw; (suffices q0 : ∀ (P : Production) (a : Housing.Stock.Table P.stock), Housing.Gate P.stock a → ∀ (w : Oracle.World), FQ.Frame.Good
                   (Production.frame P) w → ∀ (k : (Scenery.stage P.toScenery).D → (Scenery.stage P.toScenery).D → ℤ), Slides (Production.db P w) P.dial.s (Stage.laneMul (Scenery.stage P.toScenery) (Production.shard P) k) (Stage.laneMul
                   (Scenery.stage P.toScenery) (Production.shard P) k) (Script.Mark.gate a) (Script.Mark.gate a) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
                    let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10
                    let q40 := FQ.Input.Map (input z) (padWire z) (padWire z)
                    have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q57 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                      (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv)
                      (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q6 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                      Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q8 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Housing.Stock.Table ρ.2) _ _ q12 :); have q56 := (fun (q14 : Reidx q4.stage) (q15 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q4.run (q14.run i))).stock) (q16 : Rep q14.stage a q15) =>
                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q14.run i))).dial.toEnv) (@Transfer.Prog.models_empty q14.stage)
                      (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q14))) :);
                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q4) q14) :);
                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q18 :); have q20 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i =>
                      ⟨PUnit.unit, (q2 (q4.run (q14.run i))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run i))).stock) q17 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.readType
                      ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10
                      (stock z))) _ a _ q15 q20 q16 :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q21 :); have q55 := (fun (q23 : Reidx q14.stage) (q24 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2
                      (q4.run (q14.run (q23.run i)))).stock (q15 (q23.run i))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q23.run i))))
                      (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q23) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ q27 :); have q29 := (Transfer.Prog.models_push _
                      (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i => Production.frame (q2 (q4.run (q14.run (q23.run i))))) (@Transfer.Prog.models_empty q23.stage) q28 :); have q53 := (fun
                      (q25 : ShelfModel.Sample → Oracle.World) (q26 : Rep q23.stage w q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q25 q29 q26 :); have q31 := (Transfer.Prog.tr_readProp _
                      (fun ρ => FQ.Frame.Good ρ.1.2 ρ.2) _ _ q30 :); have q52 := (fun (q32 : Reidx q23.stage) (q33 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q4.run (q14.run (q23.run (q32.run i)))))) (q25
                      (q32.run i))) => have q50 := (fun (q34 : Reidx q32.stage) (q35 : (i : ShelfModel.Sample) → (Scenery.stage (q2 (q4.run (q14.run (q23.run (q32.run (q34.run i)))))).toScenery).D → (Scenery.stage (q2 (q4.run (q14.run
                      (q23.run (q32.run (q34.run i)))))).toScenery).D → ℤ) (q36 : Rep q34.stage k q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q23.run
                      (q32.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q23) q32) q34) :); have q38 := (Transfer.Prog.models_push _
                      (fun ρ => Oracle.World) Oracle.Worlds _ w _ (fun i => q25 (q32.run (q34.run i))) q37 (Rep.reidx (Rep.reidx q26 q32) q34) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (@lane._proof_1 _ qi1 k) _
                      (@Transfer.Prog.models_push _ _ _ _ _ k _ q35 q37 q36) :); have q41 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun
                      (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
                      (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                      (fixed Production) Transfer.Prog.empty z.p) w) (lane z k) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q14.run (q23.run (q32.run (q34.run i)))))⟩, q25 (q32.run (q34.run i))⟩) (fun i => Stage.laneMul (Scenery.stage (q2 (q4.run
                      (q14.run (q23.run (q32.run (q34.run i)))))).toScenery) (Production.shard (q2 (q4.run (q14.run (q23.run (q32.run (q34.run i))))))) (q35 i)) q38 q39 :); have q42 := (@Transfer.Prog.models_push q34.stage
                      ((ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
                      (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo
                      (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) => Shape.Hom (g := (Production.frame ρ.1.1.2).g) (Scenery.Stereo
                      (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) q40 (Transfer.Prog.push
                      ((_ : (_ : PUnit.{1}) × Production) × Oracle.World) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery
                      (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) =>
                      Oracle.World) Oracle.Worlds (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) w) (lane z k)) (lane z k) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q14.run (q23.run
                      (q32.run (q34.run i)))))⟩, q25 (q32.run (q34.run i))⟩, Stage.laneMul (Scenery.stage (q2 (q4.run (q14.run (q23.run (q32.run (q34.run i)))))).toScenery) (Production.shard (q2 (q4.run (q14.run (q23.run (q32.run
                      (q34.run i))))))) (q35 i)⟩) (fun i => Stage.laneMul (Scenery.stage (q2 (q4.run (q14.run (q23.run (q32.run (q34.run i)))))).toScenery) (Production.shard (q2 (q4.run (q14.run (q23.run (q32.run (q34.run i)))))))
                      (q35 i)) q41 q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.2.stock) (Table z) _ a _ (fun i => q15 (q23.run (q32.run (q34.run i)))) q42 (@Rep.reidx _ _ _ a _
                      (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q15 q16 q23) q32) q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.2.stock) (Table z) _ a _ (fun i => q15 (q23.run (q32.run
                      (q34.run i)))) q43 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q15 q16 q23) q32) q34) :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => Slides
                      (Production.db ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) ρ.1.1.1.1.1.2.dial.s ρ.1.1.1.2 ρ.1.1.2 (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2)) _ _ q44 :); have q48 := (fun (q46 : ShelfModel.Sample) => q0 _ _ (q24 (q32.run
                      (q34.run q46))) _ (q33 (q34.run q46)) (q35 q46) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q45 q48) :) :); (Transfer.discharge _ _ (Lane z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                      (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q23) q32))) q50 :) :);
                      (Transfer.dischargeProof _ _ _ hw _ q31 q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type Oracle.World) q53 :) :); (Transfer.dischargeProof _ _ _ ha _ q22 q55 :) :); (Transfer.discharge _ _
                      (Table z) _ _ q13 q56 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q59 :)
                    exact Transfer.doneClose _ _ q61); clear a k ha w hw; intro P a ha w hw k)
    exact (P.voice hw).lane a k ha
  · ext; simp [z.play_invalid m ha]

theorem play_missing {a} (ha : z.Valid a)
    (h : Housing.Stencil.Miss z.env z.stock a) : z.play m a = 0 := by
  have he := z.slide m ha ha (Knobs.id _) 0 (by
    intro w hw; (suffices q0 : ∀ (P : Production) {a : Housing.Stock.Table P.stock}, Housing.Gate P.stock a → Housing.Missing P.dial.toEnv P.stock a → ∀ (w : Oracle.World), FQ.Frame.Good (Production.frame P) w → Slides
                   (Production.db P w) P.dial.s LinearMap.id 0 (Script.Mark.gate a) (Script.Mark.gate a) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q10 := Transfer.Prog.push PUnit.{1} (fun ρ => Housing.Env) (fixed Housing.Env) Transfer.Prog.empty (env z)
                    let q11 := Transfer.Prog.readType ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q10
                    let q21 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Housing.Env) × Housing.Stock ρ.2.d) (fun ρ => Housing.Stock.Table ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10
                      (stock z))
                    let q44 := padWire z
                    let q50 := FQ.Input.Map (input z) q44 q44
                    have q52 := FQ.Input.instZeroElMap._proof_1 (input z) q44 q44
                    have q72 := fun (q1 : ShelfModel.Stage) => have q70 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q68 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                      (q4.run i)) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                      have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (env._proof_1 z) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run i)).dial.toEnv)
                      (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q6 :); have q12 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ =>
                      Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run i)).dial.toEnv⟩) (fun i => (q2 (q4.run i)).stock) q8 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      Housing.Stock.Table ρ.2) _ _ q12 :); have q67 := (fun (q14 : Reidx q4.stage) (q15 : (i : ShelfModel.Sample) → Housing.Stock.Table (q2 (q4.run (q14.run i))).stock) (q16 : Rep q14.stage a q15) =>
                      have q17 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q14.run i))).dial.toEnv) (@Transfer.Prog.models_empty q14.stage)
                      (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q14))) :);
                      have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q4) q14) :);
                      have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q18 :); have q20 := (@Transfer.Prog.models_push q14.stage ((_ : PUnit.{1}) × Housing.Env) (fun ρ => Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i =>
                      ⟨PUnit.unit, (q2 (q4.run (q14.run i))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run i))).stock) q17 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q21 _ a _ q15 q20 q16 :);
                      have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => Housing.Gate ρ.1.2 ρ.2) _ _ q22 :); have q66 := (fun (q24 : Reidx q14.stage) (q25 : ∀ (i : ShelfModel.Sample), Housing.Gate (q2 (q4.run (q14.run (q24.run i)))).stock
                      (q15 (q24.run i))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Housing.Env) (fixed Housing.Env) _ (env z) _ (fun i => (q2 (q4.run (q14.run (q24.run i)))).dial.toEnv) (@Transfer.Prog.models_empty q24.stage)
                      (@Transfer.Prog.rep_read _ _ _ _ _ _ (env._proof_1 z) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx
                      (Rep.reidx q3 q4) q14) q24))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage)
                      (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (stock._proof_1 z) _ q27 :); have q29 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Housing.Env)
                      (fun ρ => Housing.Stock ρ.2.d) q11 q10 (stock z) (fun i => ⟨PUnit.unit, (q2 (q4.run (q14.run (q24.run i)))).dial.toEnv⟩) (fun i => (q2 (q4.run (q14.run (q24.run i)))).stock) q26 q28 :);
                      have q30 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.2) q21 _ a _ (fun i => q15 (q24.run i)) q29 (@Rep.reidx _ _ _ a q15 q16 q24) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      Housing.Missing ρ.1.1.2 ρ.1.2 ρ.2) _ _ q30 :); have q65 := (fun (q32 : Reidx q24.stage) (q33 : ∀ (i : ShelfModel.Sample), Housing.Missing (q2 (q4.run (q14.run (q24.run (q32.run i))))).dial.toEnv (q2 (q4.run (q14.run
                      (q24.run (q32.run i))))).stock (q15 (q24.run (q32.run i)))) => have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                      (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) q32)) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _
                      ((input z).f) _ (fun i => Production.frame (q2 (q4.run (q14.run (q24.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) q36 :); have q63 := (fun (q34 : ShelfModel.Sample → Oracle.World)
                      (q35 : Rep q32.stage w q34) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ q34 q37 q35 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      FQ.Frame.Good ρ.1.2 ρ.2) _ _ q38 :); have q62 := (fun (q40 : Reidx q32.stage) (q41 : ∀ (i : ShelfModel.Sample), FQ.Frame.Good (Production.frame (q2 (q4.run (q14.run (q24.run (q32.run (q40.run i))))))) (q34
                      (q40.run i))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q14.run (q24.run (q32.run (q40.run i)))))) (@Transfer.Prog.models_empty q40.stage)
                      (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) q32) q40) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Oracle.World) Oracle.Worlds _ w _ (fun i => q34
                      (q40.run i)) q42 (Rep.reidx q35 q40) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q40.stage)
                      (@Rep.reidx _ _ _ z.p _ (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q14) q24) q32) q40)) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => FQ.Frame) (fixed FQ.Frame) _ ((input z).f) _ (fun i =>
                      Production.frame (q2 (q4.run (q14.run (q24.run (q32.run (q40.run i))))))) (@Transfer.Prog.models_empty q40.stage) q45 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (padWire._proof_1 z) _ q42 :);
                      have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (FQ.Input.shapes (input z)) _ q44.val _ (fun i => Scenery.Stereo (q2 (q4.run (q14.run (q24.run (q32.run (q40.run i)))))).toScenery (Production.shard (q2
                      (q4.run (q14.run (q24.run (q32.run (q40.run i)))))))) q46 q47 :); have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (FQ.Input.knobs._proof_1 (input z) q44) _ q48 :); have q51 := (Transfer.Prog.models_push _ (fun
                      (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) => Shape.Hom (g := (Production.frame ρ.1.2).g) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo
                      (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) q50 _ (@Knobs.id ((FQ.Input.sig (input z)).toKnobs) q44) _ (fun i => LinearMap.id) q43 q49 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ q52 _
                      (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q48 q47) :); have q54 := (Transfer.Prog.models_push _ (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × Oracle.World) × Shape.Hom (g := (Production.frame ρ.1.2).g)
                      (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.2).toScenery (Production.shard ρ.1.2))) => Shape.Hom (g := (Production.frame ρ.1.1.2).g)
                      (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2)) (Scenery.Stereo (Production.toProgram ρ.1.1.2).toScenery (Production.shard ρ.1.1.2))) q50 _ 0 _ (fun i => 0) q51 q53 :);
                      have q55 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.2.stock) (Table z) _ a _ (fun i => q15 (q24.run (q32.run (q40.run i)))) q54 (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _
                      (@Rep.reidx _ _ _ a q15 q16 q24) q32) q40) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Housing.Stock.Table ρ.1.1.1.1.2.stock) (Table z) _ a _ (fun i => q15 (q24.run (q32.run (q40.run i)))) q55
                      (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a _ (@Rep.reidx _ _ _ a q15 q16 q24) q32) q40) :); have q57 := (Transfer.Prog.tr_readProp _ (fun ρ => Slides
                      (Production.db ρ.1.1.1.1.1.2 ρ.1.1.1.1.2) ρ.1.1.1.1.1.2.dial.s ρ.1.1.1.2 ρ.1.1.2 (Script.Mark.gate ρ.1.2) (Script.Mark.gate ρ.2)) _ _ q56 :); have q60 := (fun (q58 : ShelfModel.Sample) => q0 _ (q25 (q32.run
                      (q40.run q58))) (q33 (q40.run q58)) _ (q41 q58) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q57 q60) :) :); (Transfer.dischargeProof _ _ _ hw _ q39 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _
                      (@Transfer.tr_std q32.stage Type Oracle.World) q63 :) :); (Transfer.dischargeProof _ _ _ h _ q31 q65 :) :); (Transfer.dischargeProof _ _ _ ha _ q23 q66 :) :); (Transfer.discharge _ _ (Table z) _ _ q13 q67 :) :);
                      (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q70 :)
                    exact Transfer.doneClose _ _ q72); clear a ha h w hw; intro P a ha h w hw)
    exact (P.voice hw).missing a ha h)
  change (Hom.id (z.hall m)).comp _ = (z.play m a).comp 0 at he
  rw [Hom.id_comp] at he
  rw [he]; ext; simp

end OAI.NumberTheory.EllipticRank.Casting.Performance
