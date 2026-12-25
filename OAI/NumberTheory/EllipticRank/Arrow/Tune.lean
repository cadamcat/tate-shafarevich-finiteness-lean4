-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Arrow.Solo
public import OAI.NumberTheory.EllipticRank.Arrow.Genre

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
set_option allowUnsafeReducibility true
attribute [local reducible] Knobs.prod FQ.Input.pair FQ.Input.pairShape FQ.Input.reg padWire

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

abbrev Tune := z.input.Genre z.padWire

set_option maxHeartbeats 4000000 in
/-- Price echo at a world: report entropy ≤ four capacities plus
target rate there plus `e`. -/
def Echo (w : Oracle.Worlds) (l : z.Tune) (x y : z.Mark)
    (a b c d : z.Table) (e : ℝˢ) :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard
    (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).dial.d)
    (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)).stock) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame
    (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) × Housing.Stock.Table
    (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)).stock) => Lyric.Echo (g := (Production.frame
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).1).2)).g) (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2) (Production.db
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2))
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (Script.Mark.gate
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Script.Mark.gate (delta% (delta% (delta% ρ.1).1).2)) (Script.Mark.gate (delta% (delta% ρ.1).2)) (Script.Mark.gate (delta% ρ.2))) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard
    (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).dial.d)
    (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).stock) (fun (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame
    (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) × Housing.Stock.Table
    (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).stock) => Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).1).2)).stock) (Table z) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame
    (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) (fun
    (ρ : (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard
    (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) => Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).dial.d)
    (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)).stock) (Table z) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric
    (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) (fun
    (ρ : (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard
    (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) × Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) => Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)).stock) (Table z) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g)
    (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark
    (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) (fun (ρ : (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo
    (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) × Script.Mark (Program.script
    (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) => Housing.Stock.Table (d := (Production.toProgram (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).dial.d) (Production.toProgram
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)).stock) (Table z) (Transfer.Prog.push ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo
    (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (fun
    (ρ : (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) × Script.Mark
    (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) => Script.Mark (Program.script (Production.toProgram (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)))) (Mark z) (Transfer.Prog.push
    ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) (fun
    (ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) × ℝ) => Script.Mark
    (Program.script (Production.toProgram (delta% (delta% (delta% (delta% ρ.1).1).1).2)))) (Mark z) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo
    (Production.toProgram (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) (fun (ρ : (_ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram
    (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) × Oracle.World) => ℝ) (fixed ℝ) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram
    (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram (delta% ρ.2)).toScenery (Production.shard
    (delta% ρ.2)))) => Oracle.World) Oracle.Worlds (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Lyric (g := (Production.frame (delta% ρ.2)).g) (Scenery.Stereo (Production.toProgram
    (delta% ρ.2)).toScenery (Production.shard (delta% ρ.2)))) (Tune z) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) l) w) e) x) y) a) b) c) d)

abbrev tune (L : Chime (z.hall m)) : z.Tune := z.input.tune L

abbrev choir := z.input.choir z.padWire

abbrev chord (l : z.Tune) := z.input.chord l

theorem tune_chord (L : Chime (z.hall m)) :
    L.matrix = z.chord (z.tune m L) := z.input.tune_chord L

end OAI.NumberTheory.EllipticRank.Casting.Performance
