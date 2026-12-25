-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Cable
public import OAI.NumberTheory.EllipticRank.Flux.OrePi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape
  FQ.Input.reg FQ.Input.many Performance.padWire Performance.rawWire
open scoped OAI.NumberTheory.EllipticRank.FQ

namespace Run
variable (z : Run) {R S T : z.Reg}

def Cue (x : z.Pool R) : Prop := Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Production.Cue
  (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z R)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
  (delta% z.toPlayhouse.1)) (delta% R.1)) x)

/-- Bundle of plain primitives obeying the size guard. -/
structure Feed (x : z.Pool R) : Prop where
  fine : z.feed.Fine x
  cue : z.Cue x

/-- Ingot of a bundle. -/
abbrev rc (x : z.Pool R) : z.C.Zone R := z.press.ingot x

abbrev combine (x : z.Pool R) (y : z.Pool S) : z.Pool (Knobs.prod (K := z.feed.knobs) R S) :=
  z.feed.prodOre x y

theorem legal_combine : Legal (@combine z) := by unfold combine; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Transfer.Prog.plot_read
                                                   ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) × Bundle ρ.1.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.1.2.C
                                                   (Shape.prod ρ.1.1.1.2 ρ.1.1.2)) (fun ρ => Bundle.prod ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2)
  (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Transfer.Prog.plot_push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g)
  (fun ρ => Shape ρ.1.2.g) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).2) J_3) (plot_val (Plot.app
  (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))) (plot_val (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›)

set_option maxHeartbeats 4000000 in
lemma feed_lot (k) : z.Feed (z.lot k) :=
  ⟨z.lot_fine k, by (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (k : P.U), Production.Cue P (Production.Panel.lot F k) from (by
                        set_option backward.isDefEq.respectTransparency false in
                        let q4 := z.toPlayhouse
                        let q13 := Input.shapes (Playhouse.input q4 z.v)
                        have q22 := thePanel._proof_3 q4 z.v
                        have q23 := piPresent q4 z.v
                        have q24 := thePanel._proof_6 q4 z.v
                        have q35 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
                        have q36 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
                        have q37 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
                        have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4.p q2) => have q57 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2
                          (q5.run i)) => have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q4 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage)
                          (@Rep.reidx q1 _ _ _ q2 q3 q5)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q4 z.v).f) _ (fun i => Production.frame (q2 (q5.run i)))
                          (@Transfer.Prog.models_empty q5.stage) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q56 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → Shape
                          (Production.frame (q2 (q5.run (q10.run i)))).g) (q12 : Rep q10.stage (String z).val q11) => have q54 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) =>
                          have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q5.run (q10.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx
                          (Rep.reidx q3 q5) q10) q14) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ ((Playhouse.wire q4 z.v z.r).val) _ (fun i => q11 (q14.run i)) q16
                          (@Rep.reidx _ q13 _ _ q11 q12 q14) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q17 :); have q53 := (fun (q19 : Reidx q14.stage)
                          (q20 : (i : ShelfModel.Sample) → Production.Panel (q2 (q5.run (q10.run (q14.run (q19.run i))))) (q11 (q14.run (q19.run i)))) (q21 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q14) q19)
                          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                          Production) (fixed Production) Transfer.Prog.empty q4.p) (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v z.r)))) (fun
                          (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage
                          (@Reidx.stage q1 q5) q10) q14) q19 i))))) (q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q14 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q14) q19 i)))) (thePanel.match_1 (fun
                          (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
                          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                          Production) (fixed Production) Transfer.Prog.empty q4.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
                          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p) (@Subtype.val (NSA.Obj.El q13) (fun
                          (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.solo)))) q22) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
                          Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                          (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                          (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                          (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g)
                          fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                          fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g
                          (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq
                          (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
                          (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma
                          (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                          (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                          (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                          Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
                          (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun
                          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push (@Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN
                          (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q4.p) (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.big))))
                          (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q13 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p) (EjN (@OfNat.ofNat Nat
                          (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.big))) q23) (Transfer.Prog.readType
                          (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p)
                          (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.big)))) q24) q20) => have q51 := (fun (q25 : Reidx q19.stage)
                          (q26 : ∀ (i : ShelfModel.Sample), q20 (q25.run i) = q20 (q25.run i)) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q5.run (q10.run (q14.run (q19.run
                          (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q14) q19) q25) :); have q28 := (Transfer.Prog.rep_readType _
                          (fun ρ => ρ.2.U) _ _ q27 :); have q49 := (fun (q29 : Reidx q25.stage) (q30 : (i : ShelfModel.Sample) → (q2 (q5.run (q10.run (q14.run (q19.run (q25.run (q29.run i))))))).U) (q31 : Rep q29.stage k q30) =>
                          have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q5.run (q10.run (q14.run (q19.run (q25.run (q29.run i))))))) (@Transfer.Prog.models_empty q29.stage)
                          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q14) q19) q25) q29) :); have q33 := (Rep.reidx (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ _
                          (@Rep.reidx _ q13 _ _ q11 q12 q14) q19) q25) q29 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ ((String z).val) _ (fun i => q11 (q14.run (q19.run (q25.run
                          (q29.run i))))) q32 q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
                          Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                          (fixed Production) Transfer.Prog.empty q4.p) (Playhouse.wire q4 z.v z.r).val)) _ (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                          fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun
                          (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p)
                          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                          Production) (fixed Production) Transfer.Prog.empty q4.p) (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.solo)))) q35) fun
                          (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                          (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g)
                          fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                          fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                          (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                          (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                          (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
                          (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)))
                          (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x)
                          (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                          (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2
                          (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                          Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape
                          (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma
                          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                          (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
                          (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q4.p) (@Subtype.val (NSA.Obj.El q13)
                          (fun (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                          (Production.frame ρ.1.2).g) q13 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat)
                          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q13) (fun
                          (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.big))) q36) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                          Production) => Shape (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty q4.p) (@Subtype.val (NSA.Obj.El q13) (fun
                          (a : NSA.Obj.El q13) => Input.Active (Playhouse.input q4 z.v) a) (Playhouse.wire q4 z.v Rack.big)))) q37) _ (fun i => q20 (q25.run (q29.run i))) q34 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q25) q29) :);
                          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) _ ((Sock z).val) _ (fun i =>
                          Production.Panel.Sock (q20 (q25.run (q29.run i)))) q32 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.U) (Playhouse.Tickets q4) _ k _ q30 q38 q31 :);
                          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z k) _ q41 :); have q43 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle
                          (Production.frame ρ.1.2).C ρ.2) (Pool z (Sock z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                          Production) (fixed Production) Transfer.Prog.empty q4.p) (Sock z).val) (lot z k) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q10.run (q14.run (q19.run (q25.run (q29.run i))))))⟩, Production.Panel.Sock (q20 (q25.run
                          (q29.run i)))⟩) (fun i => Production.Panel.lot (q20 (q25.run (q29.run i))) (q30 i)) q40 q42 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ q43 :); have q47 := (fun
                          (q45 : ShelfModel.Sample) => q0 (q2 (q5.run (q10.run (q14.run (q19.run (q25.run (q29.run q45))))))) (q11 (q14.run (q19.run (q25.run (q29.run q45))))) (q20 (q25.run (q29.run q45))) (q30 q45) :);
                          (Transfer.doneBase q29.stage _ (Transfer.finish (Cue z (lot z k)) _ q44 q47) :) :); (Transfer.discharge _ _ (Playhouse.Tickets q4) _ _ q28 q49 :) :); (Transfer.dischargeProof _ _ _ rfl _
                          (@Transfer.tr_eq _ _ _ _ _ q20 q20 q21 q21) q51 :) :); (Transfer.discharge _ _ _ _ _ q18 q53 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q13 _ _ _ q11 q11 q12 q12) q54 :) :);
                          (Transfer.discharge _ _ q13 _ _ q9 q56 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q59 :)
                        exact Transfer.doneClose _ _ q61); clear k; intro P S F k); exact P.cue_lot F k⟩

def Projects (x : z.Pool R) (y : z.Pool S) (f : z.Via R S) : Prop :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame
    (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Bundle (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => FQ.Projects (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Bundle (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C
    (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (Input.Map (feed z) R S) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
    (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (fun ρ => Bundle (Production.frame
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)).C (delta% (delta% ρ.1).2)) (Pool z S) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame
    (delta% (delta% ρ.1).2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (Pool z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g)
    (fun ρ => Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (feed z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% R.1)) (delta% S.1)) x) y) f)

lemma projects_id (x : z.Pool R) : z.Projects x x (Knobs.id (K := z.feed.knobs) R) := by
  (suffices q0 : ∀ (capture : Production) (capture_1 : Shape (Production.frame capture).g) (x : Bundle (Production.frame capture).C capture_1), FQ.Projects x x LinearMap.id from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q11 := Input.shapes (feed z)
      have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q33 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage R.val q9) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ q9 q12 q10 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q13 :); have q32 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q8.run (q15.run i)))).C (q9 (q15.run i)))
        (q17 : Rep q15.stage x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
        (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ R.val _ (fun i => q9 (q15.run i)) q18 (@Rep.reidx _ q11 _ R.val q9 q10 q15) :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q11 _ R.val _ (fun i => q9 (q15.run i)) q19 (@Rep.reidx _ q11 _ R.val q9 q10 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ q16 q20 q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z R) _ x _ q16 q21 q17 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9
        (q15.run i)) q23 (Rep.reidx q10 q15) :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 (feed z) R) _ q24 :); have q26 := (@Transfer.Prog.models_push q15.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) × Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R R) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle
        (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g)
        (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q11 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) R.val) R.val) x) x) (@Knobs.id (Input.knobs (feed z)) R)
        (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, q9 (q15.run i)⟩, q9 (q15.run i)⟩, q16 i⟩, q16 i⟩) (fun i => LinearMap.id) q22 q25 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q26 :);
        have q30 := (fun (q28 : ShelfModel.Sample) => q0 (q2 (q8.run (q15.run q28))) (q9 (q15.run q28)) (q16 q28) :); have q31 := (Transfer.finish (@Projects z R R x x (@Knobs.id (Input.knobs (feed z)) R)) _ q27 q30 :);
        (Transfer.doneBase q15.stage _ q31 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q14 q32 :) :); (Transfer.discharge _ _ q11 _ _ q7 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q34 :)
      exact Transfer.doneClose _ _ q36); clear x; intro capture capture x); exact FQ.Projects.refl x

lemma projects_fst (x : z.Pool R) (y : z.Pool S) :
    z.Projects (z.combine x y) x (Knobs.fst (K := z.feed.knobs) ..) := by
  (suffices q0 : ∀ (capture : Production) (capture_1 capture_2 : Shape (Production.frame capture).g) (x : Bundle (Production.frame capture).C capture_1) (y : Bundle (Production.frame capture).C capture_2), FQ.Projects (Bundle.prod x y) x
     (LinearMap.fst (Grid.𝕜 (Production.frame capture).g) capture_1.Sig capture_2.Sig) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q11 := Input.shapes (feed z)
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q56 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage R.val q9) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q12 :); have q55 := (fun
        (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run (q14.run i)))).g) (q16 : Rep q14.stage S.val q15) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q8) q14)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q14.run i)) q18
        (@Rep.reidx _ q11 _ R.val q9 q10 q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q19 :); have q54 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2
        (q8.run (q14.run (q21.run i))))).C (q9 (q14.run (q21.run i)))) (q23 : Rep q21.stage x q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i =>
        q2 (q8.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q8.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ S.val _ (fun i =>
        q15 (q21.run i)) q25 (@Rep.reidx _ q11 _ S.val q15 q16 q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q26 :); have q53 := (fun (q28 : Reidx q21.stage) (q29 : (i : ShelfModel.Sample) → Bundle
        (Production.frame (q2 (q8.run (q14.run (q21.run (q28.run i)))))).C (q15 (q21.run (q28.run i)))) (q30 : Rep q28.stage y q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q8.run (q14.run (q21.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q21) q28))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q14.run (q21.run
        (q28.run i)))) q31 (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q14) q21) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ S.val _ (fun i => q15 (q21.run
        (q28.run i))) q32 (@Rep.reidx _ q11 _ S.val _ (@Rep.reidx _ q11 _ S.val q15 q16 q21) q28) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) R.val S.val) _ q33 :); have q35 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q8) q14) q21) q28 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q14.run (q21.run (q28.run i)))))
        (@Transfer.Prog.models_empty q28.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a)
        (@Knobs.prod (Input.knobs (feed z)) R S)) _ (fun i => Shape.prod (q9 (q14.run (q21.run (q28.run i)))) (q15 (q21.run (q28.run i)))) q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.2).g) q11 _ R.val _ (fun i => q9 (q14.run (q21.run (q28.run i)))) q37 (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q14) q21) q28) :);
        have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q14.run (q21.run (q28.run i)))) q31 (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val _
        (@Rep.reidx _ q11 _ R.val q9 q10 q14) q21) q28) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ S.val _ (fun i => q15 (q21.run (q28.run i))) q39 (@Rep.reidx _ q11 _ S.val _
        (@Rep.reidx _ q11 _ S.val q15 q16 q21) q28) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) R) _ x _ (fun i => q22 (q28.run i)) q40 (@Rep.reidx _ _ _ x q22 q23 q28) :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) S) _ y _ q29 q41 q30 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 (feed z) R S x y) _ q42 :);
        have q44 := (@Transfer.Prog.models_push q28.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z
        (@Knobs.prod (Input.knobs (feed z)) R S)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) q11 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q11 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a) (@Knobs.prod (Input.knobs (feed z)) R S))) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) =>
        Input.Active (feed z) a) R)) (combine z x y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run (q28.run i))))⟩, Shape.prod (q9 (q14.run (q21.run (q28.run i)))) (q15 (q21.run (q28.run i)))⟩, q9 (q14.run (q21.run (q28.run i)))⟩)
        (fun i => Bundle.prod (q22 (q28.run i)) (q29 i)) q38 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q22 (q28.run i)) q44
        (@Rep.reidx _ _ _ x q22 q23 q28) :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 (feed z) R S) _ q40 :); have q47 := (@Transfer.Prog.models_push q28.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) × Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (@Knobs.prod (Input.knobs (feed z)) R S) R) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) =>
        @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) => @Bundle
        (Production.frame ρ.1.1.1.2).g (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z R) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g
        (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (@Knobs.prod (Input.knobs (feed z)) R S)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape
        (Production.frame ρ.1.2).g) q11 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q11
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a) (@Knobs.prod (Input.knobs
        (feed z)) R S))) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a) R)) (@combine z R S x y)) x) (@Knobs.fst (Input.knobs (feed z)) R S) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run
        (q28.run i))))⟩, Shape.prod (q9 (q14.run (q21.run (q28.run i)))) (q15 (q21.run (q28.run i)))⟩, q9 (q14.run (q21.run (q28.run i)))⟩, Bundle.prod (q22 (q28.run i)) (q29 i)⟩, q22 (q28.run i)⟩) (fun i => LinearMap.fst (Grid.𝕜
        (Production.frame (q2 (q8.run (q14.run (q21.run (q28.run i)))))).g) (q9 (q14.run (q21.run (q28.run i)))).Sig (q15 (q21.run (q28.run i))).Sig) q45 q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q47 :); have q51 := (fun (q49 : ShelfModel.Sample) => q0 (q2 (q8.run (q14.run (q21.run (q28.run q49))))) (q9 (q14.run (q21.run (q28.run q49)))) (q15 (q21.run (q28.run q49))) (q22 (q28.run q49))
        (q29 q49) :); have q52 := (Transfer.finish (@Projects z (@Knobs.prod (Input.knobs (feed z)) R S) R (@combine z R S x y) x (@Knobs.fst (Input.knobs (feed z)) R S)) _ q48 q51 :); (Transfer.doneBase q28.stage _ q52 :) :);
        (Transfer.discharge _ _ (Pool z S) _ _ q27 q53 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q20 q54 :) :); (Transfer.discharge _ _ q11 _ _ q13 q55 :) :); (Transfer.discharge _ _ q11 _ _ q7 q56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q57 :)
      exact Transfer.doneClose _ _ q59); clear x y; intro capture capture capture x y); exact FQ.Projects.fst x y

lemma projects_snd (x : z.Pool R) (y : z.Pool S) :
    z.Projects (z.combine x y) y (Knobs.snd (K := z.feed.knobs) ..) := by
  (suffices q0 : ∀ (capture : Production) (capture_1 capture_2 : Shape (Production.frame capture).g) (x : Bundle (Production.frame capture).C capture_1) (y : Bundle (Production.frame capture).C capture_2), FQ.Projects (Bundle.prod x y) y
     (LinearMap.snd (Grid.𝕜 (Production.frame capture).g) capture_1.Sig capture_2.Sig) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q11 := Input.shapes (feed z)
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
        (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
        have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q56 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage R.val q9) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q12 :); have q55 := (fun
        (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run (q14.run i)))).g) (q16 : Rep q14.stage S.val q15) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q8) q14)) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q8.run (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q14.run i)) q18
        (@Rep.reidx _ q11 _ R.val q9 q10 q14) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q19 :); have q54 := (fun (q21 : Reidx q14.stage) (q22 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2
        (q8.run (q14.run (q21.run i))))).C (q9 (q14.run (q21.run i)))) (q23 : Rep q21.stage x q22) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i =>
        q2 (q8.run (q14.run (q21.run i)))) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q21) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q8.run (q14.run (q21.run i))))) (@Transfer.Prog.models_empty q21.stage) (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q24) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ S.val _ (fun i =>
        q15 (q21.run i)) q25 (@Rep.reidx _ q11 _ S.val q15 q16 q21) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q26 :); have q53 := (fun (q28 : Reidx q21.stage) (q29 : (i : ShelfModel.Sample) → Bundle
        (Production.frame (q2 (q8.run (q14.run (q21.run (q28.run i)))))).C (q15 (q21.run (q28.run i)))) (q30 : Rep q28.stage y q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q8.run (q14.run (q21.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q14) q21) q28))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q14.run (q21.run
        (q28.run i)))) q31 (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q14) q21) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q11 _ S.val _ (fun i => q15 (q21.run
        (q28.run i))) q32 (@Rep.reidx _ q11 _ S.val _ (@Rep.reidx _ q11 _ S.val q15 q16 q21) q28) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) R.val S.val) _ q33 :); have q35 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q8) q14) q21) q28 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q14.run (q21.run (q28.run i)))))
        (@Transfer.Prog.models_empty q28.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a)
        (@Knobs.prod (Input.knobs (feed z)) R S)) _ (fun i => Shape.prod (q9 (q14.run (q21.run (q28.run i)))) (q15 (q21.run (q28.run i)))) q36 q34 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.2).g) q11 _ S.val _ (fun i => q15 (q21.run (q28.run i))) q37 (@Rep.reidx _ q11 _ S.val _ (@Rep.reidx _ q11 _ S.val q15 q16 q21) q28) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q11 _ R.val _ (fun i => q9 (q14.run (q21.run (q28.run i)))) q31 (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val _ (@Rep.reidx _ q11 _ R.val q9 q10 q14) q21) q28) :); have q40 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q11 _ S.val _ (fun i => q15 (q21.run (q28.run i))) q39 (@Rep.reidx _ q11 _ S.val _ (@Rep.reidx _ q11 _ S.val q15 q16 q21) q28) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2)
        (Input.Ore (feed z) R) _ x _ (fun i => q22 (q28.run i)) q40 (@Rep.reidx _ _ _ x q22 q23 q28) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) S) _ y _ q29 q41 q30 :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 (feed z) R S x y) _ q42 :); have q44 := (@Transfer.Prog.models_push q28.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (@Knobs.prod (Input.knobs (feed z)) R S)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) q11 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q11 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a)
        (@Knobs.prod (Input.knobs (feed z)) R S))) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a) S)) (combine z x y) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run (q28.run i))))⟩, Shape.prod
        (q9 (q14.run (q21.run (q28.run i)))) (q15 (q21.run (q28.run i)))⟩, q15 (q21.run (q28.run i))⟩) (fun i => Bundle.prod (q22 (q28.run i)) (q29 i)) q38 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z S) _ y _ q29 q44 q30 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 (feed z) R S) _ q40 :); have q47 := (@Transfer.Prog.models_push q28.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) × Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (@Knobs.prod (Input.knobs (feed z)) R S) S) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) =>
        @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) => @Bundle
        (Production.frame ρ.1.1.1.2).g (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z S) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g
        (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (@Knobs.prod (Input.knobs (feed z)) R S)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape
        (Production.frame ρ.1.2).g) q11 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q11
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a) (@Knobs.prod (Input.knobs
        (feed z)) R S))) (@Subtype.val (NSA.Obj.El q11) (fun (a : NSA.Obj.El q11) => Input.Active (feed z) a) S)) (@combine z R S x y)) y) (@Knobs.snd (Input.knobs (feed z)) R S) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q8.run (q14.run (q21.run
        (q28.run i))))⟩, Shape.prod (q9 (q14.run (q21.run (q28.run i)))) (q15 (q21.run (q28.run i)))⟩, q15 (q21.run (q28.run i))⟩, Bundle.prod (q22 (q28.run i)) (q29 i)⟩, q29 i⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q8.run
        (q14.run (q21.run (q28.run i)))))).g) (q9 (q14.run (q21.run (q28.run i)))).Sig (q15 (q21.run (q28.run i))).Sig) q45 q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q47 :);
        have q51 := (fun (q49 : ShelfModel.Sample) => q0 (q2 (q8.run (q14.run (q21.run (q28.run q49))))) (q9 (q14.run (q21.run (q28.run q49)))) (q15 (q21.run (q28.run q49))) (q22 (q28.run q49)) (q29 q49) :); have q52 := (Transfer.finish
        (@Projects z (@Knobs.prod (Input.knobs (feed z)) R S) S (@combine z R S x y) y (@Knobs.snd (Input.knobs (feed z)) R S)) _ q48 q51 :); (Transfer.doneBase q28.stage _ q52 :) :); (Transfer.discharge _ _ (Pool z S) _ _ q27 q53 :) :);
        (Transfer.discharge _ _ (Pool z R) _ _ q20 q54 :) :); (Transfer.discharge _ _ q11 _ _ q13 q55 :) :); (Transfer.discharge _ _ q11 _ _ q7 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q57 :)
      exact Transfer.doneClose _ _ q59); clear x y; intro capture capture capture x y); exact FQ.Projects.snd x y

section
variable {z} {x : z.Pool R} {y : z.Pool S}

lemma Feed.combine (h : z.Feed x) (g : z.Feed y) : z.Feed (z.combine x y) := by
  refine ⟨z.feed.fine_prodOre h.fine g.fine, ?_⟩
  have H := h.cue; have G := g.cue
  (suffices q0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) {x : Bundle (Production.frame P).C capture}, Production.Cue P x → ∀ (capture_1 : Shape
     (Production.frame P).g) {y : Bundle (Production.frame P).C capture_1}, Production.Cue P y → Production.Cue P (Bundle.prod x y) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q6 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q13 := Input.shapes (feed z)
      have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q72 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q71 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q10.run i)))).g) (q12 : Rep q10.stage R.val q11) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q4) q10)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q16 :); have q70 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q10.run (q18.run i))))).C (q11 (q18.run i))) (q20 : Rep q18.stage x q19) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ R.val _ (fun i => q11 (q18.run i)) q21 (@Rep.reidx _ q13 _ R.val q11 q12 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.2).C ρ.2) (Pool z R) _ x _ q19 q22 q20 :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ q23 :); have q69 := (fun (q25 : Reidx q18.stage)
        (q26 : ∀ (i : ShelfModel.Sample), Production.Cue (q2 (q4.run (q10.run (q18.run (q25.run i))))) (q19 (q25.run i))) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame
        (q2 (q4.run (q10.run (q18.run (q25.run i)))))) (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q25))) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q27 :); have q68 := (fun (q29 : Reidx q25.stage)
        (q30 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q10.run (q18.run (q25.run (q29.run i))))))).g) (q31 : Rep q29.stage S.val q30) => have q32 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q29.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q25) q29)) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Frame)
        (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q18.run (q25.run (q29.run i))))))) (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q13 _ S.val _ q30 q33 q31 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q34 :); have q67 := (fun (q36 : Reidx q29.stage) (q37 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2
        (q4.run (q10.run (q18.run (q25.run (q29.run (q36.run i)))))))).C (q30 (q36.run i))) (q38 : Rep q36.stage y q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run
        (q10.run (q18.run (q25.run (q29.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q25) q29) q36) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ S.val _ (fun i => q30 (q36.run i)) q39 (@Rep.reidx _ q13 _ S.val q30 q31 q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.2).C ρ.2) (Pool z S) _ y _ q37 q40 q38 :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ q41 :); have q47 := (Rep.reidx (@Rep.reidx _ q13 _ R.val _
        (@Rep.reidx _ q13 _ R.val _ (@Rep.reidx _ q13 _ R.val q11 q12 q18) q25) q29) q36 :); have q66 := (fun (q43 : Reidx q36.stage) (q44 : ∀ (i : ShelfModel.Sample), Production.Cue (q2 (q4.run (q10.run (q18.run (q25.run (q29.run (q36.run
        (q43.run i)))))))) (q37 (q43.run i))) => have q45 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q25) q29) q36) q43 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q18.run (q25.run (q29.run (q36.run (q43.run i)))))))) (@Transfer.Prog.models_empty q43.stage) q45 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q18.run (q25.run (q29.run (q36.run (q43.run i))))))))) (@Transfer.Prog.models_empty q43.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q43.stage) q45)) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _
        (fun i => q11 (q18.run (q25.run (q29.run (q36.run (q43.run i)))))) q48 (Rep.reidx q47 q43) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ S.val _ (fun i => q30 (q36.run (q43.run i))) q49
        (@Rep.reidx _ q13 _ S.val _ (@Rep.reidx _ q13 _ S.val q30 q31 q36) q43) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) R.val S.val) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape (Production.frame ρ.2).g) q13 _ (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (feed z) a) (@Knobs.prod (Input.knobs (feed z)) R S)) _ (fun i => Shape.prod (q11 (q18.run (q25.run (q29.run (q36.run
        (q43.run i)))))) (q30 (q36.run (q43.run i)))) q46 q51 :); have q53 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q19 q20 q25) q29) q36) q43 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q13 _ R.val _ (fun i => q11 (q18.run (q25.run (q29.run (q36.run (q43.run i)))))) q48 (Rep.reidx q47 q43) :); have q55 := (Rep.reidx (@Rep.reidx _ q13 _ S.val q30 q31 q36) q43 :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q13 _ S.val _ (fun i => q30 (q36.run (q43.run i))) q54 q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) R) _ x _ (fun i => q19 (q25.run (q29.run (q36.run
        (q43.run i))))) q56 q53 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) S) _ y _ (fun i => q37 (q43.run i)) q57 (@Rep.reidx _ _ _ y q37 q38 q43) :);
        have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 (feed z) R S x y) _ q58 :); have q60 := (@Transfer.Prog.models_push q43.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z (@Knobs.prod (Input.knobs (feed z)) R S)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q13) (fun (a : NSA.Obj.El q13) => Input.Active (feed z) a)
        (@Knobs.prod (Input.knobs (feed z)) R S))) (Run.combine z x y) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q18.run (q25.run (q29.run (q36.run (q43.run i)))))))⟩, Shape.prod (q11 (q18.run (q25.run (q29.run (q36.run (q43.run i))))))
        (q30 (q36.run (q43.run i)))⟩) (fun i => Bundle.prod (q19 (q25.run (q29.run (q36.run (q43.run i))))) (q37 (q43.run i))) q52 q59 :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ q60 :);
        have q64 := (fun (q62 : ShelfModel.Sample) => q0 _ _ (q26 (q29.run (q36.run (q43.run q62)))) _ (q44 q62) :); have q65 := (Transfer.finish (Cue z (Run.combine z x y)) _ q61 q64 :); (Transfer.doneBase q43.stage _ q65 :) :);
        (Transfer.dischargeProof _ _ _ G _ q42 q66 :) :); (Transfer.discharge _ _ (Pool z S) _ _ q35 q67 :) :); (Transfer.discharge _ _ q13 _ _ q28 q68 :) :); (Transfer.dischargeProof _ _ _ H _ q24 q69 :) :); (Transfer.discharge _ _
        (Pool z R) _ _ q17 q70 :) :); (Transfer.discharge _ _ q13 _ _ q9 q71 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q72 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q74 :)
      exact Transfer.doneClose _ _ q76); clear x y combine h g H G; intro P capture x H capture y G); exact P.cue_prod H G

set_option maxHeartbeats 4000000 in
lemma Projects.trans {w : z.Pool T} {f g}
    (a : z.Projects x y f) (b : z.Projects y w g) :
    z.Projects x w (g.comp f) := by
  (suffices q0 : ∀ (capture : Production), ∀ (x13 : Shape (Production.frame capture).g), ∀ (x14 : Shape
     (Production.frame capture).g), ∀ {x15 : Bundle (Production.frame capture).C x13}, ∀ {x16 : Bundle (Production.frame capture).C x14}, ∀ {x17 : Shape.Hom x13 x14}, (FQ.Projects x15 x16 x17) → ∀ (x19 : Shape
     (Production.frame capture).g), ∀ {x20 : Bundle (Production.frame capture).C x19}, ∀ {x21 : Shape.Hom x14 x19}, (FQ.Projects x16 x20 x21) → @FQ.Projects ((Production.frame capture).g) ((Production.frame capture).C) x13 x19 x15 x20
     (@LinearMap.comp (Grid.𝕜 (Production.frame capture).g) (Grid.𝕜 (Production.frame capture).g) (Grid.𝕜 (Production.frame capture).g) x13.Sig x14.Sig x19.Sig _ _ _ _ _ _ x13.mod x14.mod x19.mod (RingHom.id (Grid.𝕜
     (Production.frame capture).g)) (RingHom.id (Grid.𝕜 (Production.frame capture).g)) (RingHom.id (Grid.𝕜 (Production.frame capture).g)) (Input.knobs._proof_2
     ⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame capture⟩, x13⟩, x14⟩, x19⟩, x21⟩, x17⟩) x21 x17) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := (Playhouse.showing z.toPlayhouse z.v).p
      let q8 := fixed Frame
      let q14 := Input.shapes (feed z)
      have q122 := fun (q1 : ShelfModel.Stage) => have q120 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q119 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q11.run i))).g)
        (q13 : Rep q11.stage R.val q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q11))) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :); have q118 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q11.run (q17.run i)))).g)
        (q19 : Rep q17.stage S.val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
        have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ R.val _ (fun i => q12 (q17.run i)) q22 (@Rep.reidx _ q14 _ R.val q12 q13 q17) :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q23 :); have q117 := (fun (q25 : Reidx q17.stage) (q26 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q11.run (q17.run (q25.run i))))).C (q12
        (q17.run (q25.run i)))) (q27 : Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q25.run i)))))
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx q3 q11) q17) q25))) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ S.val _ (fun i => q18 (q25.run i)) q28 (@Rep.reidx _ q14 _ S.val q18 q19 q25) :); have q30 := (Transfer.Prog.rep_readType _
        (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q29 :); have q116 := (fun (q31 : Reidx q25.stage) (q32 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q11.run (q17.run (q25.run (q31.run i)))))).C (q18 (q25.run (q31.run i))))
        (q33 : Rep q31.stage y q32) => have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q25) q31)) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q25.run (q31.run i))))))
        (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ R.val _ (fun i => q12 (q17.run (q25.run (q31.run i)))) q35 (@Rep.reidx _ q14 _ R.val _ (@Rep.reidx _ q14 _ R.val _
        (@Rep.reidx _ q14 _ R.val q12 q13 q17) q25) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ S.val _ (fun i => q18 (q25.run (q31.run i))) q36 (@Rep.reidx _ q14 _ S.val _
        (@Rep.reidx _ q14 _ S.val q18 q19 q25) q31) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q37 :); have q114 := (fun (q39 : Reidx q31.stage) (q40 : (i : ShelfModel.Sample) → Shape.Hom (q12 (q17.run
        (q25.run (q31.run (q39.run i))))) (q18 (q25.run (q31.run (q39.run i))))) (q41 : Rep q39.stage f q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q11.run (q17.run (q25.run (q31.run
        (q39.run i)))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q25) q31) q39) :); have q43 := (Rep.reidx (@Rep.reidx _ q14 _ R.val _
        (@Rep.reidx _ q14 _ R.val _ (@Rep.reidx _ q14 _ R.val q12 q13 q17) q25) q31) q39 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ R.val _ (fun i => q12 (q17.run (q25.run (q31.run
        (q39.run i))))) q42 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q14 _ S.val _ (fun i => q18 (q25.run (q31.run (q39.run i)))) q44 (@Rep.reidx _ q14 _ S.val _
        (@Rep.reidx _ q14 _ S.val _ (@Rep.reidx _ q14 _ S.val q18 q19 q25) q31) q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q26 (q31.run (q39.run i))) q45
        (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q26 q27 q31) q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z S) _ y _ (fun i => q32 (q39.run i)) q46
        (@Rep.reidx _ _ _ y q32 q33 q39) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R S) _ f _ q40 q47 q41 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q48 :); have q113 := (fun (q50 : Reidx q39.stage) (q51 : ∀ (i : ShelfModel.Sample), FQ.Projects (q26 (q31.run (q39.run (q50.run i)))) (q32 (q39.run (q50.run i))) (q40 (q50.run i))) =>
        have q52 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q25) q31) q39) q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i =>
        q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run i))))))) (@Transfer.Prog.models_empty q50.stage) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q53 :); have q55 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run i)))))))) (@Transfer.Prog.models_empty q50.stage) q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q55 :); have q68 := (Rep.reidx (@Rep.reidx _ q14 _ S.val _ (@Rep.reidx _ q14 _ S.val _ (@Rep.reidx _ q14 _ S.val q18 q19 q25) q31) q39) q50 :); have q112 := (fun (q57 : Reidx q50.stage)
        (q58 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run i))))))))).g) (q59 : Rep q57.stage T.val q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run i))))))))) (@Transfer.Prog.models_empty q57.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8
        (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q57.stage) (@Rep.reidx _ q4 _ _ _ q52 q57))) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q14 _ T.val _ q58 q60 q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q61 :); have q90 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q26 q27 q31) q39) q50) q57 :); have q111 := (fun (q63 : Reidx q57.stage) (q64 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run
        (q63.run i)))))))))).C (q58 (q63.run i))) (q65 : Rep q63.stage w q64) => have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _
        (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q52 q57) q63)) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run
        (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run i)))))))))) (@Transfer.Prog.models_empty q63.stage) q66 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ S.val _ (fun i => q18 (q25.run (q31.run (q39.run
        (q50.run (q57.run (q63.run i))))))) q67 (Rep.reidx (Rep.reidx q68 q57) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ T.val _ (fun i => q58 (q63.run i)) q69
        (@Rep.reidx _ q14 _ T.val q58 q59 q63) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q70 :); have q78 := (Rep.reidx (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y _
        (@Rep.reidx _ _ _ y q32 q33 q39) q50) q57) q63 :); have q109 := (fun (q72 : Reidx q63.stage) (q73 : (i : ShelfModel.Sample) → Shape.Hom (q18 (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run i)))))))) (q58 (q63.run
        (q72.run i)))) (q74 : Rep q72.stage g q73) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run i))))))))))
        (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q52 q57) q63) q72) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ S.val _
        (fun i => q18 (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run i)))))))) q75 (@Rep.reidx _ q14 _ S.val _ (Rep.reidx (Rep.reidx q68 q57) q63) q72) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.1.2).g) q14 _ T.val _ (fun i => q58 (q63.run (q72.run i))) q76 (@Rep.reidx _ q14 _ T.val _ (@Rep.reidx _ q14 _ T.val q58 q59 q63) q72) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z S) _ y _ (fun i => q32 (q39.run (q50.run (q57.run (q63.run (q72.run i)))))) q77 (Rep.reidx q78 q72) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z T) _ w _ (fun i => q64 (q72.run i)) q79 (@Rep.reidx _ _ _ w q64 q65 q72) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map
        (feed z) S T) _ g _ q73 q80 q74 :); have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q81 :); have q87 := (Rep.reidx (@Rep.reidx _ q14 _ R.val _ (@Rep.reidx _ q14 _ R.val _
        (@Rep.reidx _ q14 _ R.val _ q43 q50) q57) q63) q72 :); have q99 := (Rep.reidx (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q40 q41 q50) q57) q63) q72 :); have q108 := (fun (q83 : Reidx q72.stage)
        (q84 : ∀ (i : ShelfModel.Sample), FQ.Projects (q32 (q39.run (q50.run (q57.run (q63.run (q72.run (q83.run i))))))) (q64 (q72.run (q83.run i))) (q73 (q83.run i))) => have q85 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q52 q57) q63) q72) q83 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run
        (q83.run i))))))))))) (@Transfer.Prog.models_empty q83.stage) q85 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ R.val _ (fun i => q12 (q17.run (q25.run (q31.run (q39.run (q50.run
        (q57.run (q63.run (q72.run (q83.run i)))))))))) q86 (Rep.reidx q87 q83) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q14 _ T.val _ (fun i => q58 (q63.run (q72.run (q83.run i)))) q88
        (@Rep.reidx _ q14 _ T.val _ (@Rep.reidx _ q14 _ T.val _ (@Rep.reidx _ q14 _ T.val q58 q59 q63) q72) q83) :); have q91 := (Rep.reidx (Rep.reidx (Rep.reidx q90 q63) q72) q83 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q26 (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run (q83.run i)))))))) q89 q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z T) _ w _ (fun i => q64 (q72.run (q83.run i))) q92 (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q64 q65 q72) q83) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _
        ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run (q83.run i)))))))))))) (@Transfer.Prog.models_empty q83.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8
        (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q83.stage) q85)) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ R.val _ (fun i => q12 (q17.run
        (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run (q83.run i)))))))))) q94 (Rep.reidx q87 q83) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ S.val _ (fun i => q18 (q25.run (q31.run (q39.run
        (q50.run (q57.run (q63.run (q72.run (q83.run i))))))))) q95 (@Rep.reidx _ q14 _ S.val _ (@Rep.reidx _ q14 _ S.val _ (Rep.reidx (Rep.reidx q68 q57) q63) q72) q83) :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q14 _ T.val _ (fun i => q58 (q63.run (q72.run (q83.run i)))) q96 (@Rep.reidx _ q14 _ T.val _ (@Rep.reidx _ q14 _ T.val _ (@Rep.reidx _ q14 _ T.val q58 q59 q63) q72) q83) :); have q98 := (Transfer.Prog.models_push _
        (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) S T) _ g _ (fun i => q73 (q83.run i)) q97 (@Rep.reidx _ _ _ g q73 q74 q83) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map
        (feed z) R S) _ f _ (fun i => q40 (q50.run (q57.run (q63.run (q72.run (q83.run i)))))) q98 (Rep.reidx q99 q83) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 (feed z) R S T g f) _ q100 :);
        have q102 := (@Transfer.Prog.models_push q83.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) × Bundle
        (Production.frame ρ.1.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R T) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
        (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z T) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape
        (Production.frame ρ.1.2).g) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) R.val) T.val) x) w)
        (Knobs.Arr.comp g f) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run (q83.run i))))))))))⟩, q12 (q17.run (q25.run (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run
        (q83.run i)))))))))⟩, q58 (q63.run (q72.run (q83.run i)))⟩, q26 (q31.run (q39.run (q50.run (q57.run (q63.run (q72.run (q83.run i)))))))⟩, q64 (q72.run (q83.run i))⟩) (fun i => q73 (q83.run i) ∘ₗ q40 (q50.run (q57.run (q63.run
        (q72.run (q83.run i)))))) q93 q101 :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q102 :); have q106 := (fun (q104 : ShelfModel.Sample) => q0 _ _ _ (q51 (q57.run (q63.run (q72.run
        (q83.run q104))))) _ (q84 q104) :); have q107 := (Transfer.finish (Projects z x w (Knobs.Arr.comp g f)) _ q103 q106 :); (Transfer.doneBase q83.stage _ q107 :) :); (Transfer.dischargeProof _ _ _ b _ q82 q108 :) :);
        (Transfer.discharge _ _ (Input.Map (feed z) S T) _ _ q71 q109 :) :); (Transfer.discharge _ _ (Pool z T) _ _ q62 q111 :) :); (Transfer.discharge _ _ q14 _ _ q56 q112 :) :); (Transfer.dischargeProof _ _ _ a _ q49 q113 :) :);
        (Transfer.discharge _ _ (Input.Map (feed z) R S) _ _ q38 q114 :) :); (Transfer.discharge _ _ (Pool z S) _ _ q30 q116 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q24 q117 :) :); (Transfer.discharge _ _ q14 _ _ q16 q118 :) :);
        (Transfer.discharge _ _ q14 _ _ q10 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q120 :)
      exact Transfer.doneClose _ _ q122); clear x y trans w f g a b; intro capture capture capture x y f a capture w g b); exact a.trans b

variable (z)

lemma rc_combine (h : z.Feed x) (g : z.Feed y) :
    z.rc (z.combine x y) = (z.rc x).prod (z.rc y) :=
  z.press.prod_ingot h.fine g.fine

lemma project {f} (h : z.Feed x) (a : z.Projects x y f) :
    (z.rc x).image f = z.rc y :=
  z.press.proj_ingot h.fine f (by (suffices q0 : ∀ (capture : Production) (capture_1 capture_2 : Shape
                                     (Production.frame capture).g) {x : Bundle (Production.frame capture).C capture_1} {y : Bundle (Production.frame capture).C capture_2} {f : Shape.Hom capture_1 capture_2}, FQ.Projects x y f → FQ.Projects x y f from
                                     (by
                                      set_option backward.isDefEq.respectTransparency false in
                                      let q4 := (Playhouse.showing z.toPlayhouse z.v).p
                                      let q7 := fixed Frame
                                      let q13 := Input.shapes (feed z)
                                      let q54 := Playhouse.input z.toPlayhouse z.v
                                      have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                        (fixed Production) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q4) _ q5 :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Frame) q7 _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q72 := (fun
                                        (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q10.run i))).g) (q12 : Rep q10.stage R.val q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame) q7 _
                                        ((feed z).f) _ (fun i => Production.frame (q2 (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (frameOf._proof_1 q4) _ (@Transfer.Prog.models_push _
                                        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx q1 _ _ _ q2 q3 q10))) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q14 :); have q71 := (fun
                                        (q16 : Reidx q10.stage) (q17 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q10.run (q16.run i)))).g) (q18 : Rep q16.stage S.val q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Production) (fixed Production) _ q4 _ (fun i => q2 (q10.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q10) q16) :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _
                                        (frameOf._proof_1 q4) _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) q7 _ ((feed z).f) _ (fun i => Production.frame (q2 (q10.run (q16.run i))))
                                        (@Transfer.Prog.models_empty q16.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _ (fun i => q11 (q16.run i)) q21 (@Rep.reidx _ q13 _ R.val q11 q12 q16) :);
                                        have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q22 :); have q70 := (fun (q24 : Reidx q16.stage) (q25 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q10.run
                                        (q16.run (q24.run i))))).C (q11 (q16.run (q24.run i)))) (q26 : Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) q7 _ ((feed z).f) _ (fun i => Production.frame (q2
                                        (q10.run (q16.run (q24.run i))))) (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q7 (frameOf._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _
                                        (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q16) q24))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ S.val _ (fun i => q17
                                        (q24.run i)) q27 (@Rep.reidx _ q13 _ S.val q17 q18 q24) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q28 :); have q69 := (fun (q30 : Reidx q24.stage)
                                        (q31 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q10.run (q16.run (q24.run (q30.run i)))))).C (q17 (q24.run (q30.run i)))) (q32 : Rep q30.stage y q31) =>
                                        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ _ _
                                        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q16) q24) q30)) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) q7 _ ((feed z).f) _ (fun i => Production.frame (q2 (q10.run (q16.run
                                        (q24.run (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ R.val _ (fun i => q11 (q16.run (q24.run
                                        (q30.run i)))) q34 (@Rep.reidx _ q13 _ R.val _ (@Rep.reidx _ q13 _ R.val _ (@Rep.reidx _ q13 _ R.val q11 q12 q16) q24) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Shape ρ.1.2.g) q13 _ S.val _ (fun i => q17 (q24.run (q30.run i))) q35 (@Rep.reidx _ q13 _ S.val _ (@Rep.reidx _ q13 _ S.val q17 q18 q24) q30) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                        Shape.Hom ρ.1.2 ρ.2) _ _ q36 :); have q67 := (fun (q38 : Reidx q30.stage) (q39 : (i : ShelfModel.Sample) → Shape.Hom (q11 (q16.run (q24.run (q30.run (q38.run i))))) (q17 (q24.run (q30.run
                                        (q38.run i))))) (q40 : Rep q38.stage f q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q10.run (q16.run (q24.run (q30.run
                                        (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q10) q16) q24) q30) q38) :); have q42 := (Rep.reidx
                                        (@Rep.reidx _ q13 _ R.val _ (@Rep.reidx _ q13 _ R.val _ (@Rep.reidx _ q13 _ R.val q11 q12 q16) q24) q30) q38 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape
                                        (Production.frame ρ.2).g) q13 _ R.val _ (fun i => q11 (q16.run (q24.run (q30.run (q38.run i))))) q41 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape
                                        (Production.frame ρ.1.2).g) q13 _ S.val _ (fun i => q17 (q24.run (q30.run (q38.run i)))) q43 (@Rep.reidx _ q13 _ S.val _ (@Rep.reidx _ q13 _ S.val _
                                        (@Rep.reidx _ q13 _ S.val q17 q18 q24) q30) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z R) _ x _ (fun i => q25 (q30.run
                                        (q38.run i))) q44 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q25 q26 q30) q38) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z S) _ y _
                                        (fun i => q31 (q38.run i)) q45 (@Rep.reidx _ _ _ y q31 q32 q38) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) R S) _ f _ q39 q46 q40 :);
                                        have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q47 :); have q66 := (fun (q49 : Reidx q38.stage) (q50 : ∀ (i : ShelfModel.Sample), FQ.Projects (q25 (q30.run
                                        (q38.run (q49.run i)))) (q31 (q38.run (q49.run i))) (q39 (q49.run i))) => have q51 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                        (Rep.reidx q3 q10) q16) q24) q30) q38) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ (fun i => q2 (q10.run (q16.run (q24.run (q30.run (q38.run
                                        (q49.run i))))))) (@Transfer.Prog.models_empty q49.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q4) _ q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                        Frame) q7 _ q54.f _ (fun i => Production.frame (q2 (q10.run (q16.run (q24.run (q30.run (q38.run (q49.run i)))))))) (@Transfer.Prog.models_empty q49.stage) q53 :);
                                        have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes q54) _ R.val _ (fun i => q11 (q16.run (q24.run (q30.run (q38.run (q49.run i)))))) q55
                                        (@Rep.reidx _ q13 _ R.val _ q42 q49) :); have q57 := (Rep.reidx (@Rep.reidx _ q13 _ S.val _ (@Rep.reidx _ q13 _ S.val _ (@Rep.reidx _ q13 _ S.val q17 q18 q24) q30) q38) q49 :);
                                        have q58 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes q54) _ S.val _ (fun i => q17 (q24.run (q30.run (q38.run (q49.run i))))) q56 q57 :);
                                        have q59 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore q54 R) _ x _ (fun i => q25 (q30.run (q38.run (q49.run i)))) q58 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
                                        (@Rep.reidx _ _ _ x q25 q26 q30) q38) q49) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore q54 S) _ y _ (fun i => q31 (q38.run (q49.run i))) q59
                                        (@Rep.reidx _ _ _ y _ (@Rep.reidx _ _ _ y q31 q32 q38) q49) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map q54 R S) _ f _ (fun i => q39 (q49.run i)) q60
                                        (@Rep.reidx _ _ _ f q39 q40 q49) :); have q62 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q61 :); have q64 := (fun (q63 : ShelfModel.Sample) => q0 _ _ _ (q50 q63) :);
                                        (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q62 q64) :) :); (Transfer.dischargeProof _ _ _ a _ q48 q66 :) :); (Transfer.discharge _ _ (Input.Map (feed z) R S) _ _ q37 q67 :) :);
                                        (Transfer.discharge _ _ (Pool z S) _ _ q29 q69 :) :); (Transfer.discharge _ _ (Pool z R) _ _ q23 q70 :) :); (Transfer.discharge _ _ q13 _ _ q15 q71 :) :); (Transfer.discharge _ _ q13 _ _ q9 q72 :) :);
                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q73 :)
                                      exact Transfer.doneClose _ _ q75); clear x y project f h a; intro capture capture capture x y f a); exact a)

end

variable {I : NSA.Obj.{0}} [z.G.Small I] {W : I → z.Reg}

open Flux.Blend

abbrev gather (x : ∀ i, z.Pool (W i))
    (hw : Legal W) (hx : Legal x) :
    z.Pool (Knobs.pi (K := z.feed.knobs) W) :=
  orePi x hw hx

theorem legal_gather :
    Legal (fun (W : I → z.Reg) (x : ∀ i, z.Pool (W i)) (hW : Legal W) (hx : Legal x) =>
      z.gather x hW hx) :=
  legal_orePi

lemma projects_eval (x : ∀ i, z.Pool (W i)) (i)
    (hw : Legal W) (hx : Legal x) :
    z.Projects (z.gather x hw hx) (x i) (Knobs.eval (K := z.feed.knobs) W i) := by
  have a := proj x i hw hx
  (suffices q0 : ∀ (capture : Production), ∀ (x11 : Shape (Production.frame capture).g), ∀ (x12 : Shape (Production.frame capture).g), ∀ {x13 : Type}, ∀ (x14 : x13 → Shape
     (Production.frame capture).g), ∀ (x15 : x13 → GermKit.D), ∀ (x16 : ∀ (i : x13), (x15 i).type = Bundle (Production.frame capture).C (x14 i)), ∀ (x17 : ∃ (x : Finite x13), x11 = Shape.pi x14), ∀ (x18 : Bundle
     (Production.frame capture).C x12), ∀ (x19 : x13), (@FQ.Projects ((Production.frame capture).g) ((Production.frame capture).C) x11 x12 (packer (Production.frame capture) x13 x14 x15 x11 (orePi._proof_1
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame capture⟩, x13⟩, x14⟩, x15⟩, x11⟩, x16⟩, x17⟩) (orePi._proof_2 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame capture⟩, x13⟩, x14⟩, x15⟩, x11⟩, x16⟩, x17⟩)) x18 (@Input.want (Shape.Hom x11 x12) _ (@LinearMap
     (Grid.𝕜 (Production.frame capture).g) (Grid.𝕜 (Production.frame capture).g) _ _ (@RingHom.id (Grid.𝕜 (Production.frame capture).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (Production.frame capture).g) _)) ((i : x13) → (x14 i).Sig)
     ((x14 x19).Sig) _ _ _ _) (LinearMap.proj x19))) → ∀ (x21 : ∀ (i : x13), (x15 i).type = Bundle (Production.frame capture).C (x14 i)), ∀ (x22 : ∃ (x : Finite x13), x11 = Shape.pi x14), @FQ.Projects ((Production.frame capture).g)
     ((Production.frame capture).C) x11 x12 (packer (Production.frame capture) x13 x14 x15 x11 (orePi._proof_1 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame capture⟩, x13⟩, x14⟩, x15⟩, x11⟩, x21⟩, x22⟩) (orePi._proof_2
     ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame capture⟩, x13⟩, x14⟩, x15⟩, x11⟩, x21⟩, x22⟩)) x18 (@Input.want (Shape.Hom x11 x12) _ (@LinearMap (Grid.𝕜 (Production.frame capture).g) (Grid.𝕜 (Production.frame capture).g) _ _ (@RingHom.id (Grid.𝕜
     (Production.frame capture).g) (@Semiring.toNonAssocSemiring (Grid.𝕜 (Production.frame capture).g) _)) ((i : x13) → (x14 i).Sig) ((x14 x19).Sig) _ _ _ _) (LinearMap.proj x19)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed Production
      let q5 := (Playhouse.showing z.toPlayhouse z.v).p
      let q8 := fixed Frame
      let q14 := Input.shapes (feed z)
      let q22 := GermKit.U.standard Type
      let q33 := Arr I q14
      let q34 := opack fun i => (W i).val
      let q41 : Obj := Arr I Dyn
      let q42 := opack fun i => ibox (x i)
      let q88 := Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) (fun ρ => ρ.1.1.2 → Shape ρ.2.g) q33 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) (fun ρ => Frame) q8
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → GermKit.D) q41 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q22 Transfer.Prog.empty I) q42) (feed z).f) q34
      let q89 := Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q8 Transfer.Prog.empty (feed z).f
      let q90 := Transfer.Prog.push ((ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) (fun ρ => ρ.1.2 → GermKit.D) q41 (Transfer.Prog.push
        ((_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) q33 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Type) q22
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q14 q89 (Input.many (feed z) W).val) (W i).val) I) q34) q42
      let q92 := Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.1.2 → Shape ρ.1.2.g) q33 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => Shape ρ.2.g) q14 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Frame) q8 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q22 Transfer.Prog.empty I) (feed z).f) (Input.many (feed z) W).val) q34
      have q93 := id (@box_wt (feed z) I W qi1 x hw hx)
      let q132 := Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) × (ρ.1.2 → GermKit.D)) (fun ρ => Shape ρ.1.1.1.2.g) q14 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) (fun ρ => ρ.1.2 → GermKit.D) q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => ρ.2 → Shape ρ.1.2.g) q33 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Type) q22 q89 I) q34) q42) (Input.many (feed z) W).val
      have q134 := @box_wt (feed z) I W qi1 x hw hx
      have q175 := fun (q1 : ShelfModel.Stage) => have q173 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q172 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q11.run i))).g)
        (q13 : Rep q11.stage (Input.many (feed z) W).val q12) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run i))) (@Transfer.Prog.models_empty q11.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q11.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q11))) :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :); have q171 := (fun (q17 : Reidx q11.stage) (q18 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q11.run (q17.run i)))).g) (q19 : Rep q17.stage
        (W i).val q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q11.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q3 q11) q17) :);
        have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run i))))
        (@Transfer.Prog.models_empty q17.stage) q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q26 :); have q169 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q17.stage I q20) =>
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ q20 (@Transfer.Prog.models_empty q17.stage) q21 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q14 _ (fun i => Shape
        (Production.frame (q2 (q11.run (q17.run i)))).g) q23 q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :); have q168 := (fun (q30 : Reidx q17.stage) (q31 : (i : ShelfModel.Sample) → q20
        (q30.run i) → Shape (Production.frame (q2 (q11.run (q17.run (q30.run i))))).g) (q32 : Rep q30.stage q34 q31) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run i))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx q21 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ Dyn _ (fun i => GermKit.D) q35 (@Transfer.tr_std q30.stage
        (Type 2) GermKit.D) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q167 := (fun (q38 : Reidx q30.stage) (q39 : (i : ShelfModel.Sample) → q20 (q30.run (q38.run i)) → GermKit.D)
        (q40 : Rep q38.stage q42 q39) => have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q30) q38)) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx
        (Rep.reidx q21 q30) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → GermKit.D) q41 _ q42 _ q39 q44 q40 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame
        (q2 (q11.run (q17.run (q30.run (q38.run i)))))) q45 q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Shape ρ.2.g) q33 _ q34 _ (fun i => q31 (q38.run i)) q46 (@Rep.reidx _ q33 _ q34 q31 q32 q38) :);
        have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) _ _ q47 :); have q165 := (fun (q49 : Reidx q38.stage) (q50 : ∀ (i : ShelfModel.Sample) (i_1 : q20 (q30.run (q38.run
        (q49.run i)))), (q39 (q49.run i) i_1).type = Bundle (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run i))))))).C (q31 (q38.run (q49.run i)) i_1)) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q21 q30) q38) q49 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run (q38.run (q49.run i)))) (@Transfer.Prog.models_empty q49.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5 _ (fun i => q2 (q11.run (q17.run (q30.run (q38.run (q49.run i)))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx
        (Rep.reidx q3 q11) q17) q30) q38) q49) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2
        (q11.run (q17.run (q30.run (q38.run (q49.run i))))))) q52 q54 :); have q56 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q17) q30) q38) q49 :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q14 _ ((Input.many (feed z) W).val) _ (fun i => q12 (q17.run (q30.run (q38.run (q49.run i))))) q55 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Shape ρ.1.2.g) q33 _ q34 _ (fun i => q31
        (q38.run (q49.run i))) q57 (@Rep.reidx _ q33 _ q34 _ (@Rep.reidx _ q33 _ q34 q31 q32 q38) q49) :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) _ _ q58 :); have q163 := (fun
        (q60 : Reidx q49.stage) (q61 : ∀ (i : ShelfModel.Sample), ∃ (x : Finite (q20 (q30.run (q38.run (q49.run (q60.run i)))))), q12 (q17.run (q30.run (q38.run (q49.run (q60.run i))))) = Shape.pi (q31 (q38.run (q49.run (q60.run i))))) =>
        have q62 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q3 q11) q17) q30) q38) q49) q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i =>
        q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run i))))))) (@Transfer.Prog.models_empty q60.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q63 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run i)))))))) (@Transfer.Prog.models_empty q60.stage) q64 :); have q66 := (Rep.reidx (@Rep.reidx _ q14 _ _ _
        (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q18 q19 q30) q38) q49) q60 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((W i).val) _ (fun i => q18 (q30.run (q38.run (q49.run (q60.run i))))) q65 q66 :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q67 :); have q161 := (fun (q69 : Reidx q60.stage) (q70 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run
        (q60.run (q69.run i))))))))).C (q18 (q30.run (q38.run (q49.run (q60.run (q69.run i))))))) (q71 : Rep q69.stage (x i) q70) => have q84 := (Rep.reidx (@Rep.reidx _ q33 _ q34 _ (@Rep.reidx _ q33 _ q34 _
        (@Rep.reidx _ q33 _ q34 q31 q32 q38) q49) q60) q69 :); have q159 := (fun (q72 : Reidx q69.stage) (q73 : (i : ShelfModel.Sample) → q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i))))))) (q74 : Rep q72.stage i q73) =>
        have q76 := (fun (q75 : ShelfModel.Sample) => q61 (q69.run (q72.run q75)) :); have q78 := (fun (q77 : ShelfModel.Sample) => q50 (q60.run (q69.run (q72.run q77))) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q62 q69) q72)) :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i)))))))))) (@Transfer.Prog.models_empty q72.stage) q79 :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((Input.many (feed z) W).val) _ (fun i => q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i)))))))) q80 (@Rep.reidx _ q14 _ _ _
        (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ q56 q60) q69) q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ ((W i).val) _ (fun i => q18 (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run i))))))) q81 (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ q66 q69) q72) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run i))))))) q82 (@Rep.reidx _ q22 _ I _ (@Rep.reidx _ q22 _ I _ (@Rep.reidx _ q22 _ I _ q51 q60) q69) q72) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) q33 _ q34 _ (fun i => q31 (q38.run
        (q49.run (q60.run (q69.run (q72.run i)))))) q83 (Rep.reidx q84 q72) :); have q86 := (Rep.reidx (@Rep.reidx _ q41 _ q42 _ (@Rep.reidx _ q41 _ q42 _ (@Rep.reidx _ q41 _ q42 q39 q40 q49) q60) q69) q72 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → GermKit.D) q41 _ q42 _ (fun i => q39 (q49.run (q60.run (q69.run (q72.run i))))) q85 q86 :); have q91 := (@Transfer.Prog.models_assumeProof q72.stage
        (@Sigma.{2, 2} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g
        (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape
        (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g
        (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape
        (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape
        (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) =>
        Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g
        (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape
        (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.1.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame)
        fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun
        (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Shape (Inv.Palette.g (Frame.toPalette ρ.2))) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.1.1.2))) =>
        ρ.1.2 → GermKit.D.{1}) (fun ρ => ∀ (i : ρ.1.1.2), (ρ.2 i).type = Bundle ρ.1.1.1.1.1.2.C (ρ.1.2 i)) (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) × (ρ.1.1.2 → Shape ρ.2.g)) (fun ρ =>
        ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) q88) q90 (id (@box_wt (feed z) I W qi1 x hw hx)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run i)))))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i)))))))⟩, q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run i))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run i)))))⟩, q39 (q49.run (q60.run (q69.run (q72.run i))))⟩) q78 q87 :); have q94 := (@Transfer.Prog.models_assumeProof q72.stage
        ({ ρ : (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × (ρ.1.2 → GermKit.D) // ∀ (i : ρ.1.1.2), (ρ.2 i).type = Bundle ρ.1.1.1.1.1.2.C (ρ.1.2 i) }) (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.2), ρ.1.1.1.1.1.2 = Shape.pi ρ.1.1.2) (Transfer.Prog.readProp ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × Shape ρ.2.g) × (ρ.1.1.2 → Shape ρ.1.2.g)) (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) q92) (Transfer.Prog.assumeProof ((ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Type) × (ρ.2 → Shape ρ.1.1.1.2.g)) × (ρ.1.2 → GermKit.D)) (fun ρ =>
        ∀ (i : ρ.1.1.2), (ρ.2 i).type = Bundle ρ.1.1.1.1.1.2.C (ρ.1.2 i)) (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) × (ρ.1.1.2 → Shape ρ.2.g)) (fun ρ =>
        ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) q88) q90 q93) (id (@Input.packs (feed z) I qi1 W hw)) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run i)))))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i)))))))⟩, q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run i))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run i))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run i)))))⟩, q39 (q49.run (q60.run (q69.run (q72.run i))))⟩, q50 (q60.run (q69.run (q72.run i)))⟩) q76 q91 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        Bundle ρ.1.1.1.1.1.1.1.2.C ρ.1.1.1.1.1.2) (Input.Ore (feed z) (W i)) _ (x i) _ (fun i => q70 (q72.run i)) q94 (@Rep.reidx _ _ _ _ q70 q71 q72) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.1.1.1.2) I _ i _ q73 q95 q74 :); have q97 := (Transfer.Prog.tr_readProp _ (fun
        (ρ : (ρ : (ρ : { ρ : { ρ : (ρ : (ρ : (_ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape (Frame.toPalette ρ.2).g) × Shape (Frame.toPalette ρ.1.2).g) × Type) × (ρ.2 → Shape
                                 (Frame.toPalette ρ.1.1.1.2).g)) × (ρ.1.2 → GermKit.D) // ∀ (i : ρ.1.1.2), GermKit.D.type (ρ.2 i) = Bundle (g := (Frame.toPalette ρ.1.1.1.1.1.2).g) (Frame.toPalette ρ.1.1.1.1.1.2).C
                                 (ρ.1.2 i) } // ∃ (x : Finite ρ.1.1.1.2), Eq (α := Shape (Frame.toPalette ρ.1.1.1.1.1.1.2).g) ρ.1.1.1.1.1.2 (Shape.pi (ι := ρ.1.1.1.2) ρ.1.1.2) }) × Bundle (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.2).g)
        (Frame.toPalette ρ.1.1.1.1.1.1.1.2).C ρ.1.1.1.1.1.2) × ρ.1.1.1.1.1.2) => FQ.Projects (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g) (C := ((Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).C : Catalog
        (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g)) (a := ρ.1.1.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.1.1.2) (packer ρ.1.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.2 ρ.1.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.1.2 (orePi._proof_1 ⟨⟨Sigma.mk (β := fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit ρ.1.1.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2) ρ.1.1.1.1.1.2) ρ.1.1.1.1.2) ρ.1.1.1.1.1.1.1.1.2, ρ.1.1.1.2⟩, ρ.1.1.2⟩) (orePi._proof_2
        ⟨⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit ρ.1.1.1.1.1.1.1.1.1.2) ρ.1.1.1.1.1.1.2) ρ.1.1.1.1.1.2) ρ.1.1.1.1.2) ρ.1.1.1.1.1.1.1.1.2, ρ.1.1.1.2⟩, ρ.1.1.2⟩) : Bundle
        (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g) (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).C ρ.1.1.1.1.1.1.1.1.2) ρ.1.2 (Input.want (Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g) ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)
        (B := LinearMap (R := Grid.𝕜 (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g) (RingHom.id (Grid.𝕜 (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g)) ((i : ρ.1.1.1.1.1.1.2) → Shape.Sig (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g)
        (ρ.1.1.1.1.1.2 i)) (Shape.Sig (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g) (ρ.1.1.1.1.1.2 ρ.2))) (LinearMap.proj (φ := fun (j : ρ.1.1.1.1.1.1.2) => Shape.Sig (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g)
        (ρ.1.1.1.1.1.2 j)) ρ.2) : Shape.Hom (g := (Frame.toPalette ρ.1.1.1.1.1.1.1.1.1.2).g) ρ.1.1.1.1.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2)) _ _ q96 :); have q158 := (fun (q98 : Reidx q72.stage) (q99 : ∀ (i : ShelfModel.Sample), FQ.Projects
        (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))))).g) (a := q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))) (packer
        (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))))) (q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))) (q31 (q38.run (q49.run (q60.run
        (q69.run (q72.run (q98.run i))))))) (q39 (q49.run (q60.run (q69.run (q72.run (q98.run i)))))) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))) (orePi._proof_1 ⟨⟨Sigma.mk (β := fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))))))) (q20
        (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))) (q39 (q49.run (q60.run (q69.run (q72.run (q98.run i))))))) (q12 (q17.run (q30.run
        (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))), q50 (q60.run (q69.run (q72.run (q98.run i))))⟩, q61 (q69.run (q72.run (q98.run i)))⟩) (orePi._proof_2 ⟨⟨Sigma.mk (β := fun
        (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
        (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
        (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))))))) (q20
        (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))) (q39 (q49.run (q60.run (q69.run (q72.run (q98.run i))))))) (q12 (q17.run (q30.run
        (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))), q50 (q60.run (q69.run (q72.run (q98.run i))))⟩, q61 (q69.run (q72.run (q98.run i)))⟩)) (q70 (q72.run (q98.run i))) (Input.want (Shape.Hom (g := (Production.frame (q2
        (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))))).g) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))) (q18 (q30.run (q38.run (q49.run (q60.run
        (q69.run (q72.run (q98.run i))))))))) (B := LinearMap (R := Grid.𝕜 (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))))).g) (RingHom.id (Grid.𝕜 (Production.frame (q2
        (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))))).g)) ((i_1 : q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))) → (q31 (q38.run (q49.run (q60.run (q69.run
        (q72.run (q98.run i)))))) i_1).Sig) (Shape.Sig (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))))))).g) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run i)))))) (q73 (q98.run i))))) (LinearMap.proj (φ := fun (j : q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))) => (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))) j).Sig) (q73
        (q98.run i))))) => have q100 := (Rep.reidx (@Rep.reidx _ q22 _ I _ (@Rep.reidx _ q22 _ I _ (@Rep.reidx _ q22 _ I _ q51 q60) q69) q72) q98 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run
        (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i)))))))) (@Transfer.Prog.models_empty q98.stage) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → GermKit.D) q41 _ q42 _ (fun i => q39 (q49.run (q60.run
        (q69.run (q72.run (q98.run i)))))) q101 (@Rep.reidx _ q41 _ q42 _ q86 q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run (q98.run i)))))))))) (@Transfer.Prog.models_empty q98.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q62 q69) q72) q98) :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q5) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run i))))))))))) q102 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Shape ρ.2.g) q33 _ q34 _ (fun i => q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run i))))))) q105 (@Rep.reidx _ q33 _ q34 _
        (Rep.reidx q84 q72) q98) :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) _ _ q106 :); have q115 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _
        (@Rep.reidx _ q14 _ _ _ q56 q60) q69) q72) q98 :); have q157 := (fun (q108 : Reidx q98.stage) (q109 : ∀ (i : ShelfModel.Sample) (i_1 : q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i))))))))), (q39
        (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i)))))) i_1).type = Bundle (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i)))))))))))).C (q31 (q38.run
        (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i))))))) i_1)) => have q110 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q62 q69) q72) q98) q108 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5 _ (fun i => q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i)))))))))))
        (@Transfer.Prog.models_empty q108.stage) q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q5) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run (q38.run
        (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i))))))))) (@Transfer.Prog.models_empty q108.stage) (@Rep.reidx _ q22 _ I _ q100 q108) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _
        (fun i => Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i)))))))))))) q113 q112 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _
        ((Input.many (feed z) W).val) _ (fun i => q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i)))))))))) q114 (Rep.reidx q115 q108) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Shape ρ.1.2.g) q33 _ q34 _ (fun i => q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run i)))))))) q116 (@Rep.reidx _ q33 _ q34 _ (@Rep.reidx _ q33 _ q34 _ (Rep.reidx q84 q72) q98) q108) :);
        have q118 := (Transfer.Prog.tr_readProp _ (fun ρ => ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) _ _ q117 :); have q121 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _
        (@Rep.reidx _ q14 _ _ _ q66 q69) q72) q98) q108 :); have q155 := (fun (q119 : Reidx q108.stage) (q120 : ∀ (i : ShelfModel.Sample), ∃ (x : Finite (q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i))))))))))), q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))) = Shape.pi (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i)))))))))) => have q122 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))
        (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ q4 _ _ _ q110 q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ (@Subtype.val (NSA.Obj.El q14) (fun (a : NSA.Obj.El q14) =>
        Input.Active (feed z) a) (@Knobs.pi (Input.knobs (feed z)) I W)) _ (fun i => q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))) q122 (Rep.reidx
        (Rep.reidx q115 q108) q119) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q14 _ ((W i).val) _ (fun i => q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i)))))))))) q123 (Rep.reidx q121 q119) :); have q126 := (fun (q125 : ShelfModel.Sample) => q109 (q119.run q125) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Frame) q8 _ ((feed z).f) _ (fun i => Production.frame
        (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))) (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q8 (frameOf._proof_1 q5) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q119.stage) (@Rep.reidx _ q4 _ _ _ q110 q119))) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20 (q30.run
        (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))) q127 (@Rep.reidx _ q22 _ I _ (@Rep.reidx _ q22 _ I _ q100 q108) q119) :); have q129 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Shape ρ.1.2.g) q33 _ q34 _ (fun i => q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))) q128 (@Rep.reidx _ q33 _ q34 _ (@Rep.reidx _ q33 _ q34 _ (@Rep.reidx _ q33 _ q34 _
        (Rep.reidx q84 q72) q98) q108) q119) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → GermKit.D) q41 _ q42 _ (fun i => q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))) q129
        (@Rep.reidx _ q41 _ q42 _ (@Rep.reidx _ q41 _ q42 _ (@Rep.reidx _ q41 _ q42 _ q86 q98) q108) q119) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.1.2.g) q14 _ ((Input.many (feed z) W).val) _ (fun i => q12
        (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))) q130 (Rep.reidx (Rep.reidx q115 q108) q119) :); have q133 := (@Transfer.Prog.models_assumeProof q119.stage
        (@Sigma.{2, 1} (@Sigma.{2, 2} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun
        (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun
        (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => ρ.1.2 → GermKit.D.{1}) fun
        (ρ : @Sigma.{2, 2} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => ρ.1.2 → GermKit.D.{1}) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.1.1.2))) (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.2 i).type = Bundle ρ.1.1.1.1.2.C (ρ.1.1.2 i))
        (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) × (ρ.1.1.2 → Shape ρ.2.g)) (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) q88) q132 (@box_wt
        (feed z) I W qi1 x hw hx) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run
        (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))⟩, q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i)))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩) q126 q131 :); have q135 := (@Transfer.Prog.models_assumeProof q119.stage
        ({ ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) × (ρ.1.2 → GermKit.D)) × Shape ρ.1.1.1.2.g // ∀ (i : ρ.1.1.1.2), (ρ.1.2 i).type = Bundle ρ.1.1.1.1.2.C (ρ.1.1.2 i) }) (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.1.2), ρ.1.2 = Shape.pi ρ.1.1.1.2) (Transfer.Prog.readProp ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × Shape ρ.2.g) × (ρ.1.1.2 → Shape ρ.1.2.g)) (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) q92) (Transfer.Prog.assumeProof ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) × (ρ.1.2 → GermKit.D)) × Shape ρ.1.1.1.2.g) (fun ρ =>
        ∀ (i : ρ.1.1.1.2), (ρ.1.2 i).type = Bundle ρ.1.1.1.1.2.C (ρ.1.1.2 i)) (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) × (ρ.1.1.2 → Shape ρ.2.g)) (fun ρ =>
        ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) q88) q132 q134) (@Input.packs (feed z) I qi1 W hw) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run (q98.run (q108.run (q119.run i))))))))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i))))))))⟩, q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q109
        (q119.run i)⟩) q120 q133 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@orePi._proof_5 (feed z) I W qi1 x hw hx) _ q135 :); have q137 := (@Transfer.Prog.models_push q119.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (@Knobs.pi (Input.knobs (feed z)) I W)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) q14 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q14) (fun (a : NSA.Obj.El q14) => Input.Active (feed z) a) (@Knobs.pi (Input.knobs
        (feed z)) I W))) (@Subtype.val (NSA.Obj.El q14) (fun (a : NSA.Obj.El q14) => Input.Active (feed z) a) (W i))) (gather z x hw hx) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run (q108.run (q119.run i)))))))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i)))))))))⟩) (fun i => packer (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))) (q20 (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run (q98.run (q108.run (q119.run i)))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))) (q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))) (q12
        (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))) (orePi._proof_1 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run (q108.run (q119.run i))))))))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i))))))))⟩, q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q109
        (q119.run i)⟩, q120 i⟩) (orePi._proof_2 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))⟩, q20 (q30.run (q38.run (q49.run
        (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))⟩, q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i)))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q109 (q119.run i)⟩, q120 i⟩)) q124 q136 :); have q138 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q70 q71 q72) q98) q108) q119 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z (W i)) _ (x i) _ (fun i => q70 (q72.run (q98.run
        (q108.run (q119.run i))))) q137 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q14 _ ((Input.many (feed z) W).val) _ (fun i => q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run
        (q108.run (q119.run i))))))))))) q127 (Rep.reidx (Rep.reidx q115 q108) q119) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q14 _ ((W i).val) _ (fun i => q18 (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run (q98.run (q108.run (q119.run i)))))))))) q140 (Rep.reidx q121 q119) :); have q142 := (Rep.reidx (@Rep.reidx _ q22 _ I _ q100 q108) q119 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q22 _ I _ (fun i => q20
        (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))) q141 q142 :); have q144 := (Rep.reidx (@Rep.reidx _ q33 _ q34 _ (@Rep.reidx _ q33 _ q34 _ (Rep.reidx q84 q72) q98) q108) q119 :);
        have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.1.1.2.g) q33 _ q34 _ (fun i => q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))) q143 q144 :);
        have q146 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q73 (q98.run (q108.run (q119.run i)))) q145 (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i _ (@Rep.reidx _ I _ i q73 q74 q98) q108) q119) :);
        have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.eval._proof_1 (feed z) I W i) _ q146 :); have q148 := (@Transfer.Prog.models_push q119.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) × Bundle (Production.frame ρ.1.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) (@Knobs.pi
        (Input.knobs (feed z)) I W) (W i)) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) (fun (ρ : @Sigma (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) => @Bundle (Production.frame ρ.1.1.1.2).g (Production.frame ρ.1.1.1.2).C ρ.1.2) (Pool z
        (W i)) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) => @Bundle (Production.frame ρ.1.1.2).g (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (@Knobs.pi (Input.knobs (feed z)) I W)) (Transfer.Prog.push
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Shape (Production.frame ρ.1.2).g) q14 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q14) (fun
        (a : NSA.Obj.El q14) => Input.Active (feed z) a) (@Knobs.pi (Input.knobs (feed z)) I W))) (@Subtype.val (NSA.Obj.El q14) (fun (a : NSA.Obj.El q14) => Input.Active (feed z) a) (W i))) (@gather z I qi1 W x hw hx)) (x i)) (@Knobs.eval
        (Input.knobs (feed z)) I W i) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run
        (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))⟩, packer (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run
        (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))) (q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run (q108.run (q119.run i))))))))) (q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))))
        (orePi._proof_1 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run (q108.run (q119.run i)))))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))⟩, q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))⟩, q12 (q17.run
        (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q109 (q119.run i)⟩, q120 i⟩) (orePi._proof_2 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run
        (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))⟩, q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))⟩, q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run
        (q108.run (q119.run i))))))))⟩, q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))⟩, q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))⟩, q109
        (q119.run i)⟩, q120 i⟩)⟩, q70 (q72.run (q98.run (q108.run (q119.run i))))⟩) (fun (i : ShelfModel.Sample) => Input.want (Shape.Hom (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run
        (q98.run (q108.run (q119.run i))))))))))))).g) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))) (q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run
        (q108.run (q119.run i))))))))))) (B := LinearMap (R := Grid.𝕜 (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))).g) (RingHom.id (Grid.𝕜
        (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i))))))))))))).g)) ((i_1 : q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
        (q119.run i)))))))))) → (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))) i_1).Sig) (Shape.Sig (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
        (q72.run (q98.run (q108.run (q119.run i))))))))))))).g) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))) (q73 (q98.run (q108.run (q119.run i))))))) (LinearMap.proj (φ := fun (j : q20 (q30.run
        (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))))) => (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run i)))))))) j).Sig) (q73 (q98.run (q108.run
        (q119.run i)))))) q139 q147 :); have q149 := (Transfer.Prog.tr_readProp _ (fun ρ => FQ.Projects ρ.1.1.2 ρ.1.2 ρ.2) _ _ q148 :);
        have q153 : (∀ (q150 : ShelfModel.Sample), FQ.Projects (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))))).g) (a := q12 (q17.run (q30.run
          (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))) (packer (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
          (q119.run q150))))))))))))) (q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150)))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))) (q39
          (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150)))))))) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))) (orePi._proof_1 ⟨⟨Sigma.mk (β := fun
          (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
          (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
          (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
          (q119.run q150)))))))))))))) (q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))
          (q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))), q109
          (q119.run q150)⟩, q120 q150⟩) (orePi._proof_2 ⟨⟨Sigma.mk (β := fun (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g)
          (Sigma.mk (β := fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape
          (Frame.toPalette ρ.1.2).g) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
          (q72.run (q98.run (q108.run (q119.run q150)))))))))))))) (q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
          (q119.run q150)))))))))) (q39 (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))), q109
          (q119.run q150)⟩, q120 q150⟩)) (q70 (q72.run (q98.run (q108.run (q119.run q150))))) (Input.want (Shape.Hom (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
          (q119.run q150))))))))))))).g) (q12 (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))) (q18 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
          (q119.run q150))))))))))) (B := LinearMap (R := Grid.𝕜 (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))))).g) (RingHom.id (Grid.𝕜
          (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150))))))))))))).g)) ((i : q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run
          (q119.run q150)))))))))) → (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150)))))))) i).Sig) (Shape.Sig (g := (Production.frame (q2 (q11.run (q17.run (q30.run (q38.run (q49.run (q60.run (q69.run
          (q72.run (q98.run (q108.run (q119.run q150))))))))))))).g) (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150)))))))) (q73 (q98.run (q108.run (q119.run q150))))))) (LinearMap.proj (φ := fun
          (j : q20 (q30.run (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150)))))))))) => (q31 (q38.run (q49.run (q60.run (q69.run (q72.run (q98.run (q108.run (q119.run q150)))))))) j).Sig) (q73 (q98.run
          (q108.run (q119.run q150))))))) := (fun (q150 : ShelfModel.Sample) => let q151 := (q69.run (q72.run (q98.run (q108.run (q119.run q150)))) :); (q0 _ _ _ _ _ (q50 (q60.run q151)) (q61 q151) _ _ (q99 (q108.run (q119.run q150))) (q109
        (q119.run q150)) (q120 q150) :) :); have q154 := (Transfer.finish (@Projects z (@Knobs.pi (Input.knobs (feed z)) I W) (W i) (@gather z I qi1 W x hw hx) (x i) (@Knobs.eval (Input.knobs (feed z)) I W i)) _ q149 q153 :);
        (Transfer.doneBase q119.stage _ q154 :) :); (Transfer.dischargeProof _ _ _ (id (@Input.packs (feed z) I qi1 W hw)) _ q118 q155 :) :); (Transfer.dischargeProof _ _ _ q93 _ q107 q157 :) :);
        (Transfer.dischargeProof _ _ _ a _ q97 q158 :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q22 _ I _ (@Rep.reidx _ q22 _ I _ q51 q60) q69) q159 :) :); (Transfer.discharge _ _ (Pool z (W i)) _ _ q68 q161 :) :);
        (Transfer.dischargeProof _ _ _ (id (id (@Input.packs (feed z) I qi1 W hw))) _ q59 q163 :) :); (Transfer.dischargeProof _ _ _ (id (id (@box_wt (feed z) I W qi1 x hw hx))) _ q48 q165 :) :);
        (Transfer.discharge _ _ q41 _ _ q37 q167 :) :); (Transfer.discharge _ _ q33 _ _ q29 q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q169 :) :);
        (Transfer.discharge _ _ q14 _ _ q16 q171 :) :); (Transfer.discharge _ _ q14 _ _ q10 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q173 :)
      exact Transfer.doneClose _ _ q175); rename_i qc0; clear I qc0 W projects_eval x i hw hx a; intro capture capture capture I capture capture capture capture capture i a capture capture); exact a

variable {x : ∀ i, z.Pool (W i)}

set_option maxHeartbeats 4000000 in
/-- Feeds pass to products (for `cue`, adapt `Blend.admits`). -/
lemma feed_gather (h : ∀ i, z.Feed (x i))
    (hw : Legal W) (hx : Legal x) :
    z.Feed (z.gather x hw hx) := by
  refine ⟨fine (hw := by exact fun I => hw I) (hx := by exact fun I => hx I) x (fun i => (h i).fine), ?_⟩
  have cue := fun i => (h i).cue
  obtain ⟨W,a,rfl⟩ := z.feed.unpack hw
  obtain ⟨x,e,rfl⟩ := hx.sections
  (suffices q0 : ∀ {I : Type} (capture : Production) (capture_1 : Shape (Production.frame capture).g) (W : I → Shape (Production.frame capture).g), (∃ (x : Finite I), capture_1 = Shape.pi fun (i : I) => W i) → ∀ (capture_2 : ∀ (i : I), (fun
     (i : I) => Bundle (Production.frame capture).C (W i)) i = Bundle (Production.frame capture).C (W i)) (x : (x : I) → (fun (i : I) => Bundle (Production.frame capture).C (W i)) x), (∀ (i : I), Production.Cue capture (S := W i) (cast
     (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun
     (ρ : PUnit.{1}) => Type 1) PUnit.unit ((fun (i : I) => Bundle (Production.frame capture).C (W i)) i)) (Bundle (Production.frame capture).C (W i)), capture_2 i⟩ (x i))) (x i))) → ∀ (capture_3 : ∀ (i : I), GermKit.D.type ((fun (i : I) =>
     { type := Bundle (Production.frame capture).C (W i), val := (cast (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun
         (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit ((fun (i : I) => Bundle (Production.frame capture).C (W i)) i)) (Bundle (Production.frame capture).C
         (W i)), capture_2 i⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) (x i))) (x i) : Bundle (Production.frame capture).C (W i)) : GermKit.D.{1} }) i) = Bundle (g := (Production.frame capture).g)
     (Production.frame capture).C ((fun (i : I) => W i) i)) (capture_4 : ∃ (x : Finite I), capture_1 = Shape.pi fun (i : I) => W i), Production.Cue capture (packer (Production.frame capture) I (fun (i : I) => W i) (fun (i : I) =>
     { type := Bundle (Production.frame capture).C (W i), val := (cast (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun
         (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit ((fun (i : I) => Bundle (Production.frame capture).C (W i)) i)) (Bundle (Production.frame capture).C
         (W i)), capture_2 i⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) (x i))) (x i) : Bundle (Production.frame capture).C (W i)) : GermKit.D.{1} }) capture_1 (orePi._proof_1 (⟨(⟨Sigma.mk (β := fun
     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
     (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
     (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Production.frame capture)) I) fun (i : I) => W i) fun (i : I) =>
     { type := Bundle (Production.frame capture).C (W i), val := (cast (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun
         (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit ((fun (i : I) => Bundle (Production.frame capture).C (W i)) i)) (Bundle (Production.frame capture).C
         (W i)), capture_2 i⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) (x i))) (x i) : Bundle (Production.frame capture).C
         (W i)) : GermKit.D.{1} }) capture_1, capture_3⟩ : { ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) × Shape
                                                               (Frame.toPalette ρ.1.1.1.2).g // ∀ (i : ρ.1.1.1.2), GermKit.D.type (ρ.1.2 i) = Bundle (g := (Frame.toPalette ρ.1.1.1.1.2).g) (Frame.toPalette ρ.1.1.1.1.2).C
                                                               (ρ.1.1.2 i) }), capture_4⟩ : { ρ : { ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) × Shape
                                                                                                      (Frame.toPalette ρ.1.1.1.2).g // ∀ (i : ρ.1.1.1.2), GermKit.D.type (ρ.1.2 i) = Bundle (g := (Frame.toPalette ρ.1.1.1.1.2).g)
                                                                                                      (Frame.toPalette ρ.1.1.1.1.2).C (ρ.1.1.2 i) } // ∃ (x : Finite ρ.1.1.1.1.2), Eq (α := Shape (Frame.toPalette ρ.1.1.1.1.1.2).g) ρ.1.2
                                                                                                (Shape.pi (ι := ρ.1.1.1.1.2) ρ.1.1.1.2) })) (orePi._proof_2 (⟨(⟨Sigma.mk (β := fun
     (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) => Shape (Frame.toPalette ρ.1.1.1.2).g) (Sigma.mk (β := fun
     (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) => ρ.1.2 → GermKit.D) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => ρ.2 → Shape (Frame.toPalette ρ.1.2).g) (Sigma.mk
     (β := fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Frame) PUnit.unit (Production.frame capture)) I) fun (i : I) => W i) fun (i : I) =>
     { type := Bundle (Production.frame capture).C (W i), val := (cast (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun
         (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit ((fun (i : I) => Bundle (Production.frame capture).C (W i)) i)) (Bundle (Production.frame capture).C
         (W i)), capture_2 i⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) (x i))) (x i) : Bundle (Production.frame capture).C
         (W i)) : GermKit.D.{1} }) capture_1, capture_3⟩ : { ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) × Shape
                                                               (Frame.toPalette ρ.1.1.1.2).g // ∀ (i : ρ.1.1.1.2), GermKit.D.type (ρ.1.2 i) = Bundle (g := (Frame.toPalette ρ.1.1.1.1.2).g) (Frame.toPalette ρ.1.1.1.1.2).C
                                                               (ρ.1.1.2 i) }), capture_4⟩ : { ρ : { ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape (Frame.toPalette ρ.1.2).g)) × (ρ.1.2 → GermKit.D)) × Shape
                                                                                                      (Frame.toPalette ρ.1.1.1.2).g // ∀ (i : ρ.1.1.1.2), GermKit.D.type (ρ.1.2 i) = Bundle (g := (Frame.toPalette ρ.1.1.1.1.2).g)
                                                                                                      (Frame.toPalette ρ.1.1.1.1.2).C (ρ.1.1.2 i) } // ∃ (x : Finite ρ.1.1.1.1.2), Eq (α := Shape (Frame.toPalette ρ.1.1.1.1.1.2).g) ρ.1.2
                                                                                                (Shape.pi (ι := ρ.1.1.1.1.2) ρ.1.1.1.2) }))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := GermKit.U.standard Type
      let q7 := fixed Production
      let q8 := (Playhouse.showing z.toPlayhouse z.v).p
      let q11 := fixed Frame
      let q17 := Input.shapes (feed z)
      let q18 := Input.reg (feed z) W a
      let q22 := GermKit.U.standard (Type 1)
      let q28 := Arr I q17
      have q30 := @Input.packs (feed z) I qi1 q18 (fun (q29 : Probe) => hw q29)
      let q49 := opack fun i => (Input.reg (feed z) W a i).val
      have q56 := fun (q54 : NSA.Obj.El I) => have q55 := (@evalSec._proof_1 _ _ (@Scale.Small.testable _ _ qi1) e q54 :); (id q55 :)
      let q61 := opack fun i => Pool z (Input.reg (feed z) W a i)
      let q81 := Arr I q22
      let q119 := opack fun i => Pool z (Input.reg (feed z) W a i)
      let q168 := DArr q119
      have q174 := @Scale.Small.testable _ _ qi1
      have q181 := id (@box_wt (feed z) I q18 qi1 (evalSec x e) hw hx)
      let q239 := opack fun i => ibox (evalSec x e i)
      have q288 := @orePi._proof_5 (feed z) I q18 qi1 (evalSec x e) hw hx
      let q373 := Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) (fun ρ => ρ.1.1.2 → Shape ρ.2.g) q28 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) (fun ρ => Frame) q11
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → GermKit.D) (Arr I Dyn) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) q239) (feed z).f) q49
      let q374 := Transfer.Prog.push ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) × (ρ.1.2 → GermKit.D)) (fun ρ => Shape ρ.1.1.1.2.g) q17 (Transfer.Prog.push
        ((ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) (fun ρ => ρ.1.2 → GermKit.D) (Arr I Dyn) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => ρ.2 → Shape ρ.1.2.g) q28 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) I) q49) q239) (Input.many (feed z) q18).val
      have q376 := @box_wt (feed z) I q18 qi1 (evalSec x e) hw hx
      have q400 := fun (q1 : ShelfModel.Stage) => have q398 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q396 := (fun (q5 : ShelfModel.Sample → Production) (q6 : Rep q1 z.p q5) =>
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q9 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 i)) (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q12 :); have q395 := (fun (q14 : Reidx q1)
        (q15 : (i : ShelfModel.Sample) → Shape (Production.frame (q5 (q14.run i))).g) (q16 : Rep q14.stage (Input.many (feed z) q18).val q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run i))
        (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run i))) (@Transfer.Prog.models_empty q14.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q11 (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 q7 _ _ q5 q6 q14))) :);
        have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run i))).g) q19 q21 :);
        have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q394 := (fun (q25 : Reidx q14.stage) (q26 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run i)) → Shape (Production.frame (q5 (q14.run
        (q25.run i)))).g) (q27 : Rep q25.stage W q26) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q14) q25) :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q6 q14) q25) :);
        have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run i)))) q31 q33 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q17 _ ((Input.many (feed z) q18).val) _ (fun i => q15 (q25.run i)) q34 (@Rep.reidx _ q17 _ _ q15 q16 q25) :); have q47 := (fun (q36 : NSA.Obj.El I)
        (q37 : Reidx q25.stage) (q38 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q37.run i)))) (q39 : Rep q37.stage q36 q38) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run
        (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q37) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run
        (q25.run (q37.run i))))) (@Transfer.Prog.models_empty q37.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11 (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q37.stage)
        (@Rep.reidx _ q7 _ _ _ (Rep.reidx (Rep.reidx q6 q14) q25) q37))) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape
        (Production.frame (q5 (q14.run (q25.run (q37.run i))))).g) q40 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q37.run i)) q43 (@Rep.reidx _ q28 _ W q26 q27 q37) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q36 _ q38 q44 q39 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q36) _ q45 :) :); have q48 := (opack_rep _ q17 (fun i => (Input.reg
        (feed z) W a i).val) _ _ _ (Rep.reidx (Rep.reidx q3 q14) q25) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty q25.stage) q33)) q47 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Shape ρ.1.2.g) q28 _ q49 _ (fun i i_1 => q26 i i_1) q35 q48 :); have q51 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) _ _ q50 :); have q393 := (fun (q52 : Reidx q25.stage) (q53 : ∀ (i : ShelfModel.Sample), ∃ (x : Finite (q2 (q14.run (q25.run (q52.run i))))), q15 (q25.run (q52.run i)) = Shape.pi
        fun i_1 => q26 (q52.run i) i_1) => have q96 := (fun (q57 : NSA.Obj.El I) (q58 : Reidx q52.stage) (q59 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q58.run i))))) (q60 : Rep q58.stage q57 q59) => have q62 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q25) q52) q58 :); have q79 := (fun (q63 : NSA.Obj.El I) (q64 : Reidx q58.stage) (q65 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q58.run (q64.run i))))))
        (q66 : Rep q64.stage q63 q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run (q52.run (q58.run (q64.run i)))))) (@Transfer.Prog.models_empty q64.stage)
        (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (Rep.reidx (Rep.reidx q6 q14) q25) q52) q58) q64) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q67 :);
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q58.run (q64.run i))))))) (@Transfer.Prog.models_empty q64.stage) q68 :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q58.run (q64.run i)))))) (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ q4 _ I _ q62 q64) :);
        have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q58.run
        (q64.run i))))))).g) q70 q71 :); have q73 := (Rep.reidx (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W q26 q27 q52) q58) q64 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run
        (q58.run (q64.run i)))) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q63 _ q65 q74 q66 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q63) _ q75 :);
        have q77 := (@Transfer.Prog.models_push q64.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) ((Input.reg (feed z) W a q63).val) (fun i =>
        ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q58.run (q64.run i))))))⟩) (fun i => q26 (q52.run (q58.run (q64.run i))) (q65 i)) q69 q76 :); (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q77 :) :);
        have q80 := (opack_rep _ _ (fun i => Pool z (Input.reg (feed z) W a i)) _ _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q58.run i)))))).C (q26 (q52.run (q58.run i)) i_1)) q62 (@Transfer.tr_std q58.stage
        (Type 2) (Type 1)) q79 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q62 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ q22 _ (fun i => Type 1) q82 (@Transfer.tr_std q58.stage (Type 2) (Type 1)) :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q81 _ q61 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q58.run i)))))).C (q26 (q52.run (q58.run i)) i_1)) q83 q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q57 _ q59 q84 q60 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q22 q61 q57) _ q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q58.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (Rep.reidx (Rep.reidx q6 q14) q25) q52) q58)) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _
        ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q58.run i)))))) (@Transfer.Prog.models_empty q58.stage) q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape
        (Production.frame (q5 (q14.run (q25.run (q52.run (q58.run i)))))).g) q82 (@Transfer.Prog.rep_readType _ _ _ _ _ q88) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run
        (q58.run i))) q89 (Rep.reidx (@Rep.reidx _ q28 _ W q26 q27 q52) q58) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q57 _ q59 q90 q60 :); have q92 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q17 W q57) _ q91 :); have q93 := (@Transfer.Prog.models_push q58.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f)
        ((Input.reg (feed z) W a q57).val) (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q58.run i)))))⟩) (fun i => q26 (q52.run (q58.run i)) (q59 i)) q88 q92 :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle ρ.1.2.C ρ.2) _ _ q93 :); (Transfer.tr_eq _ _ (ieval q61 q57) (Pool z (Input.reg (feed z) W a q57)) _ _ q86 q94 :) :); have q97 := (Transfer.tr_all _ _ (fun i => ieval q61 i = Pool z (Input.reg (feed z) W a i)) (fun i i_1 =>
        Bundle (Production.frame (q5 (q14.run (q25.run (q52.run i))))).C (q26 (q52.run i) i_1) = Bundle (Production.frame (q5 (q14.run (q25.run (q52.run i))))).C (q26 (q52.run i) i_1)) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q25) q52) q96 :); have q392 := (fun (q98 : Reidx q52.stage) (q99 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q14.run (q25.run (q52.run (q98.run i))))), Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run i)))))).C (q26 (q52.run (q98.run i)) i_1) = Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run i)))))).C (q26 (q52.run (q98.run i)) i_1)) => have q100 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q25) q52) q98 :); have q117 := (fun (q101 : NSA.Obj.El I) (q102 : Reidx q98.stage) (q103 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q102.run i)))))) (q104 : Rep q102.stage q101 q103) =>
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run (q102.run i)))))) (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _
        (@Rep.reidx _ q7 _ _ _ (Rep.reidx (Rep.reidx q6 q14) q25) q52) q98) q102) :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _
        ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q102.run i))))))) (@Transfer.Prog.models_empty q102.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2
        (q14.run (q25.run (q52.run (q98.run (q102.run i)))))) (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx _ q4 _ I _ q100 q102) :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q107 :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q102.run i))))))).g) q108 q109 :); have q111 := (Rep.reidx (@Rep.reidx _ q28 _ W _
        (@Rep.reidx _ q28 _ W q26 q27 q52) q98) q102 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q102.run i)))) q110 q111 :); have q113 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) I _ q101 _ q103 q112 q104 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q101) _ q113 :); have q115 := (@Transfer.Prog.models_push q102.stage ((_ : PUnit.{1}) × Frame) (fun ρ =>
        Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) ((Input.reg (feed z) W a q101).val) (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q102.run i))))))⟩) (fun i => q26 (q52.run (q98.run (q102.run i))) (q103 i)) q107 q114 :); (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q115 :) :); have q118 := (opack_rep _ _ (fun i => Pool z (Input.reg
        (feed z) W a i)) _ _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run i)))))).C (q26 (q52.run (q98.run i)) i_1)) q100 (@Transfer.tr_std q98.stage (Type 2) (Type 1)) q117 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run i))))) (@Transfer.Prog.models_empty q98.stage) q100 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Type 1) (Arr I (fixed (Type 1))) _ q119 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run i)))))).C (q26 (q52.run (q98.run i)) i_1)) q120 q118 :); have q122 := (Transfer.Prog.rep_readType _
        (fun ρ => (x : ρ.1.2) → ρ.2 x) _ _ q121 :); have q390 := (fun (q123 : Reidx q98.stage) (q124 : (i : ShelfModel.Sample) → (x : q2 (q14.run (q25.run (q52.run (q98.run (q123.run i)))))) → Bundle (Production.frame (q5 (q14.run (q25.run
        (q52.run (q98.run (q123.run i))))))).C (q26 (q52.run (q98.run (q123.run i))) x)) (q125 : Rep q123.stage x q124) =>
        have q177 : (∀ (q126 : NSA.Obj.El I) (q127 : Reidx q123.stage) (q128 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i))))))), Rep q127.stage (α := fun (i : ShelfModel.Sample) => q2 (q14.run
          (q25.run (q52.run (q98.run (q123.run (q127.run i))))))) q126 q128 → Transfer.Tr q127.stage (Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) =>
          Production))).g) × Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C
          (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun
          (x : PUnit.{1}) => Production))).g) × Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) =>
          Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) => Production.Cue (ρ.fst (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame
          (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) =>
          Production))).g))).fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production)) (ρ.snd (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame
          (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) =>
          Production))).g))))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
          (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun
          (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (Pool z (Input.reg (feed z) W a q126)) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) q17 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Production) q7 Transfer.Prog.empty z.p) ((Input.reg (feed z) W a q126).val (p := fun (a : NSA.Obj.El q17) => Input.Active (feed z) a))) (evalSec x e q126))) fun (i : ShelfModel.Sample) => Production.Cue (Sigma.snd (β := fun
          (x : PUnit.{1}) => Production) (Sigma.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) (Sigma.fst (β := fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame
          (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) =>
          Production))).g))) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun
          (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape
          (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) (Sigma.mk (β := fun
          (x : PUnit.{1}) => Production) PUnit.unit (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))) (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))) (cast (itransport._proof_1 (Sigma.mk (β := fun
          (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle
          (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i)))) (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
          (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))), q99 (q123.run (q127.run i)) (q128 i)⟩ (q124 (q127.run i) (q128 i)))) (q124 (q127.run i) (q128 i))))))) (S := Sigma.snd (β := fun
          (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) (Sigma.fst (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun
          (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) =>
          Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
          (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) =>
          Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) (Sigma.mk (β := fun (x : PUnit.{1}) => Production) PUnit.unit (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
          (q127.run i)))))))) (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))) (cast (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2)
          ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26
          (q52.run (q98.run (q123.run (q127.run i)))) (q128 i)))) (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))), q99 (q123.run
          (q127.run i)) (q128 i)⟩ (q124 (q127.run i) (q128 i)))) (q124 (q127.run i) (q128 i)))))) (Sigma.snd (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) =>
          Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) => Production))).C (ρ.snd (β := fun
          (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (ρ.snd (β := fun
          (x : PUnit.{1}) => Production))).g) => Bundle (Production.frame (ρ.fst (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g).snd (β := fun (x : PUnit.{1}) =>
          Production))).C (ρ.snd (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g))) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Shape
          (Production.frame (ρ.snd (β := fun (x : PUnit.{1}) => Production))).g) (Sigma.mk (β := fun (x : PUnit.{1}) => Production) PUnit.unit (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))) (q26 (q52.run (q98.run
          (q123.run (q127.run i)))) (q128 i))) (cast (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run
          (q127.run i)))) (q128 i)))) (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))), q99 (q123.run (q127.run i)) (q128 i)⟩ (q124
          (q127.run i) (q128 i)))) (q124 (q127.run i) (q128 i)))))) := (fun (q126 : NSA.Obj.El I) (q127 : Reidx q123.stage) (q128 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))
        (q129 : Rep q127.stage q126 q128) => have q130 := (Rep.reidx (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (Rep.reidx (Rep.reidx q6 q14) q25) q52) q98) q123) q127 :); have q131 := (Transfer.Prog.models_push _
        (fun ρ => Production) q7 _ z.p _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i))))))) (@Transfer.Prog.models_empty q127.stage) q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _
        ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))) (@Transfer.Prog.models_empty q127.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11 (frameOf._proof_1 q8) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q127.stage) q130)) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q132 :); have q134 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i))))))) (@Transfer.Prog.models_empty q127.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q100 q123) q127) :);
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).g) q134 q133 :); have q136 := (Rep.reidx
        (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W q26 q27 q52) q98) q123) q127 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run
        (q127.run i))))) q135 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q126 _ q128 q137 q129 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q126) _ q138 :);
        have q140 := (@Transfer.Prog.models_push q127.stage ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q7 Transfer.Prog.empty z.p) ((Input.reg
        (feed z) W a q126).val) (fun i => ⟨PUnit.unit, q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i))))))⟩) (fun i => q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i)) q131 q139 :);
        have q141 := (@evalSec._proof_1 _ _ (@Scale.Small.testable _ _ qi1) e q126 :); have q143 := (fun (q142 : ShelfModel.Sample) => q99 (q123.run (q127.run q142)) (q128 q142) :); have q156 := (fun (q144 : NSA.Obj.El I)
        (q145 : Reidx q127.stage) (q146 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run (q145.run i)))))))) (q147 : Rep q145.stage q144 q146) => have q148 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run (q145.run i))))))))) (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11
        (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx _ q7 _ _ _ q130 q145))) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run (q145.run i)))))))) (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q100 q123) q127) q145) :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run (q145.run i))))))))).g) q149
        (@Transfer.Prog.rep_readType _ _ _ _ _ q148) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q127.run (q145.run i)))))) q150
        (@Rep.reidx _ q28 _ W _ q136 q145) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q144 _ q146 q151 q147 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q144) _ q152 :);
        have q154 := (@Transfer.Prog.models_push q145.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) ((Input.reg (feed z) W a q144).val)
        (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run (q145.run i))))))))⟩) (fun i => q26 (q52.run (q98.run (q123.run (q127.run (q145.run i))))) (q146 i)) q148 q153 :);
        (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q154 :) :); have q157 := (opack_rep _ _ (fun i => Pool z (Input.reg (feed z) W a i)) _ _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) i_1)) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q100 q123) q127) (@Transfer.tr_std q127.stage (Type 2) (Type 1)) q156 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ q22 _ (fun i => Type 1) q134 (@Transfer.tr_std q127.stage (Type 2) (Type 1)) :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q81 _ q61 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) i_1)) q158 q157 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q126 _ q128 q159 q129 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q22 q61 q126) _ q160 :); let q162 := (ieval q61 q126 :);
        have q163 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q162 _ (fun i => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i))))
        (q128 i))) (@Transfer.Prog.models_empty q127.stage) q161 :); let q164 := (Pool z (Input.reg (feed z) W a q126) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q164 _ (fun i => Bundle (Production.frame (q5
        (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))) q163 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q17 _ _ _ _ q132 q139)) :); have q166 := (@Transfer.Prog.models_assumeProof q127.stage ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 = ρ.2) (q162 = q164) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q162) q164) q141 (fun i => ⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run
        (q127.run i)))) (q128 i))⟩) q143 q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type 1) (Arr I (fixed (Type 1))) _ q119 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
        (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) i_1)) q134 (@opack_rep _ I _ _ _ _ _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q100 q123) q127) (@Transfer.tr_std q127.stage (Type 2) (Type 1)) q156) :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) q168 _ x _ (fun i => q124 (q127.run i)) q167 (@Rep.reidx _ _ _ x q124 q125 q127) :); have q170 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q126 _ q128 q169 q129 :); have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I q119 x q126) _ q170 :); have q172 := (@Transfer.Prog.models_push q127.stage
        ({ ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q162 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 = ρ.2) (q162 = q164) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q162) q164) q141) (deval x q126) (fun i => ⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run
        (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run
        (q123.run (q127.run i)))) (q128 i))⟩, q99 (q123.run (q127.run i)) (q128 i)⟩) (fun i => q124 (q127.run i) (q128 i)) q166 q171 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (itransport._proof_2 _ _ q141 (deval x q126)) _ q172 :);
        have q175 := (@Transfer.Prog.models_push q127.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) q164 (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Shape (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q7 Transfer.Prog.empty z.p) (Input.reg (feed z) W a q126).val) (evalSec x e q126) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q25.run
        (q52.run (q98.run (q123.run (q127.run i))))))⟩, q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i)⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q127.run i)))) (q128 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q127.run i)))))))).C (q26 (q52.run (q98.run (q123.run
        (q127.run i)))) (q128 i))⟩, q99 (q123.run (q127.run i)) (q128 i)⟩, q124 (q127.run i) (q128 i)⟩) (q124 (q127.run i) (q128 i))) q140 q173 :); (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ q175 :) :);
        have q178 := (@Transfer.tr_all q123.stage I (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run i)))))) (fun i => Cue z (evalSec x e i)) (fun i i_1 => Production.Cue (q5 (q14.run (q25.run (q52.run (q98.run (q123.run i))))))
        (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run i))))))).C (q26 (q52.run (q98.run (q123.run i))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run (q123.run i))))))).C (q26 (q52.run (q98.run (q123.run i))) i_1)⟩, q99 (q123.run i) i_1⟩, q124 i i_1⟩) (q124 i i_1))) (@Rep.reidx _ q4 _ I _ q100 q123) q177 :); have q265 := (Rep.reidx (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q25) q52) q98) q123 :); have q389 := (fun (q179 : Reidx q123.stage) (q180 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q14.run (q25.run (q52.run (q98.run (q123.run
        (q179.run i))))))), Production.Cue (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i))))))) (cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
        (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run
        (q179.run i)))) i_1)⟩, q99 (q123.run (q179.run i)) i_1⟩, q124 (q179.run i) i_1⟩) (q124 (q179.run i) i_1))) => have q187 := (Rep.reidx (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (Rep.reidx
        (Rep.reidx q6 q14) q25) q52) q98) q123) q179 :); have q193 := (Rep.reidx (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W q26 q27 q52) q98) q123) q179 :);
        have q237 : (∀ (q182 : NSA.Obj.El I) (q183 : Reidx q179.stage) (q184 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i)))))))), Rep q183.stage (α := fun (i : ShelfModel.Sample) => q2
          (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i)))))))) q182 q184 → Rep q183.stage (α := fun (i : ShelfModel.Sample) => GermKit.D) (Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => GermKit.D) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => { type := ρ.1.2, val := ρ.2 : GermKit.D.{1} }) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun
          (ρ : (_ : PUnit.{1}) × Type 1) => ρ.2) (Input.Ore (feed z) (Input.reg (feed z) W a q182)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1) q22 Transfer.Prog.empty (Input.Ore (feed z) (Input.reg (feed z) W a q182)))
          (evalSec x e q182)) Dyn (ibox._proof_1 (evalSec x e q182))) fun (i : ShelfModel.Sample) =>
          { type := (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => ρ.snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
              (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i)))) (cast (itransport._proof_1 (Sigma.mk (β := fun
              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i)))) (Bundle (Production.frame (q5 (q14.run (q25.run
              (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))), q99 (q123.run (q179.run (q183.run i))) (q184 i)⟩ (q124 (q179.run (q183.run i)) (q184 i))))
              (q124 (q179.run (q183.run i)) (q184 i)))).1.2, val := (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => ρ.snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i)))) (cast (itransport._proof_1 (Sigma.mk (β := fun
              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i)))) (Bundle (Production.frame (q5 (q14.run (q25.run
              (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))), q99 (q123.run (q179.run (q183.run i))) (q184 i)⟩ (q124 (q179.run (q183.run i)) (q184 i))))
              (q124 (q179.run (q183.run i)) (q184 i)))).2 }) := (fun (q182 : NSA.Obj.El I) (q183 : Reidx q179.stage) (q184 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))
        (q185 : Rep q183.stage q182 q184) => let q186 := (Input.Ore (feed z) (Input.reg (feed z) W a q182) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q179.run (q183.run i)))))))) (@Transfer.Prog.models_empty q183.stage) (Rep.reidx q187 q183) :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q188 :); have q190 := (Transfer.Prog.models_push _
        (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))) (@Transfer.Prog.models_empty q183.stage) q189 :);
        have q191 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i)))))))) (@Transfer.Prog.models_empty q183.stage) (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q100 q123) q179) q183) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
        (q179.run (q183.run i))))))))).g) q191 (@Transfer.Prog.rep_readType _ _ _ _ _ q190) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run
        (q183.run i)))))) q192 (Rep.reidx q193 q183) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ q184 q194 q185 :); have q196 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q182) _ q195 :);
        have q197 := (@Transfer.Prog.models_push q183.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) ((Input.reg (feed z) W a q182).val)
        (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))⟩) (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i)) q190 q196 :);
        have q198 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q186 _ (fun i => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))) (@Transfer.Prog.models_empty q183.stage) q198 :); have q200 := (itransport._proof_2 _ _
        (@evalSec._proof_1 _ _ q174 e q182) (deval x q182) :); have q203 := (fun (q201 : ShelfModel.Sample) => q99 (q123.run (q179.run (q183.run q201))) (q184 q201) :); have q217 := (fun (q204 : NSA.Obj.El I) (q205 : Reidx q183.stage)
        (q206 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run (q205.run i))))))))) (q207 : Rep q205.stage q204 q206) => have q208 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _
        ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run (q205.run i)))))))))) (@Transfer.Prog.models_empty q205.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11
        (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q205.stage) (@Rep.reidx _ q7 _ _ _ (Rep.reidx q187 q183) q205))) :); have q209 := (Rep.reidx (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q100 q123) q179) q183) q205 :); have q210 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run
        (q205.run i))))))))) (@Transfer.Prog.models_empty q205.stage) q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
        (q179.run (q183.run (q205.run i)))))))))).g) q210 (@Transfer.Prog.rep_readType _ _ _ _ _ q208) :); have q212 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run
        (q183.run (q205.run i))))))) q211 (@Rep.reidx _ q28 _ W _ (Rep.reidx q193 q183) q205) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q204 _ q206 q212 q207 :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q17 W q204) _ q213 :); have q215 := (@Transfer.Prog.models_push q205.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f)
        ((Input.reg (feed z) W a q204).val) (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run (q205.run i)))))))))⟩) (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q183.run
        (q205.run i)))))) (q206 i)) q208 q214 :); (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q215 :) :); have q218 := (opack_rep _ _ (fun i => Pool z (Input.reg (feed z) W a i)) _ _ (fun i i_1 => Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) i_1)) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ q100 q123) q179) q183) (@Transfer.tr_std q183.stage (Type 2) (Type 1)) q217 :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ q22 _ (fun i => Type 1) q191
        (@Transfer.tr_std q183.stage (Type 2) (Type 1)) :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q81 _ q61 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) i_1)) q219 q218 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q182 _ q184 q220 q185 :);
        have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q22 q61 q182) _ q221 :); let q223 := (ieval q61 q182 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q223 _ (fun i => Bundle (Production.frame
        (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))) (@Transfer.Prog.models_empty q183.stage) q222 :); let q225 := (Pool z
        (Input.reg (feed z) W a q182) :); have q226 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q225 _ (fun i => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26
        (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))) q224 q198 :); have q227 := (@Transfer.Prog.models_assumeProof q183.stage ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 = ρ.2) (q223 = q225)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q223) q225) (@evalSec._proof_1 _ _ q174 e q182) (fun i => ⟨⟨PUnit.unit, Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩) q203 q226 :); have q228 := (opack_rep _ _ (fun i => Pool z (Input.reg (feed z) W a i)) _ _ (fun i i_1 =>
        Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) i_1)) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ q100 q123) q179) q183) (@Transfer.tr_std q183.stage (Type 2) (Type 1)) q217 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type 1) (Arr I (fixed (Type 1))) _ q119 _ (fun i i_1 => Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) i_1)) q191 q228 :); have q230 := (Transfer.Prog.models_push _ (fun ρ =>
        (x : ρ.1.2) → ρ.2 x) q168 _ x _ (fun i => q124 (q179.run (q183.run i))) q229 (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x q124 q125 q179) q183) :); have q231 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q182 _ q184 q230 q185 :); have q232 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I q119 x q182) _ q231 :); have q233 := (@evalSec._proof_1 _ _ q174 e q182 :); have q234 := (@Transfer.Prog.models_push q183.stage
        ({ ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q223 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 = ρ.2) (q223 = q225) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q223) q225) q233) (deval x q182) (fun i => ⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run
        (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩, q99 (q123.run (q179.run (q183.run i))) (q184 i)⟩) (fun i => q124 (q179.run (q183.run i)) (q184 i)) q227 q232 :);
        have q235 := (@Transfer.Prog.models_push q183.stage ((_ : PUnit.{1}) × Type 1) (fun ρ => ρ.2) q186 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q186) (evalSec x e q182) (fun i => ⟨PUnit.unit, Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run (q123.run (q179.run (q183.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q183.run i))))) (q184 i))⟩, q99 (q123.run (q179.run (q183.run i))) (q184 i)⟩, q124 (q179.run (q183.run i)) (q184 i)⟩) (q124 (q179.run
        (q183.run i)) (q184 i))) q199 (Transfer.Prog.rep_read _ _ _ _ _ q200 _ q234) :); (Transfer.Prog.rep_read _ _ _ _ _ (@ibox._proof_1 q186 (evalSec x e q182)) _ q235 :) :); have q238 := (@opack_rep q179.stage I Dyn (fun i => ibox
        (evalSec x e i)) (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i))))))) (fun i => GermKit.D) (fun i i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1), val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle
            (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
            (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1)⟩, q99 (q123.run (q179.run i)) i_1⟩, q124 (q179.run i) i_1⟩) (q124 (q179.run i) i_1) }) (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179)
        (@Transfer.tr_std q179.stage (Type 2) GermKit.D) q237 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))
        (@Transfer.Prog.models_empty q179.stage) (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) :); have q241 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → GermKit.D) (Arr I Dyn) _ q239 _ (fun i i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1), val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle
            (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
            (q179.run i)))))))).C (q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1)⟩, q99 (q123.run (q179.run i)) i_1⟩, q124 (q179.run i) i_1⟩) (q124 (q179.run i) i_1) }) q240 q238 :); have q242 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run i)))))))) q241 (@Transfer.Prog.rep_read _ _ _ _ _ q11 (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q179.stage) q187)) :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q179.run i)))))))) (@Transfer.Prog.models_empty q179.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11 (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _
        (@Transfer.Prog.models_empty q179.stage) q187)) :); have q244 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q243 :); have q256 := (fun (q245 : NSA.Obj.El I) (q246 : Reidx q179.stage)
        (q247 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q246.run i)))))))) (q248 : Rep q246.stage q245 q247) => have q249 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _
        (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q246.run i))))))))) (@Transfer.Prog.models_empty q246.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q11 (frameOf._proof_1 q8) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q246.stage) (@Rep.reidx _ q7 _ _ _ q187 q246))) :); have q250 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q249 :);
        have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q246.run i)))))))) (@Transfer.Prog.models_empty q246.stage) (@Rep.reidx _ q4 _ I _ (Rep.reidx
        (@Rep.reidx _ q4 _ I _ q100 q123) q179) q246) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q246.run i))))))))).g) q251 q250 :); have q253 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q246.run i)))))) q252 (@Rep.reidx _ q28 _ W _ q193 q246) :);
        have q254 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q245 _ q247 q253 q248 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q245) _ q254 :) :); have q257 := (opack_rep _ q17 (fun i => (Input.reg
        (feed z) W a i).val) _ _ (fun i i_1 => q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1) (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q244 q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2 → Shape ρ.2.g) q28 _ q49 _ (fun i i_1 => q26 (q52.run (q98.run (q123.run (q179.run i)))) i_1) q242 q257 :); have q259 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C
        (ρ.2 i)) _ _ q258 :); have q388 := (fun (q260 : Reidx q179.stage) (q261 : ∀ (i : ShelfModel.Sample) (i_1 : q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q260.run i)))))))), { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run i))))) i_1), val := (cast
                                 (itransport._proof_1 (Sigma.mk (β := fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) (⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1)
                                 (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run i))))))))).C (q26 (q52.run (q98.run (q123.run
                                 (q179.run (q260.run i))))) i_1))) (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run
                                 (q260.run i))))) i_1)), q99 (q123.run (q179.run (q260.run i))) i_1⟩ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) (q124 (q179.run (q260.run i)) i_1))) (q124 (q179.run
                                 (q260.run i)) i_1) : Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run
                                 (q260.run i))))) i_1)) : GermKit.D.{1} }.type = Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run i))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run
        (q260.run i))))) i_1)) => have q262 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run i)))))))) (@Transfer.Prog.models_empty q260.stage)
        (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) :); have q263 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _
        (@Transfer.Prog.models_empty q260.stage) (@Rep.reidx _ q7 _ _ _ q187 q260)) :); have q264 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q179.run (q260.run i))))))))) q262 q263 :); have q266 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q17 _ ((Input.many (feed z) q18).val) _ (fun i => q15 (q25.run (q52.run (q98.run (q123.run (q179.run
        (q260.run i))))))) q264 (Rep.reidx (Rep.reidx q265 q179) q260) :); have q279 := (fun (q267 : NSA.Obj.El I) (q268 : Reidx q260.stage) (q269 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q260.run (q268.run i))))))))) (q270 : Rep q268.stage q267 q269) => have q271 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q7 _ q8 _ _
        (@Transfer.Prog.models_empty q268.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q187 q260) q268)) :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run
        (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q268.run i)))))))))) (@Transfer.Prog.models_empty q268.stage) q271 :); have q273 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q272 :);
        have q274 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q268.run i))))))))) (@Transfer.Prog.models_empty q268.stage) (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q268) :); have q275 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run (q123.run (q179.run (q260.run (q268.run i)))))))))).g) q274 q273 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q260.run
        (q268.run i))))))) q275 (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ q193 q260) q268) :); have q277 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q267 _ q269 q276 q270 :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q17 W q267) _ q277 :) :); have q280 := (opack_rep _ q17 (fun i => (Input.reg (feed z) W a i).val) _ _ (fun i i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run i))))) i_1) (@Rep.reidx _ q4 _ I _ (Rep.reidx
        (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q11 _ _ _ _ (@Transfer.Prog.models_empty q260.stage) q263)) q279 :);
        have q281 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Shape ρ.1.2.g) q28 _ q49 _ (fun i i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run i))))) i_1) q266 q280 :); have q282 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2) _ _ q281 :); have q386 := (fun (q283 : Reidx q260.stage) (q284 : ∀ (i : ShelfModel.Sample), ∃ (x : Finite (q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i)))))))))), q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))) = Shape.pi fun i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1) =>
        have q285 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ z.p _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))) (@Transfer.Prog.models_empty q283.stage)
        (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q187 q260) q283) :); have q286 := (Rep.reidx (Rep.reidx (Rep.reidx q265 q179) q260) q283 :); have q287 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q17 _
        (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active (feed z) a) (@Knobs.pi (Input.knobs (feed z)) I q18)) _ (fun i => q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i)))))))) q285 q286 :); have q290 := (fun (q289 : ShelfModel.Sample) => q261 (q283.run q289) :); have q291 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q7 _ q8 _ _ (@Transfer.Prog.models_empty q283.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q187 q260) q283)) :); have q292 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i =>
        Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))) (@Transfer.Prog.models_empty q283.stage) q291 :); have q293 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _
        (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))) q292 (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) :);
        have q307 := (fun (q294 : NSA.Obj.El I) (q295 : Reidx q283.stage) (q296 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q295.run i))))))))))
        (q297 : Rep q295.stage q294 q296) => have q298 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q295.run i))))))))))
        (@Transfer.Prog.models_empty q295.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) q295) :); have q299 := (Transfer.Prog.models_push _
        (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q295.run i)))))))))) (@Transfer.Prog.models_empty q295.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _
        (@Rep.reidx _ q7 _ _ _ q187 q260) q283) q295) :); have q300 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q299 :); have q301 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i =>
        Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q295.run i))))))))))) (@Transfer.Prog.models_empty q295.stage) q300 :); have q302 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q301 :); have q303 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q295.run i))))))))))).g) q298 q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q295.run i)))))))) q303
        (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ q193 q260) q283) q295) :); have q305 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q294 _ q296 q304 q297 :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q17 W q294) _ q305 :) :); have q308 := (opack_rep _ q17 (fun i => (Input.reg (feed z) W a i).val) _ _ (fun i i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1) (@Rep.reidx _ q4 _ I _
        (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) (@Transfer.Prog.rep_readType _ _ _ _ _ q292) q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Shape ρ.1.2.g) q28 _ q49 _
        (fun i i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1) q293 q308 :);
        have q368 : (∀ (q310 : NSA.Obj.El I) (q311 : Reidx q283.stage) (q312 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i)))))))))), Rep q311.stage (α := fun
          (i : ShelfModel.Sample) => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i)))))))))) q310 q312 → Rep q311.stage (α := fun (i : ShelfModel.Sample) => GermKit.D) (Transfer.Prog.read
          ((ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => GermKit.D) (fun (ρ : (ρ : (_ : PUnit.{1}) × Type 1) × ρ.2) => { type := ρ.1.2, val := ρ.2 : GermKit.D.{1} }) (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type 1) (fun (ρ : (_ : PUnit.{1}) × Type 1) => ρ.2) (Input.Ore (feed z) (Input.reg (feed z) W a q310)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type 1) q22 Transfer.Prog.empty (Input.Ore (feed z)
          (Input.reg (feed z) W a q310))) (evalSec x e q310)) Dyn (ibox._proof_1 (evalSec x e q310))) fun (i : ShelfModel.Sample) =>
          { type := (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => ρ.snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
              (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i)))) (cast (itransport._proof_1 (Sigma.mk (β := fun
              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i)))) (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))), q99
              (q123.run (q179.run (q260.run (q283.run (q311.run i))))) (q312 i)⟩ (q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i)))) (q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i)))).1.2, val := (Sigma.mk (β := fun
              (ρ : (_ : PUnit.{1}) × Type 1) => ρ.snd (β := fun (x : PUnit.{1}) => Type 1)) (Sigma.mk (β := fun (x : PUnit.{1}) => Type 1) PUnit.unit (Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
              (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i)))) (cast (itransport._proof_1 (Sigma.mk (β := fun
              (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // Eq (α := Type 1) ρ.1.2 ρ.2 }) => ρ.1.1.2) ⟨Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Type 1) => Type 1) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Type 1) PUnit.unit (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i)))) (Bundle
              (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))), q99
              (q123.run (q179.run (q260.run (q283.run (q311.run i))))) (q312 i)⟩ (q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i)))) (q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i)))).2 }) := (fun
        (q310 : NSA.Obj.El I) (q311 : Reidx q283.stage) (q312 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i)))))))))) (q313 : Rep q311.stage q310 q312) =>
        let q314 := (Input.Ore (feed z) (Input.reg (feed z) W a q310) :); have q315 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q311.run i)))))))))) (@Transfer.Prog.models_empty q311.stage) (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q187 q260) q283) q311) :); have q316 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q8) _ q315 :); have q317 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q311.run i))))))))))) (@Transfer.Prog.models_empty q311.stage) q316 :); have q318 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q311.run i)))))))))) (@Transfer.Prog.models_empty q311.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) q311) :);
        have q319 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).g) q318
        (@Transfer.Prog.rep_readType _ _ _ _ _ q317) :); have q320 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i)))))))) q319
        (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ q193 q260) q283) q311) :); have q321 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q310 _ q312 q320 q313 :);
        have q322 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q310) _ q321 :); have q323 := (@Transfer.Prog.models_push q311.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) ((Input.reg (feed z) W a q310).val) (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run (q311.run i))))))))))⟩) (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i)) q317 q322 :); have q324 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle ρ.1.2.C ρ.2) _ _ q323 :); have q325 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q314 _ (fun i => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))) (@Transfer.Prog.models_empty q311.stage) q324 :); have q326 := (itransport._proof_2 _ _
        (@evalSec._proof_1 _ _ q174 e q310) (deval x q310) :); have q329 := (fun (q327 : ShelfModel.Sample) => q99 (q123.run (q179.run (q260.run (q283.run (q311.run q327))))) (q312 q327) :); have q347 := (fun (q330 : NSA.Obj.El I)
        (q331 : Reidx q311.stage) (q332 : (i : ShelfModel.Sample) → q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i))))))))))) (q333 : Rep q331.stage q330 q332) => have q334 := (Rep.reidx
        (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ (@Rep.reidx _ q7 _ _ _ q187 q260) q283) q311) q331 :); have q335 := (Transfer.Prog.models_push _ (fun ρ => Production) q7 _ q8 _ (fun i => q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i))))))))))) (@Transfer.Prog.models_empty q331.stage) q334 :); have q336 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q8) _ q335 :);
        have q337 := (Transfer.Prog.models_push _ (fun ρ => Frame) q11 _ ((feed z).f) _ (fun i => Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i))))))))))))
        (@Transfer.Prog.models_empty q331.stage) q336 :); have q338 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) q311) q331 :);
        have q339 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i)))))))))))
        (@Transfer.Prog.models_empty q331.stage) q338 :); have q340 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q17 _ (fun i => Shape (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run (q311.run (q331.run i)))))))))))).g) q339 (@Transfer.Prog.rep_readType _ _ _ _ _ q337) :); have q341 := (Rep.reidx (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ (@Rep.reidx _ q28 _ W _ q193 q260) q283) q311) q331 :);
        have q342 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q28 _ W _ (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i))))))))) q340 q341 :);
        have q343 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q330 _ q332 q342 q333 :); have q344 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q17 W q330) _ q343 :); have q345 := (@Transfer.Prog.models_push q331.stage
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) q11 Transfer.Prog.empty (feed z).f) ((Input.reg (feed z) W a q330).val) (fun i => ⟨PUnit.unit, Production.frame (q5 (q14.run
        (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i)))))))))))⟩) (fun i => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run (q331.run i)))))))) (q332 i)) q337 q344 :);
        (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q345 :) :); have q348 := (opack_rep _ _ (fun i => Pool z (Input.reg (feed z) W a i)) _ _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run
        (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) i_1)) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx
        (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) q311) (@Transfer.tr_std q311.stage (Type 2) (Type 1)) q347 :); have q349 := (Transfer.Prog.models_push _ (fun ρ => Type 2) (GermKit.U.standard (Type 2)) _ q22 _ (fun i =>
        Type 1) q318 (@Transfer.tr_std q311.stage (Type 2) (Type 1)) :); have q350 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q81 _ q61 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run
        (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) i_1)) q349 q348 :); have q351 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) I _ q310 _ q312 q350 q313 :); have q352 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q22 q61 q310) _ q351 :); let q353 := (ieval q61 q310 :); have q354 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 1) q22 _ q353 _ (fun i => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q311.run i))))))) (q312 i))) (@Transfer.Prog.models_empty q311.stage) q352 :); let q355 := (Pool z (Input.reg (feed z) W a q310) :); have q356 := (Transfer.Prog.models_push _ (fun ρ => Type 1) q22 _ q355 _ (fun i => Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))) q354 q324 :);
        have q357 := (@Transfer.Prog.models_assumeProof q311.stage ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 = ρ.2) (q353 = q355) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) q22
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q353) q355) (@evalSec._proof_1 _ _ q174 e q310) (fun i => ⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run
        (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩) q329 q356 :); have q358 := (opack_rep _ _ (fun i => Pool z (Input.reg (feed z) W a i)) _ _
        (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) i_1))
        (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283) q311) (@Transfer.tr_std q311.stage (Type 2) (Type 1)) q347 :);
        have q359 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Type 1) (Arr I (fixed (Type 1))) _ q119 _ (fun i i_1 => Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run
        (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) i_1)) q318 q358 :); have q360 := (Rep.reidx (@Rep.reidx _ _ _ x _ (@Rep.reidx _ _ _ x _
        (@Rep.reidx _ _ _ x q124 q125 q179) q260) q283) q311 :); have q361 := (Transfer.Prog.models_push _ (fun ρ => (x : ρ.1.2) → ρ.2 x) q168 _ x _ (fun i => q124 (q179.run (q260.run (q283.run (q311.run i))))) q359 q360 :);
        have q362 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q310 _ q312 q361 q313 :); have q363 := (Transfer.Prog.rep_read _ _ _ _ _ (@deval._proof_1 I q119 x q310) _ q362 :); have q364 := (@evalSec._proof_1 _ _ q174 e q310 :);
        have q365 := (@Transfer.Prog.models_push q311.stage ({ ρ : (_ : (_ : PUnit.{1}) × Type 1) × Type 1 // ρ.1.2 = ρ.2 }) (fun ρ => ρ.1.1.2) q353 (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type 1) × Type 1) (fun ρ => ρ.1.2 = ρ.2)
        (q353 = q355) (Transfer.Prog.push ((_ : PUnit.{1}) × Type 1) (fun ρ => Type 1) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q353) q355) q364) (deval x q310) (fun i => ⟨⟨⟨PUnit.unit, Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩, Bundle
        (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩, q99 (q123.run
        (q179.run (q260.run (q283.run (q311.run i))))) (q312 i)⟩) (fun i => q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i)) q357 q363 :); have q366 := (@Transfer.Prog.models_push q311.stage ((_ : PUnit.{1}) × Type 1) (fun ρ =>
        ρ.2) q314 (Transfer.Prog.push PUnit.{1} (fun ρ => Type 1) q22 Transfer.Prog.empty q314) (evalSec x e q310) (fun i => ⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩) (fun i => cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run
        (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run
        (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run (q311.run i))))))) (q312 i))⟩, q99 (q123.run (q179.run (q260.run (q283.run (q311.run i)))))
        (q312 i)⟩, q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i)⟩) (q124 (q179.run (q260.run (q283.run (q311.run i)))) (q312 i))) q325 (Transfer.Prog.rep_read _ _ _ _ _ q326 _ q365) :); (Transfer.Prog.rep_read _ _ _ _ _
        (@ibox._proof_1 q314 (evalSec x e q310)) _ q366 :) :); have q369 := (Rep.reidx (@Rep.reidx _ q4 _ I _ (Rep.reidx (@Rep.reidx _ q4 _ I _ q100 q123) q179) q260) q283 :); have q370 := (@opack_rep q283.stage I Dyn (fun i => ibox
        (evalSec x e i)) (fun i => q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))) (fun i => GermKit.D) (fun i i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast
            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run
            (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99
            (q123.run (q179.run (q260.run (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }) q369 (@Transfer.tr_std q283.stage (Type 2) GermKit.D) q368 :);
        have q371 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → GermKit.D) (Arr I Dyn) _ q239 _ (fun i i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast
            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run
            (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99
            (q123.run (q179.run (q260.run (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }) q309 q370 :); have q372 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.1.2.g) q17 _ ((Input.many (feed z) q18).val) _ (fun i => q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))) q371 q286 :); have q375 := (@Transfer.Prog.models_assumeProof q283.stage
        (@Sigma.{2, 1} (@Sigma.{2, 2} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun
        (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun
        (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => ρ.1.2 → GermKit.D.{1}) fun
        (ρ : @Sigma.{2, 2} (@Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) fun (ρ : @Sigma.{2, 1} (@Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun
        (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) => Type) fun (ρ : @Sigma.{2, 1} (@Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) => Frame) fun (ρ : @Sigma.{0, 2} PUnit.{1} fun (ρ : PUnit.{1}) =>
        Frame) => Type) => ρ.2 → Shape (Inv.Palette.g (Frame.toPalette ρ.1.2))) => ρ.1.2 → GermKit.D.{1}) => Shape (Inv.Palette.g (Frame.toPalette ρ.1.1.1.2))) (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.2 i).type = Bundle ρ.1.1.1.1.2.C (ρ.1.1.2 i))
        (Transfer.Prog.readProp ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) × (ρ.1.1.2 → Shape ρ.2.g)) (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) q373) q374 (@box_wt (feed z) I q18 qi1
        (evalSec x e) hw hx) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))⟩, q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i))))))))⟩, fun i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1⟩, fun i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast
            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run
            (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99
            (q123.run (q179.run (q260.run (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }⟩, q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i)))))))⟩) q290 q372 :); have q377 := (@Transfer.Prog.models_assumeProof q283.stage
        ({ ρ : (ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) × (ρ.1.2 → GermKit.D)) × Shape ρ.1.1.1.2.g // ∀ (i : ρ.1.1.1.2), (ρ.1.2 i).type = Bundle ρ.1.1.1.1.2.C (ρ.1.1.2 i) }) (fun ρ =>
        ∃ (x : Finite ρ.1.1.1.1.2), ρ.1.2 = Shape.pi ρ.1.1.1.2) (Transfer.Prog.readProp ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × Shape ρ.2.g) × (ρ.1.1.2 → Shape ρ.1.2.g)) (fun ρ => ∃ (x : Finite ρ.1.1.1.2), ρ.1.2 = Shape.pi ρ.2)
        (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × Shape ρ.2.g) (fun ρ => ρ.1.1.2 → Shape ρ.1.2.g) q28 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => Shape ρ.2.g) q17 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Frame) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) (feed z).f) (Input.many (feed z) q18).val) q49)) (Transfer.Prog.assumeProof
        ((ρ : (ρ : (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) × (ρ.2 → Shape ρ.1.2.g)) × (ρ.1.2 → GermKit.D)) × Shape ρ.1.1.1.2.g) (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.2 i).type = Bundle ρ.1.1.1.1.2.C (ρ.1.1.2 i)) (Transfer.Prog.readProp
        ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → GermKit.D)) × Frame) × (ρ.1.1.2 → Shape ρ.2.g)) (fun ρ => ∀ (i : ρ.1.1.1.2), (ρ.1.1.2 i).type = Bundle ρ.1.2.C (ρ.2 i)) q373) q374 q376) (@Input.packs (feed z) I qi1 q18 hw) (fun i =>
        ⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))⟩, q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))⟩, fun i_1 =>
        q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1⟩, fun i_1 => { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run
                                                                                                   (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5
                                                                                                   (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run
                                                                                                   (q260.run (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
                                                                                                   (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99 (q123.run (q179.run (q260.run
                                                                                                   (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }⟩, q15 (q25.run (q52.run
        (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))⟩, q261 (q283.run i)⟩) q284 q375 :); have q378 := (@Transfer.Prog.models_push q283.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle
        (Production.frame ρ.1.2).C ρ.2) (Pool z (@Knobs.pi (Input.knobs (feed z)) I q18)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q17 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q7 Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El q17) (fun (a : NSA.Obj.El q17) => Input.Active (feed z) a) (@Knobs.pi (Input.knobs
        (feed z)) I q18))) (gather z (evalSec x e) hw hx) (fun i => ⟨⟨PUnit.unit, q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))⟩, q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i)))))))⟩) (fun i => packer (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))) (q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i))))))))) (fun i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1) (fun i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast
            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run
            (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99
            (q123.run (q179.run (q260.run (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }) (q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))
        (orePi._proof_1 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))⟩, q2 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i))))))))⟩, fun i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1⟩, fun i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast
            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run
            (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99
            (q123.run (q179.run (q260.run (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }⟩, q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i)))))))⟩, q261 (q283.run i)⟩, q284 i⟩) (orePi._proof_2 ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))⟩, q2 (q14.run (q25.run (q52.run
        (q98.run (q123.run (q179.run (q260.run (q283.run i))))))))⟩, fun i_1 => q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1⟩, fun i_1 =>
        { type := Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1), val := cast
            (itransport._proof_1 ⟨⟨⟨⟨PUnit.unit, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run
            (q283.run i)))))) i_1)⟩, Bundle (Production.frame (q5 (q14.run (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))))))).C (q26 (q52.run (q98.run (q123.run (q179.run (q260.run (q283.run i)))))) i_1)⟩, q99
            (q123.run (q179.run (q260.run (q283.run i)))) i_1⟩, q124 (q179.run (q260.run (q283.run i))) i_1⟩) (q124 (q179.run (q260.run (q283.run i))) i_1) }⟩, q15 (q25.run (q52.run (q98.run (q123.run (q179.run (q260.run
        (q283.run i)))))))⟩, q261 (q283.run i)⟩, q284 i⟩)) q287 (Transfer.Prog.rep_read _ _ _ _ _ q288 _ q377) :); have q379 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Cue ρ.1.1.2 ρ.2) _ _ q378 :); have q384 := (fun
        (q380 : ShelfModel.Sample) => have q381 := (q53 (q98.run (q123.run (q179.run (q260.run (q283.run q380))))) :); have q382 := (q99 (q123.run (q179.run (q260.run (q283.run q380)))) :); (q0 _ _ _ q381 q382 _ (q180 (q260.run
        (q283.run q380))) (q261 (q283.run q380)) (q284 q380) :) :); have q385 := (Transfer.finish (Cue z (gather z (evalSec x e) hw hx)) _ q379 q384 :); (Transfer.doneBase q283.stage _ q385 :) :); (Transfer.dischargeProof _ _ _ (id
        (@Input.packs (feed z) I qi1 q18 hw)) _ q282 q386 :) :); (Transfer.dischargeProof _ _ _ q181 _ q259 q388 :) :); (Transfer.dischargeProof _ _ _ cue _ q178 q389 :) :); (Transfer.discharge _ _ (ISections fun i => Pool z (Input.reg
        (feed z) W a i)) _ _ q122 q390 :) :); (Transfer.dischargeProof _ _ _ q56 _ q97 q392 :) :); (Transfer.dischargeProof _ _ _ q30 _ q51 q393 :) :); (Transfer.discharge _ _ q28 _ _ q24 q394 :) :);
        (Transfer.discharge _ _ q17 _ _ q13 q395 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q396 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q398 :)
      exact Transfer.doneClose _ _ q400); rename_i qc0; clear I qc0 W a hw x e h hx cue; intro I capture capture W pw capture x cue capture capture)
  rcases pw with ⟨_,rfl⟩
  rintro ⟨i,s⟩
  exact cue i s

lemma rc_gather (h : ∀ i, z.Feed (x i))
    (hw : Legal W) (hx : Legal x) :
    z.rc (z.gather x hw hx) = Zone.pi (fun i => z.rc (x i)) :=
  ingot (hw := by exact fun I => hw I) (hx := by exact fun I => hx I) x z.press.toMill (fun i => (h i).fine)

end Run

end OAI.NumberTheory.EllipticRank.Casting
