-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Span

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

set_option maxHeartbeats 4000000 in
lemma lineSums (k) :
    z.feed.normOre (z.lot k) = z.strings * z.view.rate (z.view.mask k) ∧
      z.feed.feeOre (z.lot k) = z.strings * z.view.cost (z.view.mask k) := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (k : P.U), Frame.normOre (Production.frame P) (Production.Panel.lot F k) = Nat.cast (Nat.card F.T) * (Production.frame P).rate
     (Catalog.Slot.key (Script.Key.mark (Script.Mark.mask (some k)))) ∧ Frame.feeOre (Production.frame P) (Production.Panel.lot F k) = Nat.cast (Nat.card F.T) * (Production.frame P).cost (Catalog.Slot.key (Script.Key.mark (Script.Mark.mask
     (some k)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q14 := Input.shapes (Playhouse.input q5 z.v)
      have q23 := thePanel._proof_3 q5 z.v
      have q24 := piPresent q5 z.v
      have q25 := thePanel._proof_6 q5 z.v
      have q33 := @Input.normOre._proof_1 (feed z) (Sock z) (lot z k)
      have q40 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
      have q41 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
      have q42 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
      let q50 := Performance.mask (view z) k
      have q51 := @instMulHy._proof_1 ℝ Real.instMul (strings z) (Performance.rate (view z) q50)
      have q52 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Voices z))
      have q64 := @Input.feeOre._proof_1 (feed z) (Sock z) (lot z k)
      have q65 := @instMulHy._proof_1 ℝ Real.instMul (strings z) (Performance.cost (view z) q50)
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5.p q2) => have q81 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q6)) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q80 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run i)))).g) (q13 : Rep q11.stage
        (String z).val q12) => have q78 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run
        (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q12 (q15.run i)) q17 (@Rep.reidx _ q14 _ _ q12 q13 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q18 :); have q77 := (fun
        (q20 : Reidx q15.stage) (q21 : (i : ShelfModel.Sample) → Production.Panel (q2 (q6.run (q11.run (q15.run (q20.run i))))) (q12 (q15.run (q20.run i)))) (q22 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q6) q11) q15) q20) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q6 (@Reidx.run
        (@Reidx.stage q1 q6) q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 i))))) (q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q6) q11) q15
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q6) q11) q15) q20 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q23) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q24) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q25) q21) =>
        have q75 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample), q21 (q26.run i) = q21 (q26.run i)) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run
        (q20.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.U) _ _ q28 :); have q73 := (fun (q30 : Reidx q26.stage) (q31 : (i : ShelfModel.Sample) → (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i))))))).U) (q32 : Rep q30.stage k q31) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 z.v).p) _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i))))))) (@Transfer.Prog.models_empty q30.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q30) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1
        ((Playhouse.showing q5 z.v).p)) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i))))))))
        (@Transfer.Prog.models_empty q30.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i)))))))
        (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q30) :); have q38 := (Rep.reidx (@Rep.reidx _ q14 _ _ _
        (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q15) q20) q26) q30 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q26.run
        (q30.run i))))) q37 q38 :); have q43 := (Rep.reidx (@Rep.reidx _ _ _ _ q21 q22 q26) q30 :); have q44 := (@Transfer.Prog.models_push.{2, 1} q30.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) (Playhouse.wire q5 z.v z.r).val)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q40) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
        (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) =>
        Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2))
        (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN
        (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
        Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
        (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun
        (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q41) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q42) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i))))))⟩, q12 (q15.run (q20.run (q26.run (q30.run i))))⟩) (fun i => q21 (q26.run (q30.run i))) q39
        (Rep.reidx (@Rep.reidx _ _ _ _ q21 q22 q26) q30) :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _
        ((Sock z).val) _ (fun i => Production.Panel.Sock (q21 (q26.run (q30.run i)))) q36 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.U) (Playhouse.Tickets q5) _ k _ q31 q44 q32 :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z k) _ q47 :); have q49 := (@Transfer.Prog.models_push q30.stage ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Bundle ρ.1.2.C ρ.2) (Input.Ore (feed z) (Sock z))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) (Sock z).val) (lot z k) (fun i =>
        ⟨⟨PUnit.unit, Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i)))))))⟩, Production.Panel.Sock (q21 (q26.run (q30.run i)))⟩) (fun i => Production.Panel.lot (q21 (q26.run (q30.run i))) (q31 i)) q46 q48 :);
        have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Voices z) _ (fun i => (q21 (q26.run (q30.run i))).T) (@Transfer.Prog.models_empty q30.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q39 q43)) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Voices z)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Voices z)) _
        (fun i => Nat.card (q21 (q26.run (q30.run i))).T) (@Transfer.Prog.models_empty q30.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (strings z) _ (fun i => Nat.cast (Nat.card (q21 (q26.run
        (q30.run i))).T)) (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q55) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((view z).p) _ (fun i => q2 (q6.run (q11.run (q15.run
        (q20.run (q26.run (q30.run i))))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q30) :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.U) (Performance.U (view z)) _ k _ q31 q57 q32 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.mask._proof_1 (view z) k) _ q58 :);
        have q60 := (@Transfer.Prog.models_push q30.stage ((_ : PUnit.{1}) × Production) (fun ρ => Script.Mark (Program.script ρ.2.toProgram)) (Performance.Mark (view z)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty (view z).p) q50 (fun i => ⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i))))))⟩) (fun i => Script.Mark.mask (some (q31 i))) q57 q59 :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.rate._proof_1 (view z) q50) _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Performance.rate (view z) q50) _ (fun i => (Production.frame (q2
        (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i)))))))).rate (Catalog.Slot.key (Script.Key.mark (Script.Mark.mask (some (q31 i)))))) q56 q61 :); have q63 := (Transfer.tr_eq _ _ (Input.normOre (feed z) (lot z k)) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q49) (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q62) :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Performance.cost._proof_1 (view z) q50) _ q60 :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ (Performance.cost (view z) q50) _ (fun i => (Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run i)))))))).cost (Catalog.Slot.key (Script.Key.mark (Script.Mark.mask (some
        (q31 i)))))) q56 q66 :); have q68 := (Transfer.tr_eq _ _ (Input.feeOre (feed z) (lot z k)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q64 _ q49) (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q67) :); have q71 := (fun
        (q69 : ShelfModel.Sample) => q0 (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q30.run q69))))))) (q12 (q15.run (q20.run (q26.run (q30.run q69))))) (q21 (q26.run (q30.run q69))) (q31 q69) :); have q72 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ q63 q68) q71 :); (Transfer.doneBase q30.stage _ q72 :) :); (Transfer.discharge _ _ (Playhouse.Tickets q5) _ _ q29 q73 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q75 :) :); (Transfer.discharge _ _ _ _ _ q19 q77 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q14 _ _ _ q12 q12 q13 q13) q78 :) :);
        (Transfer.discharge _ _ q14 _ _ q10 q80 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q83 :)
      exact Transfer.doneClose _ _ q85); clear k; intro P S F k)
  let := Fintype.ofFinite F.T
  simp [Frame.normOre,Frame.feeOre,Production.Panel.lot,SlotList.total, SlotList.ofFamily,
    SlotList.wrap, Nat.card_eq_fintype_card]
  exact ⟨.inl rfl,.inl rfl⟩

variable {f : Advert z.toPlayhouse} {k : z.Ticket} {e fee : ℝˢ}

lemma mul_strings {a b : ℝˢ} (h : a ≤ₐ[z.G.v] b) :
    z.strings * a ≤ₐ[z.G.v] z.strings * b := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := strings z
   let q3 := q2 * a - q2 * b
   let q4 := max q3 0
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Tropic.Op.sub q6 q4 (Tropic.Step.zero q6)
   let q8 := q2 * (a - b)
   let q9 := a - b
   let q10 := Tropic.Step.one q6
   let q11 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => Tropic.Step.zero q6) (Tropic.fork q6 2 (fun h => q4) fun h => q3)) (Tropic.fork q6 5
                                      (Tropic.fork q6 4 (fun h => q2 * b) fun h => q2 * a) (Tropic.fork q6 6 (fun h => Tropic.Op.sub q6 q4 q3) fun h => Tropic.Op.mul q6 a q2))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8
     (fun h => Tropic.Op.mul q6 b q2) fun h => q8) (Tropic.fork q6 10 (fun h => Tropic.Op.mul q6 q9 q2) fun h => Tropic.Op.sub q6 q10 q2)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q2) fun h => q10) (Tropic.fork q6 14 (fun h =>
     Tropic.Op.sub q6 (max q9 0) q9) (Tropic.fork q6 15 (fun h => q9) fun h => max q9 0)))) }
   have q12 := Tropic.spot_intro q6 q11 1 (Tropic.Step.zero q6) 23 rfl rfl
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q11 0 q7 23 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro q6 q11 2 q4 23 rfl rfl) (Tropic.Op.subRow q6 q4 (Tropic.Step.zero q6))
   have q14 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q13)
   let q16 := Tropic.Step.two q6
   have q17 := Tropic.spot_intro q6 q11 16 (max q9 0) 23 rfl rfl
   have q19 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 14 _ 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 15 q9 23 rfl rfl) _ _ q17 (@Tropic.Op.subRow q6 _ q9)))
   have q20 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q6 q11 14 _ 23 rfl rfl) (Tropic.Op.maxX q6 q9 (Tropic.Step.zero q6))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q3 _ (@Tropic.spot_intro q6 q11 3 q3 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 4 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 5 _ 23 rfl rfl)
     (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzPlus q6 q11 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 6 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q6 q11 3 q3 23 rfl rfl) q4 _ (Tropic.spot_intro q6 q11 2 q4 23 rfl rfl)
     (@Tropic.Op.subRow q6 q4 q3)) _ (Tropic.Lin.rzNeg _ _ _ q13))
   have q25 := Tropic.spot_intro q6 q11 7 (Tropic.Op.mul q6 a q2) 23 rfl rfl
   have q26 := Tropic.Expand.root q6 q2 a (q2 * a) (Tropic.Op.mul q6 a q2) rfl (Tropic.Expand.insComm q6 q2 a)
   have q27 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q6 q11 5 (q2 * a) 23 rfl rfl) _ _ q25 q26
   have q28 := Tropic.spot_intro q6 q11 8 (Tropic.Op.mul q6 b q2) 23 rfl rfl
   have q29 := Tropic.Expand.root q6 q2 b (q2 * b) (Tropic.Op.mul q6 b q2) rfl (Tropic.Expand.insComm q6 q2 b)
   have q30 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro q6 q11 4 (q2 * b) 23 rfl rfl) _ _ q28 q29
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req q6 q11 q8 _ (@Tropic.spot_intro q6 q11 9 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 10 _ 23 rfl rfl) (@Tropic.Expand.root q6 q2 q9 q8 _ rfl (@Tropic.Expand.insComm q6 q2 q9))) _
     (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 10 _ 23 rfl rfl) _ _ q28 _ _ q25 (@Tropic.Expand.sub q6 a b q9 q2 _ _ (@Tropic.Op.subRow q6 a b) rfl rfl))
   have q33 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32)
   have q34 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
   have q35 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q12 (Tropic.Step.of_zero _ _ false q34)
   have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q33) (Tropic.Pack.spot (Nat.pow 23 1)) q35
   have q40 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (G z)) q10 (max q9 0)) (@Iff.refl _) h
   have q56 := Tropic.spot_intro q6 q11 11 (Tropic.Op.sub q6 q10 q2) 23 rfl rfl
   have q57 := @Iff.mp (1 ≤ q2) (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 q2)) (Tropic.Op.leSub q6 q10 q2) (@And.left _ _ (@strings_spec z))
   have q61 := fun (q54 : ¬Tropic.Promo q6 true q10 q2) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q11 12 q2 23 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 12))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q56 q57) :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q11 _ q10 _ (@Tropic.Lin.radd q6 q11 _ _
     (@Tropic.spot_intro q6 q11 11 _ 23 rfl rfl) q2 _ (@Tropic.spot_intro q6 q11 12 q2 23 rfl rfl) q10 _ (Tropic.spot_intro q6 q11 13 q10 23 rfl rfl) (@Tropic.Op.subRow q6 q10 q2))) _ q58 :);
     (Tropic.Lin.finish q6 q11 true q10 true (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.spot_intro q6 q11 13 q10 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
        (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) q59 0
        (@Tropic.checked q6 q11 _ 23 rfl rfl) (Tropic.Step.pos_one q6) :)
   have q63 := fun (q53 : ¬Tropic.Good q6 true false q2) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q61) (Tropic.Step.sign_cover _ _ q53)
   have q74 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q11 13 q10 23 rfl rfl)
   have q75 := Tropic.Mag.ofUnit _ _ (Scale.v (G z)) _ (Tropic.Mag.negUnit _ _ _ q74)
   have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
   have q78 := Tropic.Step.cmp_link _ q16 _ _ q77 (Tropic.Step.cmp_z _ _ _ _ q40)
   have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 12 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q11 13 q10 23 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) q78 (Tropic.Mag.rootMark q6 (Scale.v (G z)))
   have q89 := fun (q1 : ¬AlmostLE (Scale.v (G z)) (q2 * a) (q2 * b)) => have q39 := (fun (q38 : ¬Tropic.Cmp q6 (Scale.v (G z)) q10 q4) => q1 (@Iff.mpr _ _ (@Iff.refl _) q38) :); have q41 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q39) (Tropic.Step.cmp_z _ _ _ _ q40) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q11 13 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q11 2 q4 23 rfl rfl) (Classical.byContradiction q39)
     (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.rootMark q6 (Scale.v (G z))) :); have q80 := (Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q76 _ q79) :); have q85 := (fun (q15 : Tropic.Cmp q6 q16 q4 q7) => have q43 := (fun
     (q37 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q4 q3)) => have q42 := (Tropic.Op.maxComp q6 q3 (Tropic.Step.zero q6) q37 :); (Tropic.Step.cmp_link _ _ _ _ q15 q41 q42 :) :); have q44 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q6 q11 6 _ 23 rfl rfl) q44 :); have q50 := (fun (q48 : Tropic.Good q6 true true q7) => have q49 := (Tropic.Step.sign_zero _ q7
     (Tropic.Op.maxY q6 q3 (Tropic.Step.zero q6)) q48 :); (Tropic.Step.cmp_link _ _ _ _ q15 q41 q49 :) :); have q52 := (fun (q23 : ¬Tropic.Promo q6 true q7 q8) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q11 9 q8 23 rfl rfl) q23 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q46 :);
     (Tropic.Lin.finish q6 q11 true q7 true (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro q6 q11 0 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6))
     (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q47) 0 (@Tropic.checked q6 q11 _ 23 rfl rfl) q50 :) :); have q66 := (fun (q22 : Tropic.Good q6 true true q9) =>
     have q64 := (Tropic.Step.prod_sign q6 q2 q9 q8 rfl false true (Classical.byContradiction q63) q22 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52) q64 :) :); have q68 := (fun (q18 : ¬Tropic.Promo q6 true q9
     (max q9 0)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q18) (Tropic.Pack.spot (Nat.pow 23 14)) q20 :); (Tropic.Lin.finish q6 q11 true q9 true
     (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.spot_intro q6 q11 15 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.spot (Nat.pow 23 14)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q21) 0
     (@Tropic.checked q6 q11 _ 23 rfl rfl) q66 :) :); have q69 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68) :); have q71 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q73 := (fun
     (q70 : Tropic.Good q6 false false q9) => Tropic.Step.cmp_link _ q16 _ _ q71 (Tropic.Step.cmp_link _ _ _ _ q15 q41) (Tropic.Step.prod_right q6 q2 q9 q8 rfl q70) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q11 2 q4 23 rfl rfl) _ _ (Tropic.spot_intro q6 q11 0 q7 23 rfl rfl) q15 q41 (Tropic.Mag.twoMark q6 (Scale.v (G z))) :); have q82 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q11 _ _
     (@Tropic.Mag.ofMul q6 q11 q2 _ (Tropic.spot_intro q6 q11 12 q2 23 rfl rfl) q9 _ (Tropic.spot_intro q6 q11 15 q9 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q11 9 q8 23 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q16 q7 q8 q71
     (Tropic.Step.cmp_link _ _ _ _ q15 q41)))) _ q81 :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.plus q6 q11 _ _ (@Tropic.Mag.weak q6 q11 _ q16 q7 _ (Tropic.spot_intro q6 q11 0 q7 23 rfl rfl) q8 _
     (Tropic.spot_intro q6 q11 9 q8 23 rfl rfl) q71 (Tropic.Step.cmp_link _ _ _ _ q15 q41) (Tropic.Mag.twoMark q6 (Scale.v (G z)))) _ (@Tropic.Mag.weak q6 q11 _ q16 q9 _ (Tropic.spot_intro q6 q11 15 q9 23 rfl rfl) _ _ q17 q69 q73
     (Tropic.Mag.twoMark q6 (Scale.v (G z))))) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q11 13 q10 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) (Tropic.Step.cmp_link _ q16 _ _ q69 q73) _
     (Tropic.Mag.plus _ _ _ _ q80 _ q83) (@Tropic.checked q6 q11 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q84 :) :); have q86 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 0 q7 23 rfl rfl) q85 :);
     have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Lin.ofGood _ _ false q4 false _ _ q12 rfl) (Tropic.Pack.spot (Nat.pow 23 0)) q86 :);
     (Tropic.Lin.finish q6 q11 false q4 false (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
        (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q14 _ q87) 0
        (@Tropic.checked q6 q11 _ 23 rfl rfl) q41 :)
   exact Classical.byContradiction q89)

lemma le_dim_cable (keeps : f.Keeps z.v k e fee) (m : z.G.Mod e) :
    z.base.unit * z.G.res e ≤ (z.cable k).dim := by
  have l : z.strings * z.view.rate (z.view.mask k) =ₐ[z.G.v] (z.cable k).dim.val := by
    rw [← (z.lineSums k).1]; exact z.press.dim_ingot (z.lot_fine _)
  rw [z.unit,←Scale.res_mul z.strings_spec.2.2 m]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (base z).G
   let q3 := strings z * e
   let q4 := Scale.res (G z) q3
   let q5 := Zone.dim (cable z k)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q2
   let q10 := Tropic.Step.one q8
   let q12 := q3 - Scale.R.val (Scale.res q2 q3)
   let q14 := Scale.R.val q4
   let q15 := Scale.R.val q5
   let q16 := Tropic.Op.sub q8 q14 q15
   let q17 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q3) fun h => e)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => strings z) fun h => q12)
                                      (Tropic.fork q8 5 (fun h => q16) fun h => q15))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => q14) (Tropic.fork q8 8 (fun h => strings z * Performance.rate (view z) (Performance.mask (view z) k) - q15)
     fun h => strings z * Performance.rate (view z) (Performance.mask (view z) k))) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q3 - strings z * Performance.rate (Playhouse.showing z.toPlayhouse z.v) (Performance.mask
     (Playhouse.showing z.toPlayhouse z.v) k)) fun h => Tropic.Op.sub q8 (max (q3 - strings z * Performance.rate (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k)) 0)
     (q3 - strings z * Performance.rate (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k))) (Tropic.fork q8 12 (fun h => max (q3 - strings z * Performance.rate
     (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k)) 0) fun h => Tropic.Op.sub q8 q10 (strings z)))) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 5 q16 21 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q15 21 rfl rfl) _ _ (Tropic.spot_intro q8 q17 7 q14 21 rfl rfl) (Tropic.Op.subRow q8 q14 q15)
   have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q17 8 _ 21 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q15 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 9 _ 21 rfl rfl) (@Tropic.Op.subRow q8 _ q15)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 11 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 12 _ 21 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q12 _ (@Tropic.spot_intro q8 q17 4 q12 21 rfl rfl) q14 _ (Tropic.spot_intro q8 q17 7 q14 21 rfl rfl) q3 _ (@Tropic.spot_intro q8 q17 1 q3 21 rfl rfl)
     (@Tropic.Op.subRow q8 q3 q14)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 9 _ 21 rfl rfl) q3 _ (@Tropic.spot_intro q8 q17 1 q3 21 rfl rfl)
     (@Tropic.Op.subRow q8 q3 _)) _ q21
   have q23 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
   let q28 := Tropic.Step.two q8
   let q39 := Q 300000000
   have q41 := fun (q38 : Tropic.Good q8 false false q39) => @Iff.mp (0 < q39) (¬Tropic.Good q8 true true q39) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q39) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q39 true q38)
   have q42 := Tropic.Step.cmp_link q8 (Scale.v (base z).r) q39 q10 (@And.right _ _ (@QS_cmp _)) q41
   have q54 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q8 q17 11 _ 21 rfl rfl) (@Tropic.Op.maxX q8 _ _)
   have q67 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl)
   have q68 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q67)
   have q73 := Tropic.spot_intro q8 q17 3 (strings z) 21 rfl rfl
   have q75 := Tropic.spot_intro q8 q17 13 (Tropic.Op.sub q8 q10 (strings z)) 21 rfl rfl
   have q76 := @Iff.mp (1 ≤ strings z) (Tropic.Good q8 true true (Tropic.Op.sub q8 q10 (strings z))) (Tropic.Op.leSub q8 q10 (strings z)) (@And.left _ _ (@strings_spec z))
   have q80 := fun (q74 : ¬Tropic.Promo q8 true q10 (strings z)) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q73 q74) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 13))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q75 q76) :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q17 _ q10 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 13 _ 21 rfl rfl) _ _ q73 q10 _
     (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ q77 :); (Tropic.Lin.finish q8 q17 true q10 true (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 21 13))))) q78 0 (@Tropic.checked q8 q17 _ 21 rfl rfl) (Tropic.Step.pos_one q8) :)
   have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
   have q82 := Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q28 _ _ q81 q42) (Tropic.Mag.rootMark q8 q9)
   have q86 := fun (q1 : ¬q4 ≤ q5) => have q27 := (fun (q25 : Tropic.Good q8 false false q16) => have q26 := (@Iff.mpr _ (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q14 q15) (Tropic.Step.of_zero _ _ true q25) :); (q1 (Iff.mpr
     (@RTrop.le q2 q4 q5) q26) :) :); have q34 := (fun (q31 : q14 = q15) => have q32 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q15) q31) :); have q33 := (@Iff.mpr _ (Tropic.Good q8 true true q16)
     (Tropic.Op.leSub q8 q14 q15) q32 :); (q1 (Iff.mpr (@RTrop.le q2 q4 q5) q33) :) :); have q35 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q4 q5) (Iff.mpr (@Iff.refl _) q34) :); have q37 := (fun (q30 : ¬Tropic.Cmp q8 q9 q10 q16) =>
     @Iff.mp _ (¬¬Grow q9 1 (q14 - q15)) (@Iff.refl _) q35 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q16 21 rfl rfl)
     (Classical.byContradiction q37) q42 (Tropic.Mag.rootMark q8 q9) :); have q46 := (fun (q24 : Tropic.Promo q8 true q16 (strings z * Performance.rate (view z) (Performance.mask (view z) k) - q15)) =>
     have q29 := (Tropic.Step.cmp_link _ q28 _ _ (@Tropic.Step.promo_cmp q8 q16 _ _ q24) q27 :); have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q8 q17 q9 q28 q16 _ (Tropic.spot_intro q8 q17 5 q16 21 rfl rfl) _ _
     (@Tropic.spot_intro q8 q17 8 _ 21 rfl rfl) (@Tropic.Step.promo_cmp q8 q16 _ _ q24) q27 (@Tropic.Mag.twoMark q8 q9)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 8 _ 21 rfl rfl) _ _
     (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q29 _ q44 (@Tropic.checked q8 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :); have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q8 q17 8 _ 21 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q47 :); have q51 := (fun (q49 : Tropic.Promo q8 true q16 (max
     (q3 - strings z * Performance.rate (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k)) 0)) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 12 _ 21 rfl rfl) _ _
     (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@mul_strings z e _ (@Advert.Keeps.rate _ f _ k e fee keeps))) (@Tropic.Step.cmp_link q8 q28 q16 _ (@Tropic.Step.promo_cmp q8 q16 _ _ q49) q27) _
     (@Tropic.Mag.plus q8 q17 q9 _ q43 _ (@Tropic.Mag.weak q8 q17 q9 q28 q16 _ (Tropic.spot_intro q8 q17 5 q16 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 12 _ 21 rfl rfl) (@Tropic.Step.promo_cmp q8 q16 _ _ q49) q27
     (@Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :); have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 12 _ 21 rfl rfl) q51 :); have q59 := (fun
     (q57 : Tropic.Good q8 true true q16) => q1 (@Iff.mpr _ _ (@RTrop.le q2 q4 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q14 q15) q57)) :); have q61 := (fun (q13 : ¬Tropic.Promo q8 false q16 q12) =>
     have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q17 4 q12 21 rfl rfl) q13 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q54 (Tropic.Pack.spot (Nat.pow 21 4)) q53 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q52 _ q55 :); (Tropic.Lin.finish q8 q17 true q16 true (Tropic.Pack.spot (Nat.pow 21 5)) (@Tropic.spot_intro q8 _ 5 q16 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
     (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
     (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q56) 0 (@Tropic.checked q8 q17 _ 21 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :); have q64 := (fun
     (q11 : ¬Tropic.Cmp q8 q9 q10 q12) => have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 0 q10 21 rfl rfl) q11 (Tropic.Step.cmp_link _ q28 _ _ q62 q27) _
     (@Tropic.Mag.plus q8 q17 q9 _ q43 _ (@Tropic.Mag.weak q8 q17 q9 q28 q16 _ (Tropic.spot_intro q8 q17 5 q16 21 rfl rfl) q12 _ (Tropic.spot_intro q8 q17 4 q12 21 rfl rfl) q62 q27 (@Tropic.Mag.twoMark q8 q9)))
     (@Tropic.checked q8 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q66 := (fun (q6 : Tropic.Cmp q8 q9 q3 q10) => @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2 q3) q6)
     (Classical.byContradiction q64) :); have q71 := (fun (q69 : Tropic.Good q8 false false e) => have q70 := (Tropic.Step.prod_right q8 (strings z) e q3 rfl q69 :); (Tropic.Step.cmp_z _ _ _ _ q66 q70 :) :);
     have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 2 e 21 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q10 21 rfl rfl) m q71 (Tropic.Mag.rootMark q8 q9) :); have q83 := (Tropic.Mag.plus _ _ _ _ q82 _
     (@Tropic.Mag.ofUnit q8 q17 q9 _ (@Tropic.Mag.ofMul q8 q17 _ _ q73 e _ (Tropic.spot_intro q8 q17 2 e 21 rfl rfl) q3 _ (@Tropic.spot_intro q8 q17 1 q3 21 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q9 q3 q10 q66))) :);
     have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q68 _ q72) _ q83 :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 21 rfl rfl) q66 q42 _ q84
     (@Tropic.checked q8 q17 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
   exact Classical.byContradiction q86)

lemma fee_cable (keeps : f.Keeps z.v k e fee) (m : z.G.Mod fee) :
    z.base.height (z.cable k) ≤ z.base.unit * z.G.res fee := by
  have l : (z.base.height (z.cable k)).val ≤ₐ[z.G.v] z.strings * z.view.cost (z.view.mask k) := by
    rw [← (z.lineSums k).2]; exact z.press.ht_ingot (z.lot_fine _)
  rw [z.unit,←Scale.res_mul z.strings_spec.2.2 m]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (base z).G
   let q3 := Chassis.height (base z) (cable z k)
   let q4 := strings z * fee
   let q5 := Scale.res (G z) q4
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Scale.v q2
   let q10 := Tropic.Step.one q8
   let q12 := q4 - Scale.R.val (Scale.res q2 q4)
   let q14 := Scale.R.val q3
   let q15 := Scale.R.val q5
   let q16 := Tropic.Op.sub q8 q14 q15
   let q17 : (Tropic.Basis q8) := { base := 25, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q4) (Tropic.fork q8 2 (fun h => fee) fun h => strings z)) (Tropic.fork q8 5
                                      (Tropic.fork q8 4 (fun h => q12) fun h => q16) (Tropic.fork q8 6 (fun h => q15) fun h => q14))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q14 - strings z * Performance.cost
     (view z) (Performance.mask (view z) k)) fun h => strings z * Performance.cost (view z) (Performance.mask (view z) k)) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 (max (q14 - strings z * Performance.cost (view z) (Performance.mask
     (view z) k)) 0) (q14 - strings z * Performance.cost (view z) (Performance.mask (view z) k))) fun h => max (q14 - strings z * Performance.cost (view z) (Performance.mask (view z) k)) 0)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h =>
     strings z * Performance.cost (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k) - q4) fun h => Tropic.Op.sub q8 (max (strings z * Performance.cost (Playhouse.showing z.toPlayhouse z.v)
     (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k) - q4) 0) (strings z * Performance.cost (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k) - q4)) (Tropic.fork q8 14 (fun h => max
     (strings z * Performance.cost (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k) - q4) 0) fun h => Tropic.Op.sub q8 q10 (strings z)))) }
   have q18 := Tropic.spot_intro q8 q17 8 (q14 - strings z * Performance.cost (view z) (Performance.mask (view z) k)) 25 rfl rfl
   have q19 := Tropic.spot_intro q8 q17 9 (strings z * Performance.cost (view z) (Performance.mask (view z) k)) 25 rfl rfl
   have q20 := Tropic.Op.subRow q8 q14 (strings z * Performance.cost (view z) (Performance.mask (view z) k))
   have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro q8 q17 7 q14 25 rfl rfl) q20
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 10 _ 25 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q8 q17 11 _ 25 rfl rfl) (@Tropic.Op.subRow q8 _ _))
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ q16 _ (@Tropic.spot_intro q8 _ 5 q16 25 rfl rfl) q15 _ (@Tropic.spot_intro q8 _ 6 q15 25 rfl rfl) q14 _ (@Tropic.spot_intro q8 _ 7 q14 25 rfl rfl)
     (@Tropic.Op.subRow q8 q14 q15))) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q17 4 q12 25 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q4 25 rfl rfl) (Tropic.Op.subRow q8 q4 q15)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 12 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 14 _ 25 rfl rfl)
     (@Tropic.Op.subRow q8 _ _))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 12 _ 25 rfl rfl) q4 _ (@Tropic.spot_intro q8 q17 1 q4 25 rfl rfl) _ _ q19 (@Tropic.Op.subRow q8 _ q4)) _ q25
   have q27 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
   let q32 := Tropic.Step.two q8
   let q43 := Q 300000000
   have q45 := fun (q42 : Tropic.Good q8 false false q43) => @Iff.mp (0 < q43) (¬Tropic.Good q8 true true q43) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q43) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q43 true q42)
   have q46 := Tropic.Step.cmp_link q8 (Scale.v (base z).r) q43 q10 (@And.right _ _ (@QS_cmp _)) q45
   have q52 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q8 q17 10 _ 25 rfl rfl) (@Tropic.Op.maxX q8 _ _)
   have q59 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q8 q17 13 _ 25 rfl rfl) (@Tropic.Op.maxX q8 _ _)
   have q73 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl)
   have q74 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q73)
   have q79 := Tropic.spot_intro q8 q17 3 (strings z) 25 rfl rfl
   have q81 := Tropic.spot_intro q8 q17 15 (Tropic.Op.sub q8 q10 (strings z)) 25 rfl rfl
   have q82 := @Iff.mp (1 ≤ strings z) (Tropic.Good q8 true true (Tropic.Op.sub q8 q10 (strings z))) (Tropic.Op.leSub q8 q10 (strings z)) (@And.left _ _ (@strings_spec z))
   have q86 := fun (q80 : ¬Tropic.Promo q8 true q10 (strings z)) => have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q79 q80) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 15))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q81 q82) :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q17 _ q10 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 15 _ 25 rfl rfl) _ _ q79 q10 _
     (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) (@Tropic.Op.subRow q8 q10 _))) _ q83 :); (Tropic.Lin.finish q8 q17 true q10 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 25 15))))) q84 0 (@Tropic.checked q8 q17 _ 25 rfl rfl) (Tropic.Step.pos_one q8) :)
   have q87 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
   have q88 := Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q32 _ _ q87 q46) (Tropic.Mag.rootMark q8 q9)
   have q92 := fun (q1 : ¬q3 ≤ q5) => have q31 := (fun (q29 : Tropic.Good q8 false false q16) => have q30 := (@Iff.mpr _ (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q14 q15) (Tropic.Step.of_zero _ _ true q29) :); (q1 (Iff.mpr
     (@RTrop.le q2 q3 q5) q30) :) :); have q38 := (fun (q35 : q14 = q15) => have q36 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q15) q35) :); have q37 := (@Iff.mpr _ (Tropic.Good q8 true true q16)
     (Tropic.Op.leSub q8 q14 q15) q36 :); (q1 (Iff.mpr (@RTrop.le q2 q3 q5) q37) :) :); have q39 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q3 q5) (Iff.mpr (@Iff.refl _) q38) :); have q41 := (fun (q34 : ¬Tropic.Cmp q8 q9 q10 q16) =>
     @Iff.mp _ (¬¬Grow q9 1 (q14 - q15)) (@Iff.refl _) q39 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) _ _ (Tropic.spot_intro q8 q17 5 q16 25 rfl rfl)
     (Classical.byContradiction q41) q46 (Tropic.Mag.rootMark q8 q9) :); have q50 := (fun (q28 : Tropic.Promo q8 true q16 (max (q14 - strings z * Performance.cost (view z) (Performance.mask (view z) k)) 0)) =>
     have q33 := (Tropic.Step.cmp_link _ q32 _ _ (@Tropic.Step.promo_cmp q8 q16 _ _ q28) q31 :); have q48 := (Tropic.Mag.plus _ _ _ _ q47 _ (@Tropic.Mag.weak q8 q17 q9 q32 q16 _ (Tropic.spot_intro q8 q17 5 q16 25 rfl rfl) _ _
     (@Tropic.spot_intro q8 q17 11 _ 25 rfl rfl) (@Tropic.Step.promo_cmp q8 q16 _ _ q28) q31 (@Tropic.Mag.twoMark q8 q9)) :); have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 11 _ 25 rfl rfl) _ _
     (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q33 _ q48 (@Tropic.checked q8 q17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q8 q17 11 _ 25 rfl rfl) q50 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q51 (Tropic.Pack.spot (Nat.pow 25 10)) q52 :); have q56 := (fun
     (q54 : Tropic.Promo q8 true q16 (max (strings z * Performance.cost (Playhouse.showing z.toPlayhouse z.v) (Performance.mask (Playhouse.showing z.toPlayhouse z.v) k) - q4) 0)) => have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q8 q17 14 _ 25 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@mul_strings z _ fee (@Advert.Keeps.cost _ f _ k e fee keeps))) (@Tropic.Step.cmp_link q8 q32 q16 _
     (@Tropic.Step.promo_cmp q8 q16 _ _ q54) q31) _ (@Tropic.Mag.plus q8 q17 q9 _ q47 _ (@Tropic.Mag.weak q8 q17 q9 q32 q16 _ (Tropic.spot_intro q8 q17 5 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 14 _ 25 rfl rfl)
     (@Tropic.Step.promo_cmp q8 q16 _ _ q54) q31 (@Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 q17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q8 q17 14 _ 25 rfl rfl) q56 :); have q65 := (fun (q63 : Tropic.Good q8 true true q16) => q1 (@Iff.mpr _ _ (@RTrop.le q2 q3 q5) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q14 q15) q63)) :); have q67 := (fun
     (q13 : ¬Tropic.Promo q8 true q16 q12) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q17 4 q12 25 rfl rfl) q13 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 13)) q59 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 4))) q58 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) q57 _ q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q27 _ q53) _ q61 :);
     (Tropic.Lin.finish q8 q17 true q16 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro q8 _ 5 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) q62 0 (@Tropic.checked q8 q17 _ 25 rfl rfl) q65 :) :);
     have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :); have q70 := (fun (q11 : ¬Tropic.Cmp q8 q9 q10 q12) => have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 4 q12 25 rfl rfl) _ _
     (@Tropic.spot_intro q8 _ 0 q10 25 rfl rfl) q11 (Tropic.Step.cmp_link _ q32 _ _ q68 q31) _ (@Tropic.Mag.plus q8 q17 q9 _ q47 _ (@Tropic.Mag.weak q8 q17 q9 q32 q16 _ (Tropic.spot_intro q8 q17 5 q16 25 rfl rfl) q12 _
     (Tropic.spot_intro q8 q17 4 q12 25 rfl rfl) q68 q31 (@Tropic.Mag.twoMark q8 q9))) (@Tropic.checked q8 q17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :) :); have q72 := (fun (q6 : Tropic.Cmp q8 q9 q4 q10) => @Iff.mp _
     (¬Tropic.Cmp q8 q9 q10 q12) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q2 q4) q6) (Classical.byContradiction q70) :); have q77 := (fun (q75 : Tropic.Good q8 false false fee) => have q76 := (Tropic.Step.prod_right q8
     (strings z) fee q4 rfl q75 :); (Tropic.Step.cmp_z _ _ _ _ q72 q76 :) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 2 fee 25 rfl rfl) _ _ (Tropic.spot_intro q8 q17 0 q10 25 rfl rfl) m q77
     (Tropic.Mag.rootMark q8 q9) :); have q89 := (Tropic.Mag.plus _ _ _ _ q88 _ (@Tropic.Mag.ofUnit q8 q17 q9 _ (@Tropic.Mag.ofMul q8 q17 _ _ q79 fee _ (Tropic.spot_intro q8 q17 2 fee 25 rfl rfl) q4 _
     (Tropic.spot_intro q8 q17 1 q4 25 rfl rfl) rfl (@Tropic.Step.cmp_z q8 q9 q4 q10 q72))) :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q78) _ q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 25 rfl rfl) q72 q46 _ q90 (@Tropic.checked q8 q17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
   exact Classical.byContradiction q92)

lemma size_mod {x} (h : z.Size x) : z.G.Mod x := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.one q4
   have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 300000000) (Q 400000000) q5) (@Iff.refl _) (Q_gap q2)
   have q7 := Tropic.Step.cmp_link q4 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
   let q8 := Ej 0
   let q9 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) q8) (Scale.v (G z))) (Scale.v StageSize.R)
   have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q9)
   have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
   let q12 := Tropic.Step.cost q4 (Scale.v (EjS 17))
   let q13 := Q 510000000
   let q14 := (Playhouse.high z.toPlayhouse).bar
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17)) fun h => q13)) (Tropic.fork q4 5
                                      (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => q8) (Tropic.fork q4 6 (fun h => Ej 17) (Tropic.fork q4 7 (fun h => x) fun h => q14)))) (Tropic.fork q4 12 (Tropic.fork q4 10
     (Tropic.fork q4 9 (fun h => Playhouse.bar z.toPlayhouse ^ 2) fun h => Tropic.Step.cost q4 (Scale.v StageSize.R)) (Tropic.fork q4 11 (fun h => Scale.v StageSize.R) fun h => Scale.v (Playhouse.high z.toPlayhouse).h)) (Tropic.fork q4 14
     (Tropic.fork q4 13 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17))) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 q8 q13) (Tropic.fork q4 16 (fun h => Tropic.Op.sub q4 q14 (Scale.v StageSize.R)) fun h => Tropic.Op.sub q4 x
     (Playhouse.bar z.toPlayhouse ^ 2))))) }
   have q17 := Tropic.spot_intro q4 q16 4 (Tropic.Step.cost q4 q8) 19 rfl rfl
   have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 19 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q17 q11)
   have q20 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 15 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q16 3 q13 19 rfl rfl) q8 _
     (Tropic.spot_intro q4 q16 5 q8 19 rfl rfl) (@Tropic.Op.subRow q4 q8 q13)))
   have q22 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q8 q13)) (Tropic.Op.eqSub q4 q8 q13) (And.left (And.right (Ej_trigger 0)))
   have q23 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q16 15 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q22)
   have q26 := fun (q19 : ¬Tropic.Promo q4 true q13 q8) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q8 19 rfl rfl) q19 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 5))) q21 (Tropic.Pack.spot (Nat.pow 19 15)) q23 :); (Tropic.Lin.finish q4 q16 true q13 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q16 3 q13 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 15)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0 (@Tropic.checked q4 q16 _ 19 rfl rfl)
                                                                        (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q13) (@And.left _ _ (@Q_large _))) :)
   have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
   have q28 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) q13 q5) (@Iff.refl _) (Q_gap q28)
   let q30 := Tropic.Step.two q4
   have q31 := Tropic.Step.cmp_link _ q30 _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q29)
   have q32 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 5 q8 19 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q4 q8) q31 (Tropic.Mag.twoMark q4 q9)
   have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 3 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q8 19 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q4 q9)
   have q34 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33)
   have q35 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) 19 rfl rfl
   have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q13 19 rfl rfl) q29 q7 _ q34 q35
   have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
   have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Ej 17) q5) (@Iff.refl _) q37
   have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl)
   have q40 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q39)
   have q41 := Tropic.spot_intro q4 q16 2 (Scale.v (EjS 17)) 19 rfl rfl
   have q43 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 13 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 14 _ 19 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro q4 q16 13 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q44 := Tropic.spot_intro q4 q16 14 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 19 rfl rfl
   have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
   have q48 := fun (q42 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 17))) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q42) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q45) :); (Tropic.Lin.finish q4 q16 true q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 19 14))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 1 (@Tropic.checked q4 q16 _ 19 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
   have q50 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) (And.left (View.range z.v)) (Tropic.Step.cmp_link _ q30 _ _ q49 q7) (@Tropic.Mag.rightMark q4 q9 _ _ q10)
   have q52 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q39)
   have q55 := fun (q53 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
   have q60 := fun (q51 : Tropic.Cmp q4 q30 q12 q5) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) q51 q55 (Tropic.Mag.twoMark q4 q8) :);
     have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q4 q16 _ 19 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 6 (Ej 17) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38) q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 (Ej 17) 19 rfl rfl) q38 q7 _ q58 (@Tropic.checked q4 q16 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
   have q61 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 0 q12 19 rfl rfl) _ _ q41 (Tropic.Step.cost_ub _ _ q60) q55 (Tropic.Mag.twoMark q4 q9)
   have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
   have q63 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 19 rfl rfl) _ q62 (@Tropic.checked q4 q16 _ 19 rfl rfl)
   have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 (Ej 17) 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38) q63
   have q65 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 6))))) 19 rfl rfl
   have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 (Ej 17) 19 rfl rfl) q38 q7 _ q64 q65
   have q67 := Tropic.spot_intro q4 q16 9 (Playhouse.bar z.toPlayhouse ^ 2 :) 19 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).u) q14 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q69 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q16 8 q14 19 rfl rfl) _ _ q67 _ rfl (Tropic.Step.cmp_z _ _ _ _ q68)
   have q70 := Tropic.spot_intro q4 q16 10 (Tropic.Step.cost q4 (Scale.v StageSize.R)) 19 rfl rfl
   have q71 := Tropic.Mag.marked _ _ _ _ _ q70 (@Tropic.Mag.rightMark q4 q9 _ _ (Tropic.Mag.rootMark q4 q9))
   have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q69) _ (Tropic.Mag.times _ _ _ _ q71 2)
   have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q39) _ q72
   have q74 := Tropic.spot_intro q4 q16 11 (Scale.v StageSize.R) 19 rfl rfl
   have q76 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q14 _) (@And.left _ _ (@Playhouse.facts _)))
   have q77 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q16 16 _ 19 rfl rfl) q76
   have q80 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
   have q81 := @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q14) (And.left (And.right (And.right q80)))
   have q83 := fun (q75 : ¬Tropic.Promo q4 true q14 (Scale.v StageSize.R)) => have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q75) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 16))) q77 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q14 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 16 _ 19 rfl rfl) _ _ q74 q14 _
     (Tropic.spot_intro q4 q16 8 q14 19 rfl rfl) (@Tropic.Op.subRow q4 q14 _))) _ q78 :); (Tropic.Lin.finish q4 q16 true q14 true (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.spot_intro q4 q16 8 q14 19 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 19 16))))) q79 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) q81 :)
   have q84 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83)
   have q85 := Tropic.Step.cmp_link _ q30 _ _ q84 (Tropic.Step.cmp_z _ _ _ _ q68)
   have q86 := Tropic.Mag.weak _ _ _ q30 _ _ q74 _ _ q70 (Tropic.Step.cost_lb q4 (Scale.v StageSize.R)) q85 (Tropic.Mag.twoMark q4 q9)
   have q88 := Tropic.spot_intro q4 q16 17 (Tropic.Op.sub q4 x (Playhouse.bar z.toPlayhouse ^ 2) :) 19 rfl rfl
   have q89 := Tropic.Op.leSub q4 x (Playhouse.bar z.toPlayhouse ^ 2 :)
   have q90 := @Iff.mp (x ≤ Playhouse.master z.toPlayhouse) (Tropic.Good q4 true true (Tropic.Op.sub q4 x (Playhouse.bar z.toPlayhouse ^ 2)) :) q89 (And.right h)
   have q103 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v StageSize.R) (Scale.v (Playhouse.high z.toPlayhouse).h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q104 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
   have q105 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 12 _ 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q103) q104
   have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 12 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q7 _ q105
     (@Tropic.checked q4 q16 _ 19 rfl rfl)
   have q108 := fun (q1 : ¬Scale.Mod (G z) x) => have q95 := (fun (q93 : Tropic.Good q4 true true x) => Tropic.Step.cmp_z q4 (Scale.v (G z)) x q5 q1 (Tropic.Step.sign_zero q4 x (And.left h) q93) :); have q97 := (fun
     (q87 : (¬Tropic.Cmp q4 q30 x (Playhouse.bar z.toPlayhouse ^ 2) :)) => have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q67 q87) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 17))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q88 q90) :); have q92 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ x _ (@Tropic.Lin.radd q4 q16 _ _
     (@Tropic.spot_intro q4 q16 17 _ 19 rfl rfl) _ _ q67 x _ (Tropic.spot_intro q4 q16 7 x 19 rfl rfl) (@Tropic.Op.subRow q4 x _))) _ q91 :); (Tropic.Lin.finish q4 q16 true x true (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.spot_intro q4 q16 7 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 17)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 17))))) q92 0 (@Tropic.checked q4 q16 _ 19 rfl rfl) q95 :) :); have q98 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q16 7 x 19 rfl rfl) _ _ q67 (Classical.byContradiction q97) (Tropic.Step.cmp_z q4 (Scale.v (G z)) x q5 q1) (Tropic.Mag.twoMark q4 q9) :); have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q4 q16 q9 _
     (@Tropic.Mag.weak q4 q16 q9 q30 q14 _ (Tropic.spot_intro q4 q16 8 q14 19 rfl rfl) _ _ q74 q84 (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q4 q9)) 2) _ q98 :); have q100 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q86 2) _ q99 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 x 19 rfl rfl) q1 q7 _ (Tropic.Mag.plus _ _ _ _ q73 _ q100)
     (@Tropic.checked q4 q16 _ 19 rfl rfl) :); have q102 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q66) q101 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q102 q106) :)
   exact Classical.byContradiction q108)

variable [PrismAPI] [z.toPlayhouse.OffBook]

lemma le_dim_cube {x} (h : z.Size x) :
    z.base.unit * z.G.res x ≤ (z.cable (z.cubeKey x)).dim :=
  z.le_dim_cable (z.cube_keeps z.v h) (z.size_mod h)

lemma free_axis {x} (h : z.Size x) :
    z.base.height (z.axis x) = 0 := by
  have : z.base.G.Light z.base.primes := z.cfg.g_small
  refine le_antisymm ((z.base.Q.ht_isWeight.image_le ..).trans ?_) (z.base.Q.ht_isWeight.nonneg _)
  simpa only [Scale.res_zero,mul_zero] using z.fee_cable (z.cube_keeps z.v h) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                   have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                                                                                   have q6 := fun (q1 : ¬Scale.Mod (G z) 0) => Tropic.Step.cmp_z q3 (Scale.v (G z)) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                                                                                   exact Classical.byContradiction q6))

end Run

end OAI.NumberTheory.EllipticRank.Casting
