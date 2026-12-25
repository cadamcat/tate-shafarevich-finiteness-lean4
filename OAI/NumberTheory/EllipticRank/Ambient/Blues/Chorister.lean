-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Mortal
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Playback
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Chorale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter
variable [PrismAPI] [z.toPlayhouse.OffBook]
namespace Bench
variable {z} (b : z.Bench)

omit [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 4000000 in
lemma wash_off {d f} (h : b.Off d f) (s) : b.wash d s (b.dye f) := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (capture : Shape (Production.frame P).g) (x : Bundle
     (Production.frame P).C capture) {d : Production.Row P x} {f : Shape.Hom capture S}, DeskTheory.Desk.Vanish d (Production.hear P x f) → ∀ (s : Stamp), Production.Panel.dye x F f ∈ Production.Panel.wash F d s from (by
      rename_i qi1
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q14 := Input.shapes (Playhouse.input q5 z.v)
      have q23 := thePanel._proof_3 q5 z.v
      have q24 := piPresent q5 z.v
      have q25 := thePanel._proof_6 q5 z.v
      let q34 := Input.shapes (feed z)
      have q81 := @Swab._proof_2 z
      have q82 := @Swab._proof_5 z
      have q83 := @Swab._proof_6 z
      have q118 := fun (q1 : ShelfModel.Stage) => have q116 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5.p q2) => have q114 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q6)) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q113 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run i)))).g) (q13 : Rep q11.stage
        (String z).val q12) => have q111 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run
        (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q12 (q15.run i)) q17 (@Rep.reidx _ q14 _ _ q12 q13 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q18 :); have q110 := (fun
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
        have q108 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample), q21 (q26.run i) = q21 (q26.run i)) => have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26)) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q26.run i))))))) (@Transfer.Prog.models_empty q26.stage) q28 :);
        have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q29 :); have q107 := (fun (q31 : Reidx q26.stage) (q32 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q26.run
        (q31.run i)))))))).g) (q33 : Rep q31.stage b.R.val q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 z.v).p) _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run
        (q31.run i))))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q31) :);
        have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2
        (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run i)))))))) (@Transfer.Prog.models_empty q31.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q34 _ b.R.val _ q32 q37 q33 :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q38 :); have q55 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q15) q20) q26) q31 :); have q106 := (fun
        (q40 : Reidx q31.stage) (q41 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run i))))))))).C (q32 (q40.run i))) (q42 : Rep q40.stage b.x q41) =>
        have q45 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q31) q40 :); have q104 := (fun (q43 : Reidx q40.stage)
        (q44 : ∀ (i : ShelfModel.Sample), q41 (q43.run i) = q41 (q43.run i)) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run
        (q43.run i))))))))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx q45 q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q34 _ b.R.val _ (fun i => q32 (q40.run (q43.run i))) q46
        (@Rep.reidx _ q34 _ _ _ (@Rep.reidx _ q34 _ _ q32 q33 q40) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q41 (q43.run i)) q47
        (@Rep.reidx _ _ _ b.x q41 q42 q43) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q48 :); have q79 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q21 q22 q26) q31) q40) q43 :); have q103 := (fun (q50 : Reidx q43.stage) (q51 : (i : ShelfModel.Sample) → Production.Row (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run
        (q50.run i)))))))))) (q41 (q43.run (q50.run i)))) (q52 : Rep q50.stage d q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q6.run (q11.run (q15.run
        (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run i))))))))))) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q45 q43) q50))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q34 _ b.R.val _ (fun i => q32 (q40.run (q43.run
        (q50.run i)))) q53 (@Rep.reidx _ q34 _ _ _ (@Rep.reidx _ q34 _ _ _ (@Rep.reidx _ q34 _ _ q32 q33 q40) q43) q50) :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q40) q43) q50 :); have q57 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q34 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run i)))))))) q54 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q57 :); have q101 := (fun (q59 : Reidx q50.stage) (q60 : (i : ShelfModel.Sample) → Shape.Hom (q32 (q40.run (q43.run (q50.run (q59.run i))))) (q12 (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run
        (q50.run (q59.run i)))))))))) (q61 : Rep q59.stage f q60) => have q62 := (Rep.reidx (@Rep.reidx _ q34 _ _ _ (@Rep.reidx _ q34 _ _ _ (@Rep.reidx _ q34 _ _ q32 q33 q40) q43) q50) q59 :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run i))))))))))) (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q45 q43) q50) q59) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q34 _ b.R.val _ (fun i => q32 (q40.run (q43.run (q50.run (q59.run i))))) q63 q62 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q41 (q43.run (q50.run (q59.run i)))) q64 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q41 q42 q43) q50) q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q34 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run
        (q50.run (q59.run i))))))))) q65 (@Rep.reidx _ q14 _ _ _ q56 q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) _ d _ (fun i => q51 (q59.run i)) q66
        (@Rep.reidx _ _ _ d q51 q52 q59) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map (feed z) b.R (String z)) _ f _ q60 q67 q61 :); have q69 := (@Transfer.Prog.tr_readProp q59.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2)
        (fun ρ => DeskTheory.Desk.Vanish ρ.1.2 (Production.hear ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map (feed z) b.R (String z)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ => Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q34 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q34 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty q5.p) b.R.val) b.x) (String z).val) d) f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run i))))))))))⟩, q32 (q40.run (q43.run
        (q50.run (q59.run i))))⟩, q41 (q43.run (q50.run (q59.run i)))⟩, q12 (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run i))))))))⟩, q51 (q59.run i)⟩, q60 i⟩) q68 :); have q100 := (fun (q70 : Reidx q59.stage)
        (q71 : ∀ (i : ShelfModel.Sample), DeskTheory.Desk.Vanish (q51 (q59.run (q70.run i))) (Production.hear (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))))))) (q41 (q43.run
        (q50.run (q59.run (q70.run i))))) (q60 (q70.run i)))) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run
        (q59.run (q70.run i)))))))))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q45 q43) q50) q59) q70) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape (Production.frame ρ.2).g) q34 _ b.R.val _ (fun i => q32 (q40.run (q43.run (q50.run (q59.run (q70.run i)))))) q74 (@Rep.reidx _ q34 _ _ _ q62 q70) :); have q76 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
        (@Rep.reidx _ _ _ b.x q41 q42 q43) q50) q59) q70 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q41 (q43.run (q50.run (q59.run (q70.run i))))) q75 q76 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q14 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))))) q77
        (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ q56 q59) q70) :); have q80 := (Rep.reidx (Rep.reidx (Rep.reidx q79 q50) q59) q70 :); have q84 := (@Transfer.Prog.models_push.{2, 1} q70.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ => Production.Panel ρ.1.1.1.2 ρ.2) (Transfer.Prog.readType
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q14
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) (Playhouse.wire q5 z.v z.r).val)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q14 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2)
        (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q34 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) b.R.val) b.x) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q81) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q82) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q83) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))))))⟩, q32 (q40.run (q43.run (q50.run (q59.run (q70.run i)))))⟩, q41 (q43.run (q50.run (q59.run
        (q70.run i))))⟩, q12 (q15.run (q20.run (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))))⟩) (fun i => q21 (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))) q78 q80 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@Swab._proof_7 z b) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => StdWire) (fixed StdWire) _ (Swab b) _ (fun i =>
        { G := Production.Panel.Swab (q41 (q43.run (q50.run (q59.run (q70.run i))))) (q21 (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))), group := Pi.addCommGroup }) (@Transfer.Prog.models_empty q70.stage) q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.1.2 ρ.1.1.2) (Desks b) _ d _ (fun i => q51 (q59.run (q70.run i))) q84 (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q51 q52 q59) q70) :);
        have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@dye._proof_1 z b f) _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ q84 (@Rep.reidx _ _ _ f q60 q61 q70)) :); have q98 := (fun (q72 : ShelfModel.Sample → Stamp)
        (q73 : Rep q70.stage s q72) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q72 q87 q73 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@rinseSet._proof_2 z b qi1 d s) _ q88 :);
        have q90 := (@Transfer.Prog.models_push q70.stage ((_ : PUnit.{1}) × StdWire) (fun ρ => AddSubgroup ρ.2.G) (Solvent (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ => StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b))
        (rinseSet b d s) (fun i => ⟨PUnit.unit, { G := Production.Panel.Swab (q41 (q43.run (q50.run (q59.run (q70.run i))))) (q21 (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))), group := Pi.addCommGroup }⟩)
        (fun i => Production.Panel.wash (q21 (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))) (q51 (q59.run (q70.run i))) (q72 i)) q86 q89 :); have q92 := (@Transfer.Prog.models_push q70.stage
        ((ρ : (_ : PUnit.{1}) × StdWire) × AddSubgroup ρ.2.G) (fun ρ => ρ.1.2.G) (Wire.G (Swab b)) (Transfer.Prog.push ((_ : PUnit.{1}) × StdWire) (fun ρ => AddSubgroup ρ.2.G) (Solvent (Swab b)) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StdWire) (fixed StdWire) Transfer.Prog.empty (Swab b)) (rinseSet b d s)) (dye b f) (fun i =>
        ⟨⟨PUnit.unit, { G := Production.Panel.Swab (q41 (q43.run (q50.run (q59.run (q70.run i))))) (q21 (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))), group := Pi.addCommGroup }⟩, Production.Panel.wash (q21
        (q26.run (q31.run (q40.run (q43.run (q50.run (q59.run (q70.run i)))))))) (q51 (q59.run (q70.run i))) (q72 i)⟩) (fun i => Production.Panel.dye (q41 (q43.run (q50.run (q59.run (q70.run i))))) (q21 (q26.run (q31.run (q40.run (q43.run
        (q50.run (q59.run (q70.run i)))))))) (q60 (q70.run i))) q90 q91 :); have q93 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q92 :); have q96 := (fun (q94 : ShelfModel.Sample) => q0 _ _ (q21 (q26.run (q31.run (q40.run
        (q43.run (q50.run (q59.run (q70.run q94)))))))) _ _ (q71 q94) (q72 q94) :); (Transfer.doneBase q70.stage _ (Transfer.finish (wash b d s (dye b f)) _ q93 q96) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q70.stage Type Stamp) q98 :) :); (Transfer.dischargeProof _ _ _ h _ q69 q100 :) :); (Transfer.discharge _ _ (Input.Map (feed z) b.R (String z)) _ _ q58 q101 :) :); (Transfer.discharge _ _
        (Desks b) _ _ q49 q103 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q41 q41 q42 q42) q104 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q39 q106 :) :); (Transfer.discharge _ _ q34 _ _ q30 q107 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q108 :) :); (Transfer.discharge _ _ _ _ _ q19 q110 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q14 _ _ _ q12 q12 q13 q13) q111 :) :); (Transfer.discharge _ _ q14 _ _ q10 q113 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q114 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q116 :)
      exact Transfer.doneClose _ _ q118); clear d f h s; intro P S F capture x d f h s); exact F.dye_clean h _

omit [z.toPlayhouse.OffBook] in
lemma wash_sub (d s) {c p} (h : b.wash d s c) (k : b.wash d s p) :
    b.wash d s (c-p) := by
  rw [sub_eq_add_neg]; exact b.wash_add _ _ _ _ h (b.wash_neg _ _ _ k)

lemma wash_test {u v s g d f} (l : b.Late d) (k : z.CardSound s u v 1)
    (pr : z.Projects b.x (z.lot (z.cardKey s u v 1)) g)
    (out : b.Off d (z.push.comp g))
    (diff : b.Off d (z.pull.comp g - f)) (short : b.Short f) :
    b.wash d s (b.dye f) := by
  have stripe := k.wash pr l
  rw [belt_one] at stripe
  have a := b.wash_sub _ _ (b.wash_off out _) stripe
  rw [sub_sub_cancel] at a
  have c := b.wash_off diff s
  rw [(b.tight_diff (by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                         let q6 := Playhouse.master z.toPlayhouse * q5
                         have q7 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 0 (5 * loud z) 15 rfl rfl
                         have q8 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 1 q6 15 rfl rfl
                         have q9 := Tropic.Op.scaleMul q4 5 q6 (5 * loud z) 1 5 rfl (Tropic.Op.castRow q4 5)
                         have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 2 _ 15 rfl rfl) _ _ q7 q6 _ q8 (@Tropic.Op.subRow q4 q6 _))
                         have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ q9) _ q10
                         have q15 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6 (5 * loud z)) }) 2 (Tropic.Op.sub q4 q6
                           (5 * loud z)) 15 rfl rfl
                         let q20 := Playhouse.bar z.toPlayhouse ^ 2
                         have q22 := fun (q19 : Tropic.Good q4 false false q20) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q20 1 rfl) q19)
                         have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).G) q5 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                         have q26 := fun (q24 : ¬Tropic.Good q4 true false q5) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5)
                           (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q24)
                         have q27 := Tropic.Step.prod_sign q4 q20 q5 q6 rfl false false (@Tropic.Step.pow_even q4 _ q20 1 rfl) (Classical.byContradiction q26)
                         have q29 := fun (q18 : Tropic.Good q4 true true q6) => Tropic.Step.prod_nz q4 q20 q5 q6 rfl q22 (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Step.sign_zero _ _ q27 q18)
                         have q31 := fun (q1 : ¬loud z ≤ 5 * loud z) => have q14 := (fun (q12 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 (5 * loud z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 _)
                           (@Tropic.Step.sign_cover q4 _ q12)) :); have q16 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 (Classical.byContradiction q14) :); have q17 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q11)
                           (Tropic.Pack.spot (Nat.pow 15 2)) q16 :); (Tropic.Lin.finish q4 ({ base := 15, env := Tropic.fork q4 0 (fun h => 5 * loud z) (Tropic.fork q4 1 (fun h => q6) fun h => Tropic.Op.sub q4 q6
                                                                        (5 * loud z)) }) true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 5))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))) (Tropic.Pack.spot
                                                                        (Nat.pow 15 2))) q17 3 (@Tropic.checked q4 _ _ 15 rfl rfl) q29 :)
                         exact Classical.byContradiction q31)) (k.short_pull pr) short).2] at c
  simpa using b.wash_sub _ _ a c

end Bench

variable [Spectrum.WAPI]

/-- A pin in the x-axis can't be paired with zero at each of the slots
 jointly reaching width x unless it's zero. Crucially, lift legally and use tuple
 vanishing (`off_all`) to obtain *simultaneous* wash, not just zero echo per slot. -/
lemma detect_all {I : NSA.Obj.{0}} [z.G.Small I] [HFinite I] {s : I → Slot}
    (ls : Legal s) (spot : ∀ i, z.Spot (s i))
    (sep : ∀ i j, i ≠ j → (s i).Apart (s j))
    {x u} (hx : z.Size x) (hu : z.Size u) (reach : x ≤ hsum (fun i => (s i).mu))
    {a : z.Note} (ha : a ∈ₕ z.axis x)
    (ker : ∀ i, a.pair 0 ∈ₕ z.pairzone (s i) u (s i).mu 1) : a = 0 := by
  obtain ⟨b,⟨m,c,e⟩,g,lg,p⟩ :=
    ((z.axis_read ha).and (Bench.pairs (k := fun i => z.cardKey (s i) u (s i).mu 1)
      (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Playhouse.legal_cardKey z.toPlayhouse J) (Plot.app (ls J) ‹Plot x›)) (legal_auto u J)) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ)
            (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
            ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band)
            (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) (Plot.app (ls J) ‹Plot x›)))))))) (legal_auto 1 J)) a 0 ker)).exists
  rw [←e]
  apply b.kill_cube hx ls spot sep reach c
  have out := b.off_all (fun i => z.push.comp (g i))
    (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
          ρ.1.1.1.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.1.1.1.2.g] ρ.1.1.2.Sig) (fun ρ => ρ.1.2 ∘ₗ ρ.2) (Transfer.Prog.plot_push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2)
    (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (legal_auto (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) (String z))
    (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) (Input.shapes (feed z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g)
    (Input.shapes (feed z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).2) b.R.1) (Sock z).1)
    (String z).1) (push z)) J) (Plot.app (lg J) ‹Plot x›))) (fun i => (p i).2.2)
  have diff := b.off_all (fun i => z.pull.comp (g i) - z.pull.comp m) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Input.legal_sub (feed z) J) (legal_auto b.R J)) (legal_auto (String z) J))
                                                                            (Transfer.Prog.plot_read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) × Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
                                                                            (fun ρ => ρ.1.1.1.1.2.Sig →ₗ[Grid.𝕜 ρ.1.1.1.1.1.2.g] ρ.1.1.2.Sig) (fun ρ => ρ.1.2 ∘ₗ ρ.2) (Transfer.Prog.plot_push
                                                                            ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2)
                                                                            (legal_auto (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2)
                                                                            (Input.Map (feed z) (Sock z) (String z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g)
                                                                            (Input.shapes (feed z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) (Input.shapes (feed z)) (Transfer.Prog.push
                                                                            ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty
                                                                            (feed z).2) b.R.1) (Sock z).1) (String z).1) (pull z)) J) (Plot.app (lg J) ‹Plot x›)))) (legal_auto (Knobs.Arr.comp (pull z) m) J))
    (fun i => by rw [Bench.ZeroCue,HX.act_sub_map,e,(p i).2.1,sub_self])
  filter_upwards [out,diff,b.late] with d h k l i
  exact b.wash_test l ⟨spot i,hu,z.size_mu (spot i),z.handy_one⟩ (p i).1
    (h i) (k i) (b.short_cube hx c)
