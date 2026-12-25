-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Marina.Mayday
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.ThroughSlot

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

namespace Production.Panel
variable {P : Production} {S : P.Shape} (F : P.Panel S)

/-- Raw winding of a played line in a cable. -/
def wind : (P.Path → F.Line) →+ F.Sock.Label where
  toFun s i := F.tape.symm (fun a => F.record (s a) i)
  map_zero' := by funext i; apply F.tape.injective; simp; rfl
  map_add' x y := by funext i; apply F.tape.injective; simp; rfl

lemma wind_spool (s : P.Path → F.Line) (a i) :
    F.spool a (F.wind s i) = F.record (s a) i :=
  congrFun (F.tape.apply_symm_apply _) a

/-- Integer playback on every path. -/
abbrev bull : Voice F.Sock where
  Band := P.Path → F.Line
  code u a := F.replay (fun i => F.spool a (u i))
  cast := F.wind
  cast_code v := by funext i; apply F.spool_ext; intro a; rw [wind_spool,F.record_replay]

abbrev music (a : P.Path) : F.bull.Band →+ F.Line := Pi.evalAddMonoidHom _ a

lemma music_code (u a) :
    F.music a (F.bull.code u) = F.replay (fun i => F.spool a (u i)) :=
  rfl

open Real
lemma audible {f : Flyer P.toScenery} {k : P.U}
    (cover : P.Curtained) (h : f.Print (P.item k).sku P.tix)
    (le : ∀ a, P.n * (f.span a - P.fold) + 4 ≤ P.n * P.dial.width) :
    P.Audible (F.lot k) F.bull := by
  let x := F.lot k
  let t := x.prod x
  intro u v e
  funext a
  let w := P.n * (f.span a - P.fold)
  have r : 2 * exp (max w w + 1) < (2:ℝ)^P.dial.k := by
    rw [← log_lt_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (exp_pos _).ne',log_exp,log_pow,max_self]
    have b := le a
    rw [Dial.width,mul_div_cancel₀ _ (show (P.n : ℝ) ≠ 0 from P.stage.n_pos.ne')] at b
    unfold w; linarith only [b,Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have box (s) : F.Box (max w w + 1) (P.diffSong F.bull (P.call t s) a) := by
    rw [diffSong,sub_eq_add_neg]
    exact ((F.released_blend (Projects.fst x x) h cover a).range s).add
      ((F.released_blend (Projects.snd x x) h cover a).range s).neg
  apply (box u).eq_of_record (box v) r
  funext i
  simpa only [hear,delta,LinearMap.sub_apply,diffSong,
    bull,Pi.sub_apply,map_sub,F.record_replay] using!
    congrArg (F.spool a) (congrFun e i)

end Production.Panel

namespace Run
variable (z : Run)

set_option maxHeartbeats 4000000 in
def bull : z.Horn z.Sock := @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Voice (Production.Panel.Sock
  (delta% ρ.2))) (fun ρ => Production.Panel.bull (delta% ρ.2)) (@Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2))
  (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
  (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1))
  (delta% (Playhouse.wire z.toPlayhouse z.v z.r).1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (String z).1)) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType
  ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame
  (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1))
  (delta% (Playhouse.wire z.toPlayhouse z.v x).1)))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel (delta% ρ.2) (Production.Rim (delta% ρ.2))) (fun ρ => Production.soloPanel (delta% ρ.2))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ =>
  Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
  (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.solo).1))) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact thePanel._proof_3 z.toPlayhouse z.v))) (fun (_ : Unit) => @Transfer.Prog.read ({ ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }) (fun ρ => Production.Panel (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }) => @Eq.rec (Shape (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (@Shape.pi (Stage.g (Scenery.stage (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery) (Production.shard (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Fin (delta% (delta% (delta% ρ.1).1).2)) (((fun hpb0 => (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact thePanel._proof_1 hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }), Finite (Fin (delta% (delta% (delta% ρ.1).1).2))) ρ) (fun x => Production.Rim (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun x h => Production.Panel (delta% (delta% (delta% (delta% ρ.1).1).1).2) x) (@Production.piPanel (delta% (delta% (delta% (delta% ρ.1).1).1).2) (Fin (delta% (delta% (delta% ρ.1).1).2)) (((fun hpb0 => (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact thePanel._proof_1 hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }), Finite (Fin (delta% (delta% (delta% ρ.1).1).2))) ρ)) (delta% (delta% ρ.1).2) (((fun hpb0 => (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact thePanel._proof_2 hpb0))) : ∀ (ρ : { ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g // ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2) }), @Eq (Shape (Production.frame (delta% (delta% (delta% (delta% ρ.1).1).1).2)).g) (@Shape.pi (Stage.g (Scenery.stage (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery) (Production.shard (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Fin (delta% (delta% (delta% ρ.1).1).2)) (thePanel._proof_1 ρ) (fun x => Production.Rim (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (delta% (delta% ρ.1).2)) ρ)) (Transfer.Prog.assumeProof ((ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) => ∃ (x : Finite (Fin (delta% (delta% ρ.1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% ρ.1).2)) => Production.Rim (delta% (delta% (delta% ρ.1).1).2)) (Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun (ρ : (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) × Shape (Production.frame (delta% ρ.2)).g) => ∃ (x : Finite (Fin (delta% (delta% (delta% ρ.1).1).2))), (delta% ρ.2) = Shape.pi fun (x : Fin (delta% (delta% (delta% ρ.1).1).2)) => Production.Rim (delta% (delta% ρ.1).2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Production) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × Production) => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (EjN (OfNat.ofNat (nat_lit 12)))) (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.big).1))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × Production) × ℕ) => Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (EjN (OfNat.ofNat (nat_lit 12)))) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.big).1)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact piPresent z.toPlayhouse z.v))) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.big).1))) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 exact thePanel._proof_6 z.toPlayhouse z.v))))) (Horn z (Sock z)) (by
                                (set_option backward.isDefEq.respectTransparency false in
                                 have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
                                 let q11 := Input.shapes (Playhouse.input z.toPlayhouse z.v)
                                 have q18 := thePanel._proof_3 z.toPlayhouse z.v
                                 have q19 := piPresent z.toPlayhouse z.v
                                 have q20 := thePanel._proof_6 z.toPlayhouse z.v
                                 have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1
                                   (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input z.toPlayhouse z.v).f) _ (fun i =>
                                   Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q30 := (fun (q8 : Reidx q1)
                                   (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage (String z).val q9) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                   (fixed Production) _ z.p _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _
                                   ((Playhouse.wire z.toPlayhouse z.v z.r).val) _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q13 :); have q29 := (fun (q15 : Reidx q8.stage)
                                   (q16 : (i : ShelfModel.Sample) → Production.Panel (q2 (q8.run (q15.run i))) (q9 (q15.run i))) (q17 : @Rep (@Reidx.stage (@Reidx.stage q1 q8) q15) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                   Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q8
                                   (@Reidx.run (@Reidx.stage q1 q8) q15 i))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q15 i))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                   Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                   (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
                                   Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q18) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) =>
                                   ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                   Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                                   (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
                                   fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite
                                   (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) =>
                                   @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
                                   Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x)
                                   (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) =>
                                   Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                                   (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp
                                   (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                   (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun
                                   (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                   (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun
                                   (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v)))
                                   (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                   (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                   (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q19) (Transfer.Prog.readType (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                   (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q20) q16) =>
                                   have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx q3 q8) q15) :);
                                   have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ ((String z).val) _ (fun i => q9 (q15.run i)) q21 (@Rep.reidx _ q11 _ _ q9 q10 q15) :);
                                   have q23 := (@Transfer.Prog.models_push.{2, 1} q15.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType
                                   ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q11
                                   (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v z.r).val)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                                   Shape (Production.frame ρ.2).g) q11 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
                                   (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                   (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q18) fun (_ : Unit) =>
                                   Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                                   (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) =>
                                   Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                                   (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) =>
                                   Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
                                   (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g)
                                   (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
                                   (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ))
                                   (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                                   (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
                                   (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                   (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                   Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p)
                                   (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                   (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun
                                   (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat)
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El
                                   (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                   (Playhouse.wire z.toPlayhouse z.v Rack.big))) q19) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
                                   (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                   Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
                                   (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                   (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q20) (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, q9 (q15.run i)⟩) q16 q22 q17 :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _
                                   (@Transfer.Prog.models_push _ _ _ _ _ _ _ q16 q22 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run i))))
                                   (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                                   (Rep.reidx q3 q8) q15))) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q16 i)) q25 q24 :);
                                   have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q26 :);
                                   have q28 := ((by with_unfolding_all exact @Transfer.Prog.fits.{2, 1} q15.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Voice
                                                                         (Production.Panel.Sock ρ.2)) (fun ρ => Production.Panel.bull ρ.2) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma
                                                                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                                                                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                                                         Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
                                                                         Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                                                         (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
                                                                         (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push
                                                                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
                                                                         (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
                                                                         (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
                                                                         (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
                                                                         (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
                                                                         (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                                                         (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun
                                                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                                                         (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                         (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                                                         (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q18) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                                                                         (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                                                         Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                                                                         (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                                                                         (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                                                                         (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma
                                                                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
                                                                         (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite
                                                                         (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
                                                                         (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
                                                                         (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g)
                                                                         (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
                                                                         (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x)
                                                                         (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                                                                         (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                                                         Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                                                         Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                                                         (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production)
                                                                         fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                                                         (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery)
                                                                         (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                                                         (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                         Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                         (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                                                         (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                                                         Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                         (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                                                         (Playhouse.wire z.toPlayhouse z.v Rack.big))) q19) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                                                         (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                                                         Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                                                         (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                                                         (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q20)) (Horn z (Sock z)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q15.run i))⟩, q9
                                                                         (q15.run i)⟩, q16 i⟩) q23 q27 : (Transfer.Prog.Fits (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
                                   (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
                                   (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                   Production.Panel ρ.1.2 ρ.2) => @Voice (Production.frame ρ.1.1.2).g (@Production.Panel.Sock ρ.1.1.2 ρ.1.2 ρ.2)) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => @Production.Panel.bull ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) =>
                                   Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun
                                   (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                   (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q18) fun (_ : Unit) =>
                                   Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                                   (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) =>
                                   Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
                                   (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) =>
                                   Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
                                   (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
                                   (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g)
                                   (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
                                   (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ))
                                   (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                   Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
                                   (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                   (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g)
                                   (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                   (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                   (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                   (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
                                   Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p)
                                   (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                   (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun
                                   (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat)
                                   (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El
                                   (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                   (Playhouse.wire z.toPlayhouse z.v Rack.big))) q19) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
                                   (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                   Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
                                   (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                   (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                   (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q20)) (Horn z (Sock z)))) :); (Transfer.doneBase q15.stage _ q28 :) :); (Transfer.discharge _ _ _ _ _ q14 q29 :) :);
                                   (Transfer.discharge _ _ q11 _ _ q7 q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q31 :)
                                 exact Transfer.doneClose _ _ q33))

variable [z.toPlayhouse.OffBook]

set_option maxHeartbeats 4000000 in
lemma horn_on {k} {f : Advert z.toPlayhouse} (b : f.Fit) (h : f.Print k) :
    z.Cued (z.lot k) z.bull := by
  refine ⟨z.feed_lot k,z.clear (z.feed_lot k) ?_⟩
  have cover := z.curtain
  have l (a) : z.n * (f.width a - z.fold) + 4 ≤ z.n * z.widthTape := by
    have d : 0 ≤ f.width a ∧ f.width a ≤ z.master := b.nominal a
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := z.toPlayhouse
     let q3 : (Hy ℝ) := hnatCast (Playhouse.n q2)
     let q4 := Advert.width f a - Playhouse.fold q2
     let q5 := q3 * q4
     have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
     let q7 := q5 + 4
     let q8 := Playhouse.widthTape q2
     let q9 := q3 * q8
     have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
     let q12 : (Hy ℝ) := hnatCast StageSize.rolls
     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q14 := Tropic.Op.inv q11 2
     have q15 := Tropic.Op.flipMul q11 q12 q14 (q12 / 2) (Tropic.Op.divRow q11 q12 2)
     have q16 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
     let q17 := Tropic.Op.sub q11 q8 q12
     let q18 := Q 500000000
     let q19 := (Playhouse.high q2).toSettings
     let q20 := q19.bar
     let q21 : (Tropic.Basis q11) := { base := 35, env := Tropic.fork q11 16 (Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q12 / 2) fun h => q12) (Tropic.fork q11 2 (fun h => Tropic.Op.sub q11
                                         (q12 / 2) q8) fun h => q8)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => q17) fun h => Tropic.Op.sub q11 q12 q18) (Tropic.fork q11 6 (fun h => q18) fun h => q4))) (Tropic.fork q11 11
                                         (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => Playhouse.fold q2) fun h => Advert.width f a) (Tropic.fork q11 10 (fun h => Tropic.Op.sub q11 (Playhouse.fold q2) ((Playhouse.fader q2)⁻¹ ^ 10))
                                         fun h => (Playhouse.fader q2)⁻¹ ^ 10)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => Tropic.Op.sub q11 (Advert.width f a) (Playhouse.bar q2 ^ 2)) fun h => Playhouse.bar q2 ^ 2)
                                         (Tropic.fork q11 14 (fun h => Tropic.Step.one q11) (Tropic.fork q11 15 (fun h => q3) fun h => q5))))) (Tropic.fork q11 24 (Tropic.fork q11 20 (Tropic.fork q11 18 (Tropic.fork q11 17 (fun h => q9)
       fun h => q20) (Tropic.fork q11 19 (fun h => Tropic.Step.cost q11 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R)) (Tropic.fork q11 22 (Tropic.fork q11 21 (fun h => Scale.v q19.h) fun h => Tropic.Op.sub q11 q20
       (Scale.v StageSize.R)) (Tropic.fork q11 23 (fun h => 4) fun h => q7))) (Tropic.fork q11 28 (Tropic.fork q11 26 (Tropic.fork q11 25 (fun h => Tropic.Op.sub q11 q7 q9) fun h => q14) (Tropic.fork q11 27 (fun h => hnatCast q19.T ^ 4)
       fun h => hnatCast q19.T)) (Tropic.fork q11 30 (Tropic.fork q11 29 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2) (Tropic.fork q11 31 (fun h => Tropic.Op.sub q11 (Scale.v ⊥) 2) (Tropic.fork q11 32 (fun h =>
       Scale.v ⊥) fun h => Tropic.Op.sub q11 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))))))) }
     have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q21 0 (q12 / 2) 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 1 q12 35 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q15 q16)
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q21 4 q17 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 1 q12 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) (Tropic.Op.subRow q11 q8 q12)
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 2 _ 35 rfl rfl) q8 _ (@Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 0
       (q12 / 2) 35 rfl rfl) (@Tropic.Op.subRow q11 _ q8)) 2) _ q23
     have q25 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
     let q28 := Tropic.Step.two q11
     let q30 := Scale.v q19.sharp
     have q31 := @Iff.mp _ (¬Tropic.Cmp q11 q30 (hnatCast q19.T) (Tropic.Step.one q11)) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q19))
     have q33 := fun (q29 : (Tropic.Good q11 false false (hnatCast q19.T ^ 4) :)) => have q32 := (@Iff.mp (Tropic.Good q11 false false (hnatCast q19.T ^ 4) :) (Tropic.Good q11 false false (hnatCast q19.T))
       (@Tropic.Step.pow_zero_link q11 _ _ 3 rfl) q29 :); (Tropic.Step.cmp_z _ _ _ _ q31 q32 :)
     have q34 := Tropic.spot_intro q11 q21 14 (Tropic.Step.one q11) 35 rfl rfl
     have q35 := Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.ofOne _ _ _ q34)
     have q36 := @Iff.mp _ (¬Tropic.Cmp q11 q30 q3 (hnatCast q19.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q19))
     have q38 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
     have q39 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 400000000) q18 (Tropic.Step.one q11)) (@Iff.refl _) (Q_gap q38)
     have q45 := Tropic.Mag.ofUnit _ _ q30 _ (@Tropic.Mag.negUnit q11 q21 _ (@Tropic.Mag.ofPow q11 q21 _ _ (@Tropic.spot_intro q11 q21 28 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 27 _ 35 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q11 q30 _ _ q31)))
     have q46 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q47 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 300000000) (Q 400000000) (Tropic.Step.one q11)) (@Iff.refl _) (Q_gap q46)
     have q48 := Tropic.Step.cmp_link q11 (Scale.v q19.h) (Q 400000000) (Tropic.Step.one q11) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q47)
     have q49 := Tropic.Mag.strong _ _ q30 _ _ _ q34 _ _ (@Tropic.spot_intro q11 q21 28 _ 35 rfl rfl) q31 q48
     have q50 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.times _ _ _ _ q49 4)
     have q51 := Tropic.spot_intro q11 q21 29 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 35 rfl rfl
     have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q21 30 2 35 rfl rfl) _ _ q34 _ _ (Tropic.Op.castRow q11 2)
     have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.rscale q11 q21 q14 _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) _ _ q34 2 1 q16)) 2)
     have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 31 _ 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 30 2 35 rfl rfl) _ _
       (@Tropic.spot_intro q11 q21 32 _ 35 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 33 _ 35 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q11 q21 32 _ 35 rfl rfl)
       (@Tropic.Op.subRow q11 _ _))
     have q56 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
     have q57 := Tropic.spot_intro q11 q21 31 (Tropic.Op.sub q11 (Scale.v ⊥) 2) 35 rfl rfl
     have q58 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 _ _) Scale.v_bot)
     have q59 := Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q57 q58)
     have q60 := Tropic.spot_intro q11 q21 33 (Tropic.Op.sub q11 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 35 rfl rfl
     have q61 := Tropic.Op.eqSub q11 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
     have q62 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q61 rfl
     have q63 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q60 (Tropic.Step.of_zero _ _ true q62)
     have q66 := fun (q52 : ¬Tropic.Promo q11 true q14 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q52)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q63 :); (Tropic.Lin.finish q11 q21 true q14 true (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 35 14)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 26)) 2) (Tropic.Pack.swap
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1)))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))))) (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q64) 3
                                                                        (@Tropic.checked q11 q21 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q16) :)
     have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
     have q70 := fun (q68 : Tropic.Good q11 false false q14) => Tropic.Op.scalePos _ _ _ _ q16 (Tropic.Step.of_zero _ _ true q68)
     have q71 := Tropic.Mag.weak _ _ _ q28 _ _ q51 _ _ q34 (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q28 _ _ q67 q70) (Tropic.Mag.twoMark q11 q30)
     have q72 := Tropic.Mag.strong _ _ q30 _ _ _ q34 _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) q39 q48
     have q73 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) _ _ q51 q67 q70 (Tropic.Mag.twoMark q11 q30)
     have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 23 4 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 24 q7 35 rfl rfl) rfl
     have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.rscale q11 q21 _ _ (@Tropic.spot_intro q11 q21 23 _ 35 rfl rfl) _ _ q34 1 4 (@Tropic.Op.castRow q11 4))) _ q76
     have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 25 _ 35 rfl rfl) q9 _ (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) q7 _
       (Tropic.spot_intro q11 q21 24 q7 35 rfl rfl) (@Tropic.Op.subRow q11 q7 q9))) _ (@Tropic.Lin.rzTimes q11 q21 _ (@Tropic.Lin.rscale q11 q21 q14 _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) _ _ q34 2 1 q16) 4)
     have q79 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q78)
     let q83 := Tropic.Mag.join q11 (Q 400000000) (Scale.v StageSize.R)
     have q85 := Tropic.spot_intro q11 q21 13 (Playhouse.bar q2 ^ 2 :) 35 rfl rfl
     have q86 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q19.u) q20 (Tropic.Step.one q11)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q19))
     have q87 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q21 18 q20 35 rfl rfl) _ _ q85 _ rfl (Tropic.Step.cmp_z _ _ _ _ q86)
     have q88 := Tropic.spot_intro q11 q21 19 (Tropic.Step.cost q11 (Scale.v StageSize.R)) 35 rfl rfl
     have q89 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q11 q83)
     have q90 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q88 q89) 2
     have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q83 _ q87) _ q90
     have q93 := Tropic.spot_intro q11 q21 20 (Scale.v StageSize.R) 35 rfl rfl
     have q95 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q20 _) (@And.left _ _ (@Playhouse.facts q2)))
     have q96 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q11 q21 22 _ 35 rfl rfl) q95
     have q99 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q19)))
     have q100 := @Iff.mp (0 < q20) (¬Tropic.Good q11 true true q20) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q20) q99
     have q102 := fun (q94 : ¬Tropic.Promo q11 true q20 (Scale.v StageSize.R)) => have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q93 q94) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 22))) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q21 _ q20 _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 22 _ 35 rfl rfl) _ _ q93 q20 _
       (Tropic.spot_intro q11 q21 18 q20 35 rfl rfl) (@Tropic.Op.subRow q11 q20 _))) _ q97 :); (Tropic.Lin.finish q11 q21 true q20 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q11 q21 18 q20 35 rfl rfl) (Tropic.Pack.plus
                                                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                  (Nat.pow 35 22))))) q98 0 (@Tropic.checked q11 q21 _ 35 rfl rfl) q100 :)
     have q103 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q102)
     have q104 := Tropic.Step.cmp_link _ q28 _ _ q103 (Tropic.Step.cmp_z _ _ _ _ q86)
     have q105 := Tropic.Mag.weak _ _ _ q28 _ _ q93 _ _ q88 (Tropic.Step.cost_lb q11 (Scale.v StageSize.R)) q104 (Tropic.Mag.twoMark q11 q83)
     have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q105 2) _ (@Tropic.Mag.times q11 q21 q83 _ (@Tropic.Mag.weak q11 q21 q83 q28 q20 _ (Tropic.spot_intro q11 q21 18 q20 35 rfl rfl) _ _ q93 q103
       (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q11 q83)) 2)
     have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 10 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 11 _ 35 rfl rfl) _ _
       (@Tropic.spot_intro q11 q21 8 _ 35 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 12 _ 35 rfl rfl) _ _ q85 _ _ (@Tropic.spot_intro q11 q21 9 _ 35 rfl rfl)
       (@Tropic.Op.subRow q11 _ _))
     have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 q4 _ (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) _ _ (@Tropic.spot_intro q11 q21 8 _ 35 rfl rfl) _ _
       (@Tropic.spot_intro q11 q21 9 _ 35 rfl rfl) (@Tropic.Op.subRow q11 _ _))) _ q110
     have q112 := Tropic.Lin.ofGood _ _ true q4 false _ _ (@Tropic.spot_intro q11 q21 11 _ 35 rfl rfl) (@Tropic.Step.pow_even q11 _ _ 5 rfl)
     have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q111) (Tropic.Pack.spot (Nat.pow 35 11)) q112
     have q114 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather q2 qi1)))
     have q115 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 (Playhouse.fold q2) ((Playhouse.fader q2)⁻¹ ^ 10)) :) (@Tropic.Op.eqSub q11 _ _) q114
     have q116 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q11 q21 10 _ 35 rfl rfl) (Tropic.Step.of_zero _ _ false q115)
     have q117 := Tropic.spot_intro q11 q21 12 (Tropic.Op.sub q11 (Advert.width f a) (Playhouse.bar q2 ^ 2) :) 35 rfl rfl
     have q118 := Tropic.Op.leSub q11 (Advert.width f a) (Playhouse.bar q2 ^ 2 :)
     have q119 := @Iff.mp (Advert.width f a ≤ Playhouse.master q2) (Tropic.Good q11 true true (Tropic.Op.sub q11 (Advert.width f a) (Playhouse.bar q2 ^ 2)) :) q118 (@And.right _ _ d)
     have q125 := fun (q123 : ¬Tropic.Good q11 true false q3) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q19.n) 0) (¬Tropic.Good q11 true true q3) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q3) (@And.left _ _ (@Settings.on_n q19))
       (Tropic.Step.sign_cover _ _ q123)
     have q137 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v StageSize.R) (Scale.v q19.h) (Tropic.Step.one q11)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q19))
     have q138 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q83)
     have q139 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 q21 21 _ 35 rfl rfl) _ _ q34 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q137) q138
     have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (@Tropic.spot_intro q11 q21 21 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q19))) q48 _ q139 (@Tropic.checked q11 q21 _ 35 rfl rfl)
     have q168 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q21 _ q23) _ (@Tropic.Lin.rzNeg q11 q21 _ (@Tropic.Lin.radd q11 q21 _ _ (@Tropic.spot_intro q11 q21 5 _ 35 rfl rfl) q18 _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) q12 _
       (Tropic.spot_intro q11 q21 1 q12 35 rfl rfl) (@Tropic.Op.subRow q11 q12 q18)))
     have q178 := Tropic.Mag.ofUnit _ _ q83 _ (Tropic.Mag.ofOne _ _ _ q34)
     have q225 := Tropic.spot_intro q11 q21 5 (Tropic.Op.sub q11 q12 q18) 35 rfl rfl
     have q226 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q12 q18) (@QN_cast _))
     have q235 := Tropic.spot_intro q11 q21 2 (Tropic.Op.sub q11 (q12 / 2) q8) 35 rfl rfl
     have q236 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (q12 / 2) q8)) (Tropic.Op.leSub q11 (q12 / 2) q8) (@And.left _ _ (@Playhouse.tape q2 qi1))
     have q237 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q235 q236) 2
     have q244 := fun (q1 : ¬q7 ≤ q9) => have q147 := (fun (q145 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q7 q9)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q7 q9) (@Tropic.Step.sign_cover q11 _ q145)) :);
       have q148 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q11 q21 25 _ 35 rfl rfl) (Classical.byContradiction q147) :); have q221 := (fun (q169 : Tropic.Promo q11 true q18 q8) => have q170 := (Tropic.Step.cmp_link _ q28 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q169) (Tropic.Step.cmp_z _ _ _ _ q39) :); have q171 := (Tropic.Step.prod_nz q11 q3 q8 q9 rfl (Tropic.Step.cmp_z _ _ _ _ q36) q170 :); have q172 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q11 q21 15 q3 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) rfl q171 :); have q173 := (Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q172) :);
       have q174 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q35 4) _ q173 :); have q175 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q169) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q11 q30) :); have q183 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) _ _
       (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q169) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q11 q83) :); have q201 := (fun (q177 : Tropic.Promo q11 true q9 q5) =>
       have q179 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q177) q171 :); have q180 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q21 15 q3 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) _ _
       (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl) rfl q179 :); have q181 := (Tropic.Mag.plus _ _ _ _ q178 _ (Tropic.Mag.ofUnit _ _ q83 _ q180) :); have q182 := (Tropic.Mag.plus _ _ _ _ q181 _ (@Tropic.Mag.plus q11 q21 q83 _
       (@Tropic.Mag.ofUnit q11 q21 q83 _ (Tropic.Mag.negUnit _ _ _ q172)) _ q91) :); have q184 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q177) q171 (Tropic.Mag.twoMark q11 q83) :); have q190 := (fun (q188 : Tropic.Good q11 true true q4) => have q189 := (Tropic.Step.prod_sign q11 q3 q4 q5 rfl false true
       (Classical.byContradiction q125) q188 :); (Tropic.Step.promo_sign _ _ _ _ q177 q189 :) :); have q192 := (fun (q185 : (¬Tropic.Cmp q11 q28 q4 (Playhouse.bar q2 ^ 2) :)) => have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 13))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q85 q185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q117 q119) :); have q187 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 35 10)) q116 _ q186 :); (Tropic.Lin.finish q11 q21 true q4 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot
       (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q187) 0 (@Tropic.checked q11 q21 _ 35 rfl rfl) q190 :) :); have q195 := (fun (q193 : Tropic.Good q11 false false q4) =>
       Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q177) q171 (Tropic.Step.prod_right q11 q3 q4 q5 rfl q193) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) _ _ q85
       (Classical.byContradiction q192) q195 (Tropic.Mag.twoMark q11 q83) :); have q197 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.plus _ _ _ _ q184 _ q196) :); have q198 := (Tropic.Mag.plus _ _ _ _ q182 _
       (Tropic.Mag.plus _ _ _ _ q106 _ q197) :); have q199 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) q39 q48 _ q198 (@Tropic.checked q11 q21 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q199 q140) :) :); have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl) q201 :); have q203 := (Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 16))) q202 :); have q210 := (fun (q208 : ¬Tropic.Good q11 true false q8) => Tropic.Step.promo_sign _ _ _ _ q169 (Tropic.Step.sign_cover _ _ q208) :); have q211 := (Tropic.Step.prod_sign q11 q3 q8 q9 rfl false false
       (Classical.byContradiction q125) (Classical.byContradiction q210) :); have q213 := (fun (q207 : Tropic.Good q11 true true q9) => Tropic.Step.prod_nz q11 q3 q8 q9 rfl (Tropic.Step.cmp_z _ _ _ _ q36) q170
       (Tropic.Step.sign_zero _ _ q211 q207) :); have q215 := (fun (q176 : ¬Tropic.Cmp q11 q28 q9 q14) => have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) q176 :);
       have q205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) q204 8 :); have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 25)) q148 _ q205 :); (Tropic.Lin.finish q11 q21 true q9 true
       (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 35 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 24))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 26)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1))) 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) 8))) (Tropic.Lin.plus _ _ _ _ _ q203 _ q206) 0
       (@Tropic.checked q11 q21 _ 35 rfl rfl) q213 :) :); have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) (Classical.byContradiction q215) q171
       (Tropic.Mag.twoMark q11 q30) :); have q217 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q175 _ q216) :); have q218 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) _ q217 :);
       have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q174 _ q50) _ q218 :); have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q21 27 _ 35 rfl rfl) _ _
       (Tropic.spot_intro q11 q21 15 q3 35 rfl rfl) q36 q33 _ q219 (@Tropic.checked q11 q21 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :) :); have q222 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) q221 :); have q223 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q168) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q222 :); have q229 := (fun
       (q167 : ¬Tropic.Cmp q11 q28 q18 q17) => have q224 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q21 4 q17 35 rfl rfl) q167 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) q224
       (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q225 q226) :); (Tropic.Lin.finish q11 q21 true q18 true (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3)))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Lin.plus _ _ _ _ _ q223 _ q227) 0 (@Tropic.checked q11 q21 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 _ q18) (@And.left _ _ (@Q_large _))) :) :);
       have q230 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q229) (Tropic.Step.cmp_z _ _ _ _ q39) :); have q233 := (fun (q26 : Tropic.Promo q11 true q17 q8) => have q166 := (fun (q27 : Tropic.Cmp q11 q28 q18 q8) =>
       have q37 := (Tropic.Step.promo_intro _ _ _ _ q27 (Tropic.Step.promo_sign _ _ _ _ q26) :); have q40 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q37) (Tropic.Step.cmp_z _ _ _ _ q39) :);
       have q41 := (Tropic.Step.prod_nz q11 q3 q8 q9 rfl (Tropic.Step.cmp_z _ _ _ _ q36) q40 :); have q42 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q21 15 q3 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) _ _
       (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) rfl q41 :); have q43 := (Tropic.Mag.ofUnit _ _ q30 _ (Tropic.Mag.negUnit _ _ _ q42) :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q35 4) _ q43 :);
       have q74 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q37) (Tropic.Step.cmp_z _ _ _ _ q39)
       (Tropic.Mag.twoMark q11 q30) :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q21 q83 _ (Tropic.Mag.negUnit _ _ _ q42)) _ q91 :); have q107 := (Tropic.Mag.weak _ _ _ q28 _ _
       (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q37) (Tropic.Step.cmp_z _ _ _ _ q39) (Tropic.Mag.twoMark q11 q83) :); have q142 := (fun
       (q80 : Tropic.Promo q11 true q9 q5) => have q81 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q41 :); have q82 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q21 15 q3 35 rfl rfl) _ _
       (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl) rfl q81 :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q21 _ _ (Tropic.Mag.ofOne _ _ _ q34)) _
       (Tropic.Mag.ofUnit _ _ q83 _ q82) :); have q108 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q80) q41
       (Tropic.Mag.twoMark q11 q83) :); have q127 := (fun (q122 : Tropic.Good q11 true true q4) => have q126 := (Tropic.Step.prod_sign q11 q3 q4 q5 rfl false true (Classical.byContradiction q125) q122 :);
       (Tropic.Step.promo_sign _ _ _ _ q80 q126 :) :); have q129 := (fun (q109 : (¬Tropic.Cmp q11 q28 q4 (Playhouse.bar q2 ^ 2) :)) => have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q85 q109) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q117 q119) :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 35 10)) q116 _ q120 :); (Tropic.Lin.finish q11 q21 true q4 true (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.Pack.spot (Nat.pow 35 13)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q121) 0 (@Tropic.checked q11 q21 _ 35 rfl rfl) q127 :) :); have q132 := (fun (q130 : Tropic.Good q11 false false q4) =>
       Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q80) q41 (Tropic.Step.prod_right q11 q3 q4 q5 rfl q130) :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 7 q4 35 rfl rfl) _ _ q85
       (Classical.byContradiction q129) q132 (Tropic.Mag.twoMark q11 q83) :); have q134 := (Tropic.Mag.plus _ _ _ _ q107 _ (Tropic.Mag.plus _ _ _ _ q108 _ q133) :); have q135 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q92) _
       (Tropic.Mag.plus _ _ _ _ q106 _ q134) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ q34 _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) q39 q48 _ q135 (@Tropic.checked q11 q21 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q136 q140) :) :); have q143 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q21 16 q5 35 rfl rfl) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 16))) q143 :); have q155 := (fun (q153 : ¬Tropic.Good q11 true false q8) => Tropic.Step.promo_sign _ _ _ _ q37 (Tropic.Step.sign_cover _ _ q153) :); have q156 := (Tropic.Step.prod_sign q11 q3 q8 q9 rfl false false
       (Classical.byContradiction q125) (Classical.byContradiction q155) :); have q158 := (fun (q152 : Tropic.Good q11 true true q9) => Tropic.Step.prod_nz q11 q3 q8 q9 rfl (Tropic.Step.cmp_z _ _ _ _ q36) q40
       (Tropic.Step.sign_zero _ _ q156 q152) :); have q160 := (fun (q75 : ¬Tropic.Cmp q11 q28 q9 q14) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) q75 :);
       have q150 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) q149 8 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 25)) q148 _ q150 :); (Tropic.Lin.finish q11 q21 true q9 true
       (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 35 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 24))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 26)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1))) 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))) 8))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q151) 0
       (@Tropic.checked q11 q21 _ 35 rfl rfl) q158 :) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q21 17 q9 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 26 q14 35 rfl rfl) (Classical.byContradiction q160) q41
       (Tropic.Mag.twoMark q11 q30) :); have q162 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q74 _ q161) :); have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) _ q162 :);
       have q164 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q50) _ q163 :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q21 27 _ 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 15 q3 35 rfl rfl)
       (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q19))) q33 _ q164 (@Tropic.checked q11 q21 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q165 :) :); have q231 := (Tropic.Step.cmp_link _ q28 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q26) q230 :); have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) _ _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) q166 q231 _ (@Tropic.Mag.plus q11 q21 q28 _
       (@Tropic.Mag.weak q11 q21 q28 q28 q18 _ (Tropic.spot_intro q11 q21 6 q18 35 rfl rfl) q17 _ (Tropic.spot_intro q11 q21 4 q17 35 rfl rfl) (Classical.byContradiction q229) (Tropic.Step.cmp_z _ _ _ _ q39)
       (@Tropic.Mag.rootMark q11 q28)) _ (@Tropic.Mag.weak q11 q21 q28 q28 q17 _ (Tropic.spot_intro q11 q21 4 q17 35 rfl rfl) q8 _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q26) q230
       (@Tropic.Mag.rootMark q11 q28))) (@Tropic.checked q11 q21 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q232 :) :); have q234 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q21 3 q8 35 rfl rfl) q233 :);
       have q238 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) q234 _ q237 :); have q242 := (fun (q239 : Tropic.Good q11 true false q17) => have q240 := (Tropic.Step.sign_zero _ _ q239 (@Iff.mp _ _
       (@Tropic.Op.leSub q11 q8 q12) (@And.right _ _ (@Playhouse.tape q2 qi1))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q229) (Tropic.Step.cmp_z _ _ _ _ q39) q240 :) :);
       (Tropic.Lin.finish q11 q21 true q17 false (Tropic.Pack.spot (Nat.pow 35 4)) (@Tropic.spot_intro _ _ 4 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 0)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 1)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))) 2))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q238) 0
          (@Tropic.checked q11 q21 _ 35 rfl rfl) q242 :)
     exact Classical.byContradiction q244)
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S), Scenery.Curtained P.toScenery → ∀ {f : Flyer P.toScenery} {k : P.U}, Flyer.Print f (P.item k).sku
     (Scenery.tix P.toScenery) → (∀ (a : Scenery.Path P.toScenery), Nat.cast P.dial.n * (Flyer.span f a - Scenery.fold P.toScenery) + Nat.cast (nat_lit 4) ≤ Nat.cast P.dial.n * Dial.width P.dial) → Production.Audible P
     (Production.Panel.lot F k) (Production.Panel.bull F) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q15 := Input.shapes (Playhouse.input q5 z.v)
      let q24 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)
      have q25 := thePanel._proof_3 q5 z.v
      have q26 := piPresent q5 z.v
      have q27 := thePanel._proof_6 q5 z.v
      let q57 := fixed ℝ
      let q58 : (Hy ℝ) := hnatCast (Playhouse.n q5)
      have q61 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q62 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n q5)
      let q83 := Playhouse.widthTape q5
      have q98 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
      have q99 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
      have q100 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
      have q134 := fun (q107 : ShelfModel.Stage) => have q132 := (fun (q108 : ShelfModel.Sample → Production) (q109 : Rep q107 q6 q108) => have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push q107 (PUnit.{1}) _ q4 _ _ _ q108 (@Transfer.Prog.models_empty q107) q109) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i =>
        Production.frame (q108 i)) (@Transfer.Prog.models_empty q107) q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q111 :); have q131 := (fun (q113 : Reidx q107) (q114 : (i : ShelfModel.Sample) → Shape
        (Production.frame (q108 (q113.run i))).g) (q115 : Rep q113.stage (String z).val q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q108 (q113.run i))
        (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q109 q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((Playhouse.wire q5 z.v z.r).val) _ q114 q116 q115 :);
        have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q117 :); have q130 := (fun (q119 : Reidx q113.stage) (q120 : (i : ShelfModel.Sample) → Production.Panel (q108 (q113.run (q119.run i))) (q114
        (q119.run i))) (q121 : @Rep (@Reidx.stage (@Reidx.stage q107 q113) q119) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q108 (@Reidx.run q107 q113 (@Reidx.run
        (@Reidx.stage q107 q113) q119 i))) (q114 (@Reidx.run (@Reidx.stage q107 q113) q119 i))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) q120) =>
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q108 (q113.run (q119.run i))) (@Transfer.Prog.models_empty q119.stage) (Rep.reidx (Rep.reidx q109 q113) q119) :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q114 (q119.run i)) q122 (@Rep.reidx _ q15 _ _ q114 q115 q119) :);
        have q124 := (@Transfer.Prog.models_push.{2, 1} q119.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2
        (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) (fun i => ⟨⟨PUnit.unit, q108 (q113.run (q119.run i))⟩, q114 (q119.run i)⟩) q120 q123 q121 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _
        ((feed z).f) _ (fun i => Production.frame (q108 (q113.run (q119.run i)))) (@Transfer.Prog.models_empty q119.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q119.stage) (Rep.reidx (Rep.reidx q109 q113) q119))) :); have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _
        (@Transfer.Prog.models_push _ _ _ q24 _ _ _ q120 q123 q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q120 i)) q125 q126 :);
        have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Voice ρ.2) _ _ q127 :); have q129 := (@Transfer.Prog.fits.{2, 1} q119.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Voice (Production.Panel.Sock ρ.2)) (fun ρ => Production.Panel.bull ρ.2) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27)) (Horn z
        (Sock z)) (fun i => ⟨⟨⟨PUnit.unit, q108 (q113.run (q119.run i))⟩, q114 (q119.run i)⟩, q120 i⟩) q124 q128 :); (Transfer.doneBase q119.stage _ q129 :) :); (Transfer.discharge _ _ _ _ _ q118 q130 :) :);
        (Transfer.discharge _ _ q15 _ _ q112 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q107 (Type 2) Production) q132 :)
      have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q156 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q155 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
        (String z).val q13) => have q153 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q152 := (fun
        (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q16) q21) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) q22) =>
        have q150 := (fun (q28 : Reidx q21.stage) (q29 : ∀ (i : ShelfModel.Sample), q22 (q28.run i) = q22 (q28.run i)) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run i)))))) (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Scenery.Curtained ρ.2.toScenery) _ _ q30 :); have q149 := (fun (q32 : Reidx q28.stage) (q33 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run i))))))).toScenery) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run i))))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q32) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q34 :); have q94 := (Rep.reidx
        (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q28) q32 :); have q147 := (fun (q36 : Reidx q32.stage) (q37 : (i : ShelfModel.Sample) → Flyer (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q32.run (q36.run i)))))))).toScenery) (q38 : Rep q36.stage f q37) => have q39 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q12) q16) q21) q28) q32) q36 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run i))))))))
        (@Transfer.Prog.models_empty q36.stage) q39 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q40 :); have q145 := (fun (q42 : Reidx q36.stage) (q43 : (i : ShelfModel.Sample) → (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q32.run (q36.run (q42.run i))))))))).U) (q44 : Rep q42.stage k q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run
        (q42.run i))))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ _ _ q39 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts q5) _ f _ (fun i => q37 (q42.run i)) q45
        (Rep.reidx q38 q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.U) (Playhouse.Tickets q5) _ k _ q43 q46 q44 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku
        (Scenery.tix ρ.1.1.2.toScenery)) _ _ q47 :); have q97 := (Rep.reidx (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ _ (@Rep.reidx _ q24 _ _ q22 q23 q28) q32) q36) q42 :); have q144 := (fun (q49 : Reidx q42.stage)
        (q50 : ∀ (i : ShelfModel.Sample), Flyer.Print (q37 (q42.run (q49.run i))) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run i)))))))))).item (q43 (q49.run i))).sku (Scenery.tix (q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run i)))))))))).toScenery)) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run
        (q36.run (q42.run (q49.run i)))))))))) (@Transfer.Prog.models_empty q49.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q39 q42) q49) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Path ρ.2.toScenery) _ _ q51 :); have q89 : (∀ (q53 : NSA.Obj.El (Playhouse.Path q5)) (q54 : Reidx q49.stage) (q55 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run
                                                  (q42.run (q49.run (q54.run i))))))))))).toScenery), Rep q54.stage (α := fun (i : ShelfModel.Sample) => Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run
                                                  (q49.run (q54.run i))))))))))).toScenery) q53 q55 → Transfer.Tr q54.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun
                                                  (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q57
                                                  (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q57 Transfer.Prog.empty (q58 * (Advert.width f q53 - Playhouse.fold q5) + OfNat.ofNat (nat_lit 4))) (q58 * q83))) fun
                                                  (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                  (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n * (Flyer.span (q37 (q42.run (q49.run
                                                  (q54.run i)))) (q55 i) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).toScenery) + Nat.cast (OfNat.ofNat
                                                  (nat_lit 4)))) (Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n * Dial.width (q2 (q7.run (q12.run (q16.run (q21.run
                                                  (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk
                                                  (β := fun (ρ : Unit) => ℝ) () (Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n * (Flyer.span (q37 (q42.run (q49.run
                                                  (q54.run i)))) (q55 i) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).toScenery) + Nat.cast (OfNat.ofNat
                                                  (nat_lit 4)))) (Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n * Dial.width (q2 (q7.run (q12.run (q16.run (q21.run
                                                  (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial)) : ℝ)) := (fun (q53 : NSA.Obj.El (Playhouse.Path q5)) (q54 : Reidx q49.stage)
        (q55 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).toScenery) (q56 : Rep q54.stage q53 q55) =>
        let q59 := (Advert.width f q53 - Playhouse.fold q5 :); let q60 := (q58 * q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run
        (q42.run (q49.run (q54.run i))))))))))) (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q39 q42) q49) q54) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q6) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run
        (q54.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q54.stage) q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf q6)) _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (Playhouse.n q5) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n) (@Transfer.Prog.models_empty q54.stage) q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q58 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n)
        (@Transfer.Prog.models_empty q54.stage) (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q67) :); have q69 := (@instSubHy._proof_1 ℝ Real.instSub (Advert.width f q53) (Playhouse.fold q5) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))) (@Transfer.Prog.models_empty q54.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q39 q42) q49) q54) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts q5) _ f _ (fun i => q37 (q42.run (q49.run (q54.run i)))) q70 (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f _ (Rep.reidx q38 q42) q49) q54) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) (Playhouse.Path q5) _ q53 _ q55 q71 q56 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Advert.width._proof_1 q5 f q53) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (Advert.width f q53) _ (fun i => Flyer.span (q37 (q42.run (q49.run (q54.run i)))) (q55 i))
        (@Transfer.Prog.models_empty q54.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 q5) _ q70 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (Playhouse.fold q5) _ (fun i =>
        Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).toScenery) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q59 _ (fun i => Flyer.span
        (q37 (q42.run (q49.run (q54.run i)))) (q55 i) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).toScenery) q68 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q76) :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q58 q59) _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ q60 _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n * (Flyer.span (q37 (q42.run (q49.run (q54.run i)))) (q55 i) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run
        (q54.run i))))))))))).toScenery)) (@Transfer.Prog.models_empty q54.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ 4 _ (fun i => Nat.cast 4) q79 (@Transfer.tr_std q54.stage ℝ (Nat.cast 4)) :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q60 4) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (q60 + 4) _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial.n * (Flyer.span (q37 (q42.run (q49.run (q54.run i)))) (q55 i) - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run
        (q54.run i))))))))))).toScenery) + Nat.cast 4) (@Transfer.Prog.models_empty q54.stage) q81 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.widthTape._proof_1 q5) _ q70 :); have q85 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q57 _ q83 _ (fun i => Dial.width (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial) q68 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q58 q83) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q57 _ (q58 * q83) _ (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run
        (q54.run i))))))))))).dial.n * Dial.width (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q54.run i))))))))))).dial) q82 q86 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q87 :) :);
        have q90 := (@Transfer.tr_all q49.stage (Playhouse.Path q5) (fun i => Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run i)))))))))).toScenery) (fun a =>
        q58 * (Advert.width f a - Playhouse.fold q5) + 4 ≤ q58 * q83) (fun i a => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run i)))))))))).dial.n * (Flyer.span (q37 (q42.run
        (q49.run i))) a - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run i)))))))))).toScenery) + Nat.cast 4 ≤ Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run
        (q42.run (q49.run i)))))))))).dial.n * Dial.width (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run i)))))))))).dial) q52 q89 :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q94 q36) q42) q49 :);
        have q143 := (fun (q91 : Reidx q49.stage) (q92 : ∀ (i : ShelfModel.Sample) (a : Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))).toScenery), Nat.cast (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))).dial.n * (Flyer.span (q37 (q42.run (q49.run (q91.run i)))) a - Scenery.fold (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run
        (q36.run (q42.run (q49.run (q91.run i))))))))))).toScenery) + Nat.cast 4 ≤ Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))).dial.n * Dial.width (q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))).dial) => have q93 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))) (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q39 q42) q49) q91) :); have q96 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))) q93 (Rep.reidx q95 q91) :); have q101 := (Rep.reidx
        (Rep.reidx q97 q49) q91 :); have q102 := (@Transfer.Prog.models_push.{2, 1} q91.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q98) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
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
        (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q99) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q100) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))⟩, q13 (q16.run (q21.run (q28.run (q32.run (q36.run
        (q42.run (q49.run (q91.run i))))))))⟩) (fun i => q22 (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))) q96 (Rep.reidx (Rep.reidx q97 q49) q91) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
        (Sock._proof_1 z) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q22 (q28.run (q32.run (q36.run (q42.run
        (q49.run (q91.run i)))))))) q93 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z k) _ (@Transfer.Prog.models_push _ _ _ _ _ k _ _ q102 (@Rep.reidx _ _ _ k _ (@Rep.reidx _ _ _ k q43 q44 q49) q91)) :);
        have q106 := (@Transfer.Prog.models_push q91.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z (Sock z)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Sock z).val) (lot z k) (fun i => ⟨⟨PUnit.unit, q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))⟩, Production.Panel.Sock (q22 (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i)))))))⟩) (fun i => Production.Panel.lot (q22
        (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))) (q43 (q49.run (q91.run i)))) q104 q105 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q134) _
        (@Transfer.Prog.models_push _ _ _ q24 _ _ _ _ q96 q101) :); have q136 := (@Transfer.Prog.models_push q91.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2)
        (fun ρ => Voice ρ.1.2) (Horn z (Sock z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z (Sock z)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Sock z).val) (lot z k)) (bull z) (fun i =>
        ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))))))⟩, Production.Panel.Sock (q22 (q28.run (q32.run (q36.run (q42.run (q49.run
        (q91.run i)))))))⟩, Production.Panel.lot (q22 (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run i))))))) (q43 (q49.run (q91.run i)))⟩) (fun i => Production.Panel.bull (q22 (q28.run (q32.run (q36.run (q42.run (q49.run
        (q91.run i)))))))) q106 q135 :); have q137 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Audible ρ.1.1.1.2 ρ.1.2 ρ.2) _ _ q136 :);
        have q141 : (∀ (q138 : ShelfModel.Sample), Production.Audible (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run q138))))))))))) (Production.Panel.lot (q22 (q28.run (q32.run (q36.run
          (q42.run (q49.run (q91.run q138))))))) (q43 (q49.run (q91.run q138)))) (Production.Panel.bull (q22 (q28.run (q32.run (q36.run (q42.run (q49.run (q91.run q138))))))))) := (fun (q138 : ShelfModel.Sample) => let q139 := (q28.run
        (q32.run (q36.run (q42.run (q49.run (q91.run q138))))) :); (q0 _ (q13 (q16.run (q21.run q139))) (q22 q139) (q33 (q36.run (q42.run (q49.run (q91.run q138))))) (q50 (q91.run q138)) (q92 q138) :) :); have q142 := (Transfer.finish
        (Audible z (lot z k) (bull z)) _ q137 q141 :); (Transfer.doneBase q91.stage _ q142 :) :); (Transfer.dischargeProof _ _ _ l _ q90 q143 :) :); (Transfer.dischargeProof _ _ _ h _ q48 q144 :) :); (Transfer.discharge _ _
        (Playhouse.Tickets q5) _ _ q41 q145 :) :); (Transfer.discharge _ _ (Playhouse.Adverts q5) _ _ q35 q147 :) :); (Transfer.dischargeProof _ _ _ cover _ q31 q149 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q150 :) :); (Transfer.discharge _ _ _ _ _ q20 q152 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q153 :) :);
        (Transfer.discharge _ _ q15 _ _ q11 q155 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q158 :)
      exact Transfer.doneClose _ _ q160); clear k f b h cover l; intro P S F cover f k h l)
  exact F.audible cover h l

end Run

end OAI.NumberTheory.EllipticRank.Casting
