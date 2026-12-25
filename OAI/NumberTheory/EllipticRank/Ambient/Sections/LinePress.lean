-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.Concertino
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Listener
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.BoxOffice
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits
public import OAI.NumberTheory.EllipticRank.HX.ZoneImage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot

namespace Run
variable (z : Run)

abbrev Double := Knobs.prod (K := z.feed.knobs) z.Sock z.Sock

/-- Tickets together (cf. `Production.Panel.duo`). -/
abbrev duet (k l : z.Ticket) : z.Pool z.Double := z.combine (z.lot k) (z.lot l)

lemma feed_duet (k l : z.Ticket) : z.Feed (z.duet k l) :=
  (z.feed_lot k).combine (z.feed_lot l)

set_option maxHeartbeats 4000000 in
/-- Add first (here spool) plus mixed second (chosen spool). -/
def smash (a : z.Path) (M : z.cfg.intGrid) :
    z.Via z.Double z.String := @Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Scenery.Path
      (delta% (delta% (delta% ρ.1).1).2).toScenery) × Matrix ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch
      (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ℤ) (fun ρ => Shape.Hom (Production.Panel.Twin (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (fun
      (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Scenery.Path (delta% (delta% (delta% ρ.1).1).2).toScenery) × Matrix
      ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ℤ) =>
      @Production.Panel.zip (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Sum.inl (Scenery.Pad
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery) (Scenery.Pad (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery) (@OfNat.ofNat (Scenery.Pad
      (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery) (nat_lit 0) (@Fin.instOfNat (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).pad (((fun hpb0 => (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    exact Scenery.pad_pos hpb0.fst.fst.fst.fst.snd.toScenery))) : ∀ (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Scenery.Path (delta% (delta% (delta% ρ.1).1).2).toScenery) × Matrix ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ℤ), NeZero (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).pad) ρ) (nat_lit 0)))) (delta% (delta% ρ.1).2) (delta% ρ.2)) (@Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Scenery.Path (delta% (delta% (delta% ρ.1).1).2).toScenery) (fun ρ => Matrix ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ((delta% (delta% (delta% (delta% ρ.1).1).1).2).L × Arch (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) ℤ) (Params.intGrid (cfg z)) (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Scenery.Path (delta% (delta% (delta% ρ.1).1).2).toScenery) (Playhouse.Path z.toPlayhouse) (@Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v z.r).1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (String z).1)) (@thePanel.match_1 (fun x => NSA.Obj.El (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v x).1)))) z.r (fun _ => Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Production.Panel (delta% ρ.2) (Production.Rim (delta% ρ.2))) (fun ρ => Production.soloPanel (delta% ρ.2)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (Playhouse.wire z.toPlayhouse z.v Rack.solo).1))) (by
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
                                    exact thePanel._proof_6 z.toPlayhouse z.v))))) a) M) (Input.Map (feed z) (Double z) (String z)) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    let q4 := z.toPlayhouse
                                    let q5 := q4.p
                                    let q12 := Input.shapes (Playhouse.input q4 z.v)
                                    have q19 := thePanel._proof_3 q4 z.v
                                    have q20 := piPresent q4 z.v
                                    have q21 := thePanel._proof_6 q4 z.v
                                    have q44 := Input.pairShape._proof_1 (feed z) ((Sock z).val) ((Sock z).val)
                                    have q61 := fun (q1 : ShelfModel.Stage) => have q59 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1
                                      ((Playhouse.showing q4 z.v).p)) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                      (fixed Frame) _ ((Playhouse.input q4 z.v).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q6 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q7 :);
                                      have q58 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q9.run i))).g) (q11 : Rep q9.stage (String z).val q10) => have q13 := (Transfer.Prog.models_push _
                                      (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Shape
                                      (Production.frame ρ.2).g) q12 _ ((Playhouse.wire q4 z.v z.r).val) _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q14 :); have q57 := (fun
                                      (q16 : Reidx q9.stage) (q17 : (i : ShelfModel.Sample) → Production.Panel (q2 (q9.run (q16.run i))) (q10 (q16.run i))) (q18 : @Rep (@Reidx.stage (@Reidx.stage q1 q9) q16) (Transfer.Prog.readType (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                      (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) =>
                                      Production.Panel (q2 (@Reidx.run q1 q9 (@Reidx.run (@Reidx.stage q1 q9) q16 i))) (q10 (@Reidx.run (@Reidx.stage q1 q9) q16 i))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType
                                      (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                      (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q19) fun (_ : Unit) =>
                                      Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                      (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
                                      fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite
                                      (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                      Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun
                                      (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2
                                      (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g)
                                      (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
                                      (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
                                      (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)
                                      (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun
                                      (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2
                                      (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                      (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun
                                      (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun
                                      (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production)
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                      (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun
                                      (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat)
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El
                                      (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                      (Playhouse.wire z.toPlayhouse z.v Rack.big))) q20) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
                                      Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                      Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
                                      (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                      (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q21) q17) => have q55 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q9.run (q16.run (q22.run i)))).toScenery)
                                      (q24 : Rep q22.stage a q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q5 _ (fun i => q2 (q9.run (q16.run (q22.run i))))
                                      (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q22) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q25 :);
                                      have q27 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf q5) _ (fun i => (q2 (q9.run (q16.run (q22.run i)))).toScenery) (@Transfer.Prog.models_empty q22.stage) q26 :);
                                      have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q9.run (q16.run
                                      (q22.run i)))).L) (@Transfer.Prog.models_empty q22.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf q5)) _ q27 :); have q31 := (Transfer.Prog.models_push _
                                      (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q9.run (q16.run (q22.run i)))).toStationField) q29 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix
                                      (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q31 :); have q53 := (fun (q33 : Reidx q22.stage) (q34 : (i : ShelfModel.Sample) → Matrix ((q2 (q9.run (q16.run (q22.run (q33.run i))))).L × Arch (q2
                                      (q9.run (q16.run (q22.run (q33.run i))))).K) ((q2 (q9.run (q16.run (q22.run (q33.run i))))).L × Arch (q2 (q9.run (q16.run (q22.run (q33.run i))))).K) ℤ) (q35 : Rep q33.stage M q34) =>
                                      have q36 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q16) q22) q33 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _ (fun i => q2 (q9.run (q16.run
                                      (q22.run (q33.run i))))) (@Transfer.Prog.models_empty q33.stage) q36 :); have q38 := (Rep.reidx (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ q10 q11 q16) q22) q33 :);
                                      have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q12 _ ((String z).val) _ (fun i => q10 (q16.run (q22.run (q33.run i)))) q37 q38 :); have q40 := (Rep.reidx
                                      (@Rep.reidx _ _ _ _ q17 q18 q22) q33 :); have q41 := (@Transfer.Prog.models_push.{2, 1} q33.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
                                      Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
                                      ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty q5)
                                      (Playhouse.wire q4 z.v z.r).val)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                      (fixed Production) Transfer.Prog.empty q5) (String z).val) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                      (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                      (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
                                      Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q19) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) =>
                                      ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                      Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                      (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
                                      Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2))
                                      (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))
                                      (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
                                      (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) =>
                                      Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
                                      Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2))
                                      (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma
                                      (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                      (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) =>
                                      Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p)
                                      (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
                                      (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
                                      (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
                                      (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
                                      (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q20) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
                                      (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) =>
                                      Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q21) (fun i => ⟨⟨PUnit.unit, q2 (q9.run (q16.run (q22.run (q33.run i))))⟩, q10 (q16.run (q22.run
                                      (q33.run i)))⟩) (fun i => q17 (q22.run (q33.run i))) q39 (Rep.reidx (@Rep.reidx _ _ _ _ q17 q18 q22) q33) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.1.2.toScenery)
                                      (Playhouse.Path q4) _ a _ (fun i => q23 (q33.run i)) q41 (@Rep.reidx _ _ _ a q23 q24 q33) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K)
                                      (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) (Params.intGrid (cfg z)) _ M _ q34 q42 q35 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _
                                      (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q39 q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q9.run (q16.run (q22.run
                                      (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q4 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                      (@Transfer.Prog.models_empty q33.stage) q36)) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q17 (q22.run
                                      (q33.run i)))) q46 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes (feed z)) _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q17 (q22.run
                                      (q33.run i)))) q47 q45 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _ ((Double z).val) _ (fun i => Shape.prod (Production.Panel.Sock (q17 (q22.run
                                      (q33.run i)))) (Production.Panel.Sock (q17 (q22.run (q33.run i))))) q46 (Transfer.Prog.rep_read _ _ _ _ _ q44 _ q48) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes
                                      (feed z)) _ ((String z).val) _ (fun i => q10 (q16.run (q22.run (q33.run i)))) q49 q38 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q50 :);
                                      have q52 := (@Transfer.Prog.fits.{2, 0} q33.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
                                      (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Scenery.Path ρ.1.1.2.toScenery) × Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) (fun ρ => Shape.Hom
                                      (Production.Panel.Twin ρ.1.1.2) ρ.1.1.1.2) (fun ρ => Production.Panel.zip ρ.1.1.2 (Sum.inl 0) ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                                      fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Scenery.Path ρ.1.1.2.toScenery) (fun (ρ : @Sigma (@Sigma (@Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
                                      fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Scenery.Path ρ.1.1.2.toScenery) => Matrix (Prod ρ.1.1.1.2.L (@Arch ρ.1.1.1.2.K ρ.1.1.1.2.field))
                                      (Prod ρ.1.1.1.2.L (@Arch ρ.1.1.1.2.K ρ.1.1.1.2.field)) Int) (Params.intGrid (cfg z)) (Transfer.Prog.push (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Scenery.Path ρ.1.1.2.toScenery) (Playhouse.Path z.toPlayhouse) (Transfer.Prog.push (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                      (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun
                                      (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El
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
                                      (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q19) fun (_ : Unit) =>
                                      Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
                                      (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
                                      fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite
                                      (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
                                      Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun
                                      (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2
                                      (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g)
                                      (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
                                      (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery)
                                      (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2)
                                      (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun
                                      (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
                                      Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2
                                      (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
                                      (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
                                      (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
                                      (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
                                      (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun
                                      (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun
                                      (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production)
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                      (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun
                                      (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat)
                                      (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El
                                      (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                      (Playhouse.wire z.toPlayhouse z.v Rack.big))) q20) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
                                      Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) =>
                                      Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
                                      (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
                                      (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
                                      (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q21)) a) M) (Input.Map (feed z) (Double z) (String z)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q16.run (q22.run (q33.run i))))⟩, q10 (q16.run (q22.run
                                      (q33.run i)))⟩, q17 (q22.run (q33.run i))⟩, q23 (q33.run i)⟩, q34 i⟩) q43 q51 :); (Transfer.doneBase q33.stage _ q52 :) :); (Transfer.discharge _ _ (Params.intGrid (cfg z)) _ _ q32 q53 :) :);
                                      (Transfer.discharge _ _ (Playhouse.Path q4) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ _ _
                                      (Rep.reidx q3 q9) q16))) q55 :) :); (Transfer.discharge _ _ _ _ _ q15 q57 :) :); (Transfer.discharge _ _ q12 _ _ q8 q58 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q59 :)
                                    exact Transfer.doneClose _ _ q61))

set_option maxHeartbeats 4000000 in
lemma smash_eq (a M) :
    z.smash a M = (Knobs.add (K := z.feed.knobs) z.String).comp
      (z.pull.prod ((z.motor.strut M).comp (z.spool a))) := by
  rw [z.panel_strut]
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) (a : Scenery.Path P.toScenery) (M : Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ), Production.Panel.zip F (Sum.inl 0) a M = (LinearMap.fst
     (Grid.𝕜 (Production.frame P).g) S.Sig S.Sig + LinearMap.snd (Grid.𝕜 (Production.frame P).g) S.Sig S.Sig) ∘ₗ LinearMap.prod (Production.Panel.spool F (Sum.inl 0) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame P).g)
     (Production.Panel.Sock F).Sig (Production.Panel.Sock F).Sig) ((Production.Panel.strut F M ∘ₗ Production.Panel.spool F a) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame P).g) (Production.Panel.Sock F).Sig (Production.Panel.Sock F).Sig) from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q10 := Playhouse.input q5 z.v
      let q16 := Input.shapes q10
      let q17 : (Input.Reg q10) := String z
      let q26 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6
      let q27 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q16 q26 (Playhouse.wire q5 z.v z.r).val)
      have q28 := thePanel._proof_3 q5 z.v
      have q29 := piPresent q5 z.v
      have q30 := thePanel._proof_6 q5 z.v
      let q31 := thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q16 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun
        (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q26 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun
        (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.solo)))) q28) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery)
        (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g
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
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6)
        (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q16
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12)))))
        (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big))) q29) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big)))) q30
      let q39 := Playhouse.Path q5
      let q42 := sceneOf q6
      let q52 := Params.intGrid (cfg z)
      let q88 := Input.shapes (feed z)
      let q89 := (Sock z).val
      have q106 := fun (q53 : ShelfModel.Stage) => have q104 := (fun (q54 : ShelfModel.Sample → Production) (q55 : Rep q53 q6 q54) => have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push q53 (PUnit.{1}) _ q4 _ _ _ q54 (@Transfer.Prog.models_empty q53) q55) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q10.f _ (fun i => Production.frame (q54 i))
        (@Transfer.Prog.models_empty q53) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q57 :); have q103 := (fun (q59 : Reidx q53) (q60 : (i : ShelfModel.Sample) → Shape (Production.frame (q54
        (q59.run i))).g) (q61 : Rep q59.stage q17.val q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q54 (q59.run i)) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q55 q59) :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ ((Playhouse.wire q5 z.v z.r).val) _ q60 q62 q61 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q63 :);
        have q102 := (fun (q65 : Reidx q59.stage) (q66 : (i : ShelfModel.Sample) → Production.Panel (q54 (q59.run (q65.run i))) (q60 (q65.run i))) (q67 : Rep q65.stage q31 q66) => have q100 := (fun (q68 : Reidx q65.stage)
        (q69 : (i : ShelfModel.Sample) → Scenery.Path (q54 (q59.run (q65.run (q68.run i)))).toScenery) (q70 : Rep q68.stage a q69) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q59) q65) q68 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q54 (q59.run (q65.run (q68.run i)))) (@Transfer.Prog.models_empty q68.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q42 _ (fun i => (q54 (q59.run (q65.run (q68.run i)))).toScenery) (@Transfer.Prog.models_empty q68.stage) q73 :);
        have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q54 (q59.run (q65.run (q68.run i)))).L)
        (@Transfer.Prog.models_empty q68.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q54 (q59.run (q65.run (q68.run i)))).toStationField) q76
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_1 q42) _ q74) :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q77 :); have q99 := (fun (q79 : Reidx q68.stage)
        (q80 : (i : ShelfModel.Sample) → Matrix ((q54 (q59.run (q65.run (q68.run (q79.run i))))).L × Arch (q54 (q59.run (q65.run (q68.run (q79.run i))))).K) ((q54 (q59.run (q65.run (q68.run (q79.run i))))).L × Arch (q54 (q59.run (q65.run
        (q68.run (q79.run i))))).K) ℤ) (q81 : Rep q79.stage M q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q54 (q59.run (q65.run (q68.run (q79.run i)))))
        (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q71 q79) :); have q83 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ q60 q61 q65) q68) q79 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Shape
        (Production.frame ρ.2).g) q16 _ q17.val _ (fun i => q60 (q65.run (q68.run (q79.run i)))) q82 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 _ q31 _ (fun i => q66 (q68.run (q79.run i))) q84
        (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 q66 q67 q68) q79) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.1.2.toScenery) q39 _ a _ (fun i => q69 (q79.run i)) q85
        (@Rep.reidx _ q39 _ a q69 q70 q79) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) q52 _ M _ q80 q86 q81 :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ q27 _ _ _ _ q84 (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 q66 q67 q68) q79)) :); have q91 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q54 (q59.run (q65.run (q68.run (q79.run i)))))) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1
        ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q71 q79))) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q88 _ q89 _
        (fun i => Production.Panel.Sock (q66 (q68.run (q79.run i)))) q91 q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q88 _ q89 _ (fun i => Production.Panel.Sock (q66 (q68.run (q79.run i)))) q92 q90 :);
        have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) q89 q89) _ q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q88 _ ((Double z).val) _ (fun i => Shape.prod (Production.Panel.Sock
        (q66 (q68.run (q79.run i)))) (Production.Panel.Sock (q66 (q68.run (q79.run i))))) q91 q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q88 _ q17.val _ (fun i => q60 (q65.run (q68.run
        (q79.run i)))) q95 q83 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q96 :); have q98 := (@Transfer.Prog.fits q79.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Scenery.Path ρ.1.1.2.toScenery) × Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) (fun ρ => Shape.Hom (Production.Panel.Twin ρ.1.1.2) ρ.1.1.1.2)
        (fun ρ => Production.Panel.zip ρ.1.1.2 (Sum.inl 0) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Scenery.Path ρ.1.1.2.toScenery)
        (fun ρ => Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) q52 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ =>
        Scenery.Path ρ.1.1.2.toScenery) q39 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Shape (Production.frame ρ.2).g) q16 q26 q17.val) q31) a) M) (Input.Map (feed z) (Double z) q17) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q54 (q59.run (q65.run (q68.run (q79.run i))))⟩, q60 (q65.run (q68.run (q79.run i)))⟩, q66 (q68.run
        (q79.run i))⟩, q69 (q79.run i)⟩, q80 i⟩) q87 q97 :); (Transfer.doneBase q79.stage _ q98 :) :); (Transfer.discharge _ _ q52 _ _ q78 q99 :) :); (Transfer.discharge _ _ q39 _ _ (@Transfer.Prog.rep_readType _ _ _ q26 _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q55 q59) q65))) q100 :) :); (Transfer.discharge _ _ _ _ _ q64 q102 :) :);
        (Transfer.discharge _ _ q16 _ _ q58 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 2) Production) q104 :)
      let q115 : (Input.Reg (feed z)) := @Knobs.prod (@Sig.toKnobs (feed z).G (Input.sig (feed z))) (Sock z) (Sock z)
      let q116 : (Input.Reg (feed z)) := @Knobs.prod (Input.knobs (feed z)) q17 q17
      let q117 : (Input.Reg (Playhouse.input q5 z.v)) := Chassis.w (Playhouse.chassis q5 z.v z.r)
      let q118 := Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) q52
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q16 q26 q17.val) q31) M
      let q119 := Input.Map (feed z) q17 q17
      have q159 := fun (q120 : ShelfModel.Stage) => have q157 := (fun (q121 : ShelfModel.Sample → Production) (q122 : Rep q120 q6 q121) => have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push q120 (PUnit.{1}) _ q4 _ _ _ q121 (@Transfer.Prog.models_empty q120) q122) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q10.f _ (fun i => Production.frame (q121 i))
        (@Transfer.Prog.models_empty q120) q123 :); have q125 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q124 :); have q156 := (fun (q126 : Reidx q120) (q127 : (i : ShelfModel.Sample) → Shape (Production.frame (q121
        (q126.run i))).g) (q128 : Rep q126.stage q17.val q127) => have q129 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q121 (q126.run i)) (@Transfer.Prog.models_empty q126.stage) (Rep.reidx q122 q126) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ ((Playhouse.wire q5 z.v z.r).val) _ q127 q129 q128 :); have q131 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) _ _ q130 :); have q155 := (fun (q132 : Reidx q126.stage) (q133 : (i : ShelfModel.Sample) → Production.Panel (q121 (q126.run (q132.run i))) (q127 (q132.run i))) (q134 : Rep q132.stage q31 q133) =>
        have q135 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q42 _ (fun i => (q121 (q126.run (q132.run i))).toScenery) (@Transfer.Prog.models_empty q132.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q132.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q122 q126) q132))) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.L) _ _ q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q121 (q126.run (q132.run i))).L) (@Transfer.Prog.models_empty q132.stage) q136 :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q121 (q126.run (q132.run i))).toStationField) q137 (@Transfer.Prog.rep_read _ _ _ _ _ _
        (snapshot._proof_1 q42) _ q135) :); have q139 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q138 :); have q154 := (fun (q140 : Reidx q132.stage)
        (q141 : (i : ShelfModel.Sample) → Matrix ((q121 (q126.run (q132.run (q140.run i)))).L × Arch (q121 (q126.run (q132.run (q140.run i)))).K) ((q121 (q126.run (q132.run (q140.run i)))).L × Arch (q121 (q126.run (q132.run
        (q140.run i)))).K) ℤ) (q142 : Rep q140.stage M q141) => have q143 := (Rep.reidx (Rep.reidx (Rep.reidx q122 q126) q132) q140 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q121 (q126.run
        (q132.run (q140.run i)))) (@Transfer.Prog.models_empty q140.stage) q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ q17.val _ (fun i => q127 (q132.run (q140.run i))) q144
        (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ q127 q128 q132) q140) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 _ q31 _ (fun i => q133 (q140.run i)) q145
        (@Rep.reidx _ q27 _ q31 q133 q134 q140) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) q52 _ M _ q141 q146 q142 :);
        have q148 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q121 (q126.run (q132.run (q140.run i))))) (@Transfer.Prog.models_empty q140.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q140.stage) q143)) :); have q149 := (Rep.reidx
        (@Rep.reidx _ q16 _ _ q127 q128 q132) q140 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q88 _ q17.val _ (fun i => q127 (q132.run (q140.run i))) q148 q149 :); have q151 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.2.g) q88 _ q17.val _ (fun i => q127 (q132.run (q140.run i))) q150 q149 :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q151 :); have q153 := (@Transfer.Prog.fits q140.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.2) (fun ρ =>
        Production.Panel.strut ρ.1.2 ρ.2) q118 q119 (fun i => ⟨⟨⟨⟨PUnit.unit, q121 (q126.run (q132.run (q140.run i)))⟩, q127 (q132.run (q140.run i))⟩, q133 (q140.run i)⟩, q141 i⟩) q147 q152 :); (Transfer.doneBase q140.stage _ q153 :) :);
        (Transfer.discharge _ _ q52 _ _ q139 q154 :) :); (Transfer.discharge _ _ _ _ _ q131 q155 :) :); (Transfer.discharge _ _ q16 _ _ q125 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 (Type 2) Production) q157 :)
      have q160 := Transfer.doneClose _ _ q159
      let q161 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (fun ρ =>
        Shape.Hom ρ.1.1.2 ρ.1.1.2) (fun ρ => Production.Panel.strut ρ.1.2 ρ.2) q118 q119 q160
      let q162 := Knobs.Arr.comp q161 (spool z a)
      let q163 := Knobs.Arr.prod (pull z) q162
      have q164 := @Input.knobs._proof_3 (feed z) q115 q116 q17 (@Knobs.add (Input.knobs (feed z)) q17) q163
      have q165 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
      have q166 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
      have q167 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
      have q175 := Input.pairShape._proof_1 (feed z) q17.val q17.val
      have q179 := Input.instAddElMap._proof_1 (feed z) q116 q17 (@Knobs.fst (Input.knobs (feed z)) q17 q17) (@Knobs.snd (Input.knobs (feed z)) q17 q17)
      let q181 := Input.Map (feed z) q116 q17
      let q188 := @Knobs.fst ((Input.sig (feed z)).toKnobs) (Sock z) (Sock z)
      let q189 := @Knobs.Arr.comp ((Input.sig (feed z)).toKnobs) q115 (Sock z) q17 q162 (@Knobs.snd ((Input.sig (feed z)).toKnobs) (Sock z) (Sock z))
      have q190 := @Input.knobs._proof_5 (feed z) q17 q17 q115 (Knobs.Arr.comp (pull z) q188) q189
      have q191 := @Input.knobs._proof_3 (feed z) q115 (Sock z) q17 (pull z) q188
      have q192 := Performance.instZeroElPad._proof_2 (Playhouse.showing q5 View.high)
      let q202 := Input.Map (feed z) q115 (Sock z)
      let q204 := Input.Map (feed z) q115 q17
      have q208 := @Input.knobs._proof_3 (feed z) q115 (Sock z) q17 q162 (@Knobs.snd ((Input.sig (feed z)).toKnobs) (Sock z) (Sock z))
      have q209 := @Input.knobs._proof_3 q10 (Sock z) q117 q117 q161 (spool z a)
      have q240 := fun (q1 : ShelfModel.Stage) => have q238 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q236 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q10.f _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q11 :); have q235 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q13.run i)))).g) (q15 : Rep q13.stage q17.val q14) => have q233 := (fun (q18 : Reidx q13.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q14 (q18.run i) = q14 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q13.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage)
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q18) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q14 (q18.run i)) q20
        (@Rep.reidx _ q16 _ _ q14 q15 q18) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q21 :); have q232 := (fun (q23 : Reidx q18.stage) (q24 : (i : ShelfModel.Sample) → Production.Panel (q2
        (q7.run (q13.run (q18.run (q23.run i))))) (q14 (q18.run (q23.run i)))) (q25 : Rep q23.stage q31 q24) => have q230 := (fun (q32 : Reidx q23.stage) (q33 : ∀ (i : ShelfModel.Sample), q24 (q32.run i) = q24 (q32.run i)) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q13.run (q18.run (q23.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q13) q18) q23) q32) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q34 :); have q229 := (fun (q36 : Reidx q32.stage)
        (q37 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run i))))))).toScenery) (q38 : Rep q36.stage a q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _
        (fun i => q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run i))))))) (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q18) q23) q32) q36) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q42 _ (fun i => (q2 (q7.run
        (q13.run (q18.run (q23.run (q32.run (q36.run i))))))).toScenery) (@Transfer.Prog.models_empty q36.stage) q41 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q43 :); have q45 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run i))))))).L) (@Transfer.Prog.models_empty q36.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_1 q42) _ q43 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q7.run (q13.run (q18.run (q23.run (q32.run
        (q36.run i))))))).toStationField) q45 q46 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q47 :); have q109 := (Rep.reidx (@Rep.reidx _ q16 _ _ _
        (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ q14 q15 q18) q23) q32) q36 :); have q228 := (fun (q49 : Reidx q36.stage) (q50 : (i : ShelfModel.Sample) → Matrix ((q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i)))))))).L × Arch (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i)))))))).K) ((q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i)))))))).L × Arch (q2 (q7.run (q13.run (q18.run (q23.run
        (q32.run (q36.run (q49.run i)))))))).K) ℤ) (q51 : Rep q49.stage M q50) => have q107 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q7) q13) q18) q23) q32) q36) q49 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))
        (@Transfer.Prog.models_empty q49.stage) q107 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ q17.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q108
        (Rep.reidx q109 q49) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 _ q31 _ (fun i => q24 (q32.run (q36.run (q49.run i)))) q110 (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _
        (@Rep.reidx _ q27 _ q31 q24 q25 q32) q36) q49) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.1.2.toScenery) q39 _ a _ (fun i => q37 (q49.run i)) q111 (@Rep.reidx _ q39 _ a q37 q38 q49) :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) q52 _ M _ q50 q112 q51 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q106) _ q113 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q27 _ (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q16 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q26 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.solo)))) q165) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
        (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
        (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
        (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape
        (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
        (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
        (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat
        (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) q16 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12)
        (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big))) q166) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big)))) q167) _ (fun i => q24 (q32.run (q36.run (q49.run i)))) q110
        (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 _ (@Rep.reidx _ q27 _ q31 q24 q25 q32) q36) q49) :); have q169 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))) (@Transfer.Prog.models_empty q49.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q49.stage) q107)) :); have q171 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.2.g) q88 _ q89 _ (fun i => Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) q170 q169 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q88 _ q89 _ (fun i => Production.Panel.Sock (q24
        (q32.run (q36.run (q49.run i))))) q171 q169 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) q89 q89) _ q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q88 _ q115.val _
        (fun i => Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))) q170 q173 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ q175 _
        (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ q170 (Rep.reidx q109 q49)) (Rep.reidx q109 q49)) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q88 _ q116.val _
        (fun i => Shape.prod (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i))))))) q174 q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q88 _ q17.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q177 (Rep.reidx q109 q49) :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 (feed z) q17 q17) _
        (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ q170 (Rep.reidx q109 q49)) (Rep.reidx q109 q49)) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q88 _ q116.val _
        (fun i => Shape.prod (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i))))))) q170 q176 :); have q183 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q88 _ q17.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q182 (Rep.reidx q109 q49) :); have q184 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q181 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q116.val) q17.val) (@Knobs.fst (Input.knobs (feed z)) q17 q17) (fun i =>
        ⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) (q14 (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g) (q14 (q18.run (q23.run
        (q32.run (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig) q183 q180 :); have q185 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 (feed z) q17 q17) _
        (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ q170 (Rep.reidx q109 q49)) (Rep.reidx q109 q49)) :); have q186 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q181 (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
        (fun ρ => Shape.Hom ρ.1.2 ρ.2) q181 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88
        (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q116.val) q17.val) (@Knobs.fst (Input.knobs (feed z)) q17 q17)) (@Knobs.snd (Input.knobs (feed z)) q17 q17) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) (q14 (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g) (q14 (q18.run (q23.run (q32.run
        (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g) (q14
        (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig) q184 q185 :); have q187 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q181 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q116.val) q17.val) (@Knobs.add (Input.knobs (feed z)) q17) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))⟩, Shape.prod (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) (q14
        (q18.run (q23.run (q32.run (q36.run (q49.run i))))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))))).g) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig + LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run
        (q32.run (q36.run (q49.run i))))))))).g) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig) q178 (Transfer.Prog.rep_read _ _ _ _ _ q179 _ q186) :);
        have q193 := (Transfer.Prog.rep_read _ _ _ _ _ q192 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q49.stage) q107) :); have q194 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) (Playhouse.Pod q5) _ 0 _ (fun i => 0) q108 q193 :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.stepIn._proof_1 q5 0) _ q194 :); have q196 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => Scenery.Path ρ.1.1.2.toScenery) q39 (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) q27 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) q17)) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q16 q26 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q26 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.solo)))) q165) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
        (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape
        (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun
        (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
        (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape
        (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape
        (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2)
        (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2 (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof
        (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq
        (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat
        (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) q16 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q26 (EjN (@OfNat.ofNat Nat (nat_lit 12)
        (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big))) q166) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) q16 q26 (@Subtype.val (NSA.Obj.El q16) (fun (a : NSA.Obj.El q16) => Input.Active q10 a) (Playhouse.wire q5 z.v Rack.big)))) q167)) (Playhouse.here q5) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run (q18.run
        (q23.run (q32.run (q36.run (q49.run i)))))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, q24 (q32.run (q36.run (q49.run i)))⟩) (fun i => Sum.inl 0) q168 q195 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _
        (spool._proof_1 z (Playhouse.here q5)) _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q88 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) q174 q169 :);
        have q199 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q88 _ q17.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q198 (Rep.reidx q109 q49) :); have q200 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) q17) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q89) q17.val) (pull z) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2
        (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.Sock
        (q24 (q32.run (q36.run (q49.run i))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩) (fun i => Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (Sum.inl 0)) q199 q197 :);
        have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 (feed z) (Sock z) (Sock z)) _ (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ q170 q169) q169) :);
        have q203 := (@Transfer.Prog.models_push q49.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q202
        (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) q17) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q89) q17.val) (pull z)) q188 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2
        (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.Sock
        (q24 (q32.run (q36.run (q49.run i))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (Sum.inl 0)⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2
        (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig) q200 q201 :);
        have q205 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q88 _ q17.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q174 (Rep.reidx q109 q49) :); have q206 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.1.2.g) q88 _ q17.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q205 (Rep.reidx q109 q49) :); have q207 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q204 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q17.val) q17.val) (Knobs.Arr.comp (pull z) q188) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, q14 (q18.run
        (q23.run (q32.run (q36.run (q49.run i)))))⟩) (fun i => Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (Sum.inl 0) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))))).g) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig) q206 (Transfer.Prog.rep_read _ _ _ _ _ q191 _ q203) :);
        have q210 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ q10.f _ (fun i => Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))) (@Transfer.Prog.models_empty q49.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q49.stage) q107)) :);
        have q211 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) q210 q169 :); have q212 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape ρ.1.2.g) q16 _ q117.val _ (fun i => q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q211 (Rep.reidx q109 q49) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q16 _ q117.val _ (fun i => q14
        (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) q212 (Rep.reidx q109 q49) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map q10 q117 q117) _ q161 _ (fun i => Production.Panel.strut (q24
        (q32.run (q36.run (q49.run i)))) (q50 i)) q213 (@Transfer.Prog.rep_read _ _ _ _ q118 q119 q160 _ (@Transfer.Prog.models_push _ _ _ q52 _ M _ q50 q111 q51)) :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (spool._proof_1 z a) _
        (@Transfer.Prog.models_push _ _ _ q39 _ a _ _ q168 (@Rep.reidx _ q39 _ a q37 q38 q49)) :); have q216 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map q10 (Sock z) q117) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map q10 q117 q117) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q16 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q16 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty q10.f) q89) q117.val) q117.val) q161) (spool z a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2
        (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, q14 (q18.run (q23.run (q32.run
        (q36.run (q49.run i)))))⟩, Production.Panel.strut (q24 (q32.run (q36.run (q49.run i)))) (q50 i)⟩) (fun i => Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (q37 (q49.run i))) q214 q215 :);
        have q217 := (@Transfer.Prog.models_push q49.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) q17) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q89) q17.val) q162 (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run
        (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.Sock (q24
        (q32.run (q36.run (q49.run i))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩) (fun i => Production.Panel.strut (q24 (q32.run (q36.run (q49.run i)))) (q50 i) ∘ₗ Production.Panel.spool (q24 (q32.run (q36.run
        (q49.run i)))) (q37 (q49.run i))) q199 (Transfer.Prog.rep_read _ _ _ _ _ q209 _ q216) :); have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 (feed z) (Sock z) (Sock z)) _
        (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q88 _ _ _ _ q170 q169) q169) :); have q219 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q202 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map (feed z) (Sock z) q17) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q89) q17.val) q162) (@Knobs.snd ((Input.sig (feed z)).toKnobs) (Sock z)
        (Sock z)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24
        (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.strut (q24 (q32.run (q36.run (q49.run i))))
        (q50 i) ∘ₗ Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (q37 (q49.run i))⟩) (fun i => LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g)
        (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig) q217 q218 :); have q220 := (@Transfer.Prog.models_push q49.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q204 (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q204 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ =>
        Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q17.val) q17.val) (Knobs.Arr.comp (pull z) q188)) q189 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i)))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, q14 (q18.run
        (q23.run (q32.run (q36.run (q49.run i)))))⟩, Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (Sum.inl 0) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run
        (q49.run i))))))))).g) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig⟩) (fun i => (Production.Panel.strut (q24 (q32.run (q36.run (q49.run i))))
        (q50 i) ∘ₗ Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (q37 (q49.run i))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g)
        (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig) q207 (Transfer.Prog.rep_read _ _ _ _ _ q208 _ q219) :);
        have q221 := (@Transfer.Prog.models_push q49.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map
        (feed z) q115 q116) (@Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape ρ.1.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q181 (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape ρ.1.1.2.g) q88 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q88 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q88 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q115.val) q116.val) q17.val) (@Knobs.add (Input.knobs (feed z)) q17)) q163 (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))⟩, Shape.prod (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))) (Production.Panel.Sock (q24 (q32.run (q36.run
        (q49.run i)))))⟩, Shape.prod (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i))))))⟩, q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))⟩, LinearMap.fst (Grid.𝕜
        (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run
        (q49.run i)))))).Sig + LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run i)))))).Sig (q14 (q18.run (q23.run
        (q32.run (q36.run (q49.run i)))))).Sig⟩) (fun i => LinearMap.prod (Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (Sum.inl 0) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run
        (q36.run (q49.run i))))))))).g) (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig) ((Production.Panel.strut (q24 (q32.run (q36.run (q49.run i))))
        (q50 i) ∘ₗ Production.Panel.spool (q24 (q32.run (q36.run (q49.run i)))) (q37 (q49.run i))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run i))))))))).g)
        (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run i))))).Sig)) q187 (Transfer.Prog.rep_read _ _ _ _ _ q190 _ q220) :); have q222 := (Transfer.tr_eq _ _
        (smash z a M) (@Knobs.Arr.comp (Input.knobs (feed z)) q115 q116 q17 (@Knobs.add (Input.knobs (feed z)) q17) q163) _ _ q114 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q221) :);
        have q226 : (∀ (q223 : ShelfModel.Sample), Production.Panel.zip (q24 (q32.run (q36.run (q49.run q223)))) (Sum.inl 0) (q37 (q49.run q223)) (q50 q223) = (LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run
          (q32.run (q36.run (q49.run q223))))))))).g) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run q223)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run q223)))))).Sig + LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run
          (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run q223))))))))).g) (q14 (q18.run (q23.run (q32.run (q36.run (q49.run q223)))))).Sig (q14 (q18.run (q23.run (q32.run (q36.run (q49.run q223)))))).Sig) ∘ₗ LinearMap.prod
          (Production.Panel.spool (q24 (q32.run (q36.run (q49.run q223)))) (Sum.inl 0) ∘ₗ LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run q223))))))))).g) (Production.Panel.Sock (q24
          (q32.run (q36.run (q49.run q223))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run q223))))).Sig) ((Production.Panel.strut (q24 (q32.run (q36.run (q49.run q223)))) (q50 q223) ∘ₗ Production.Panel.spool (q24 (q32.run
          (q36.run (q49.run q223)))) (q37 (q49.run q223))) ∘ₗ LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q7.run (q13.run (q18.run (q23.run (q32.run (q36.run (q49.run q223))))))))).g) (Production.Panel.Sock (q24 (q32.run (q36.run
          (q49.run q223))))).Sig (Production.Panel.Sock (q24 (q32.run (q36.run (q49.run q223))))).Sig)) := (fun (q223 : ShelfModel.Sample) => let q224 := (q18.run (q23.run (q32.run (q36.run (q49.run q223)))) :); (q0 (q2 (q7.run
        (q13.run q224))) (q14 q224) (q24 (q32.run (q36.run (q49.run q223)))) (q37 (q49.run q223)) (q50 q223) :) :); (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q222 q226) :) :); (Transfer.discharge _ _ q52 _ _ q48 q228 :) :);
        (Transfer.discharge _ _ q39 _ _ q35 q229 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q24 q24 q25 q25) q230 :) :); (Transfer.discharge _ _ _ _ _ q22 q232 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q16 _ _ _ q14 q14 q15 q15) q233 :) :); (Transfer.discharge _ _ q16 _ _ q12 q235 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q236 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q238 :)
      exact Transfer.doneClose _ _ q240); clear a M; intro P S F a M)
  rfl

/-- Log-radius budget (before dividing by n). -/
def Scored (M : z.cfg.intGrid) (u : ℝˢ) : Prop :=
  @Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Matrix ((delta% (delta% (delta% ρ.1).1).2).L × Arch
    (delta% (delta% (delta% ρ.1).1).2).K) ((delta% (delta% (delta% ρ.1).1).2).L × Arch (delta% (delta% (delta% ρ.1).1).2).K) ℤ) × ℝ) (fun ρ => Production.Panel.Budgeted (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (@Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) × Matrix ((delta% (delta% (delta% ρ.1).1).2).L × Arch
    (delta% (delta% (delta% ρ.1).1).2).K) ((delta% (delta% (delta% ρ.1).1).2).L × Arch (delta% (delta% (delta% ρ.1).1).2).K) ℤ) (fun ρ => ℝ) (fixed ℝ) (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) × Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun ρ => Matrix ((delta% (delta% (delta% ρ.1).1).2).L × Arch (delta% (delta% (delta% ρ.1).1).2).K) ((delta% (delta% (delta% ρ.1).1).2).L × Arch
    (delta% (delta% (delta% ρ.1).1).2).K) ℤ) (Params.intGrid (cfg z)) (@Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Production.Panel (delta% (delta% ρ.1).2) (delta% ρ.2))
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
       exact thePanel._proof_6 z.toPlayhouse z.v))))) M) u)

variable [PrismAPI] [z.toPlayhouse.OffBook]

/-- Thus axis joined with mixed spool zone is itself image from two-ticket input. -/
lemma smash_rc (x k a M) :
    (z.rc (z.duet (z.cubeKey x) k)).image (z.smash a M) =
      z.axis x ⊔ ((z.cable k).image (z.spool a)).image (z.motor.strut M) := by
  rw [smash_eq,duet,z.rc_combine (z.feed_lot _) (z.feed_lot _),
    Zone.image_comp,Zone.image_prod,Zone.image_comp]
  rfl

lemma cube_print {x} (hx : z.Size x) : (z.cube x).Print (z.cubeKey x) :=
  (z.cube_keeps z.v hx).stamp

omit [PrismAPI] [z.toPlayhouse.OffBook] in
lemma cube_width (x) : (z.cube x).width z.here = x := by
  rw [Advert.width_here, Playhouse.cube,Playhouse.card_x]

set_option maxHeartbeats 4000000 in
/-- If second width plus normalized mix budget fits (to precision), the joint image
dimension obeys first-width ceiling. Apply ordinary zip entropy cap and size-image law. -/
lemma crash_limit {x} (hx : z.Size x)
    {g : Advert z.toPlayhouse} {k} (t : g.Print k) {a M u} (b : z.Scored M u)
    (cover : g.width a + u/z.n ≤ₐ[z.G.v] x) :
    (z.axis x ⊔ ((z.cable k).image (z.spool a)).image (z.motor.strut M)).dim ≤
      z.base.unit * z.G.res x := by
  have h : z.heard (z.duet (z.cubeKey x) k) (z.smash a M) ≤
      z.strings * (max x (g.width a + u/z.n) + 3/(z.n : ℝˢ)) := by
    have c := z.curtain
    have r := z.score
    have p := z.cube_print hx
    have w := z.cube_width x
    have n := hx.1
    (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {x : ℝ} (capture : Nonempty P.U), Flyer.Print (Flyer.single P.toScenery default x 0 0) (P.item (Program.index P.toProgram
       (Flyer.single P.toScenery default x 0 0) x 0)).sku (Scenery.tix P.toScenery) → ∀ {g : Flyer P.toScenery} {k : P.U}, Flyer.Print g (P.item k).sku
       (Scenery.tix P.toScenery) → ∀ {M : Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ} {u : ℝ}, Production.Panel.Budgeted F M u → Scenery.Curtained P.toScenery → Score (Theater.P (Scenery.theater P.toScenery)) P.K0 → Flyer.span
       (Flyer.single P.toScenery default x 0 0) (Sum.inl 0) = x → 0 ≤ x → ∀ {a : Scenery.Path P.toScenery}, Production.heardEnt P (Bundle.prod (Production.Panel.lot F (Program.index P.toProgram (Flyer.single P.toScenery default x 0 0) x 0))
       (Production.Panel.lot F k)) (Production.Panel.zip F (Sum.inl 0) a M) ≤ Nat.cast (Nat.card F.T) * (max x (Flyer.span g a + u / Nat.cast P.dial.n) + Nat.cast 3 / Nat.cast P.dial.n) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 := fixed Production
        let q5 := z.toPlayhouse
        let q6 := q5.p
        let q15 := Input.shapes (Playhouse.input q5 z.v)
        let q24 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6
        let q25 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
          (Production.frame ρ.2).g) q15 q24 (Playhouse.wire q5 z.v z.r).val)
        have q26 := thePanel._proof_3 q5 z.v
        have q27 := piPresent q5 z.v
        have q28 := thePanel._proof_6 q5 z.v
        let q29 := thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
          (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun
          (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24 (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
          (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun
          (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.solo)))) q26) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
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
          (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat)
          (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
          (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active
          (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q27) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
          (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun
          (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q28
        let q34 := fixed ℝ
        let q40 := (Playhouse.high q5).k
        let q41 := NF.Gal q40
        let q42 := (Playhouse.high q5).L
        let q46 := sceneOf q6
        let q49 := fixed Scenery
        let q52 := fixed StationField
        let q55 := GermKit.U.standard Type
        let q62 := Playhouse.Adverts q5
        let q63 := Playhouse.cube q5 x
        have q65 := Advert.index._proof_2 q63 x 0 (@Playhouse.opened _ qi1 qi2)
        have q67 := @Playhouse.opened _ qi1 qi2
        let q71 := Playhouse.Tickets q5
        let q72 := Playhouse.cubeKey q5 x
        let q102 := Params.intGrid (cfg z)
        have q124 := @Advert.width._proof_1 q5 q63 (Playhouse.here q5)
        have q145 := Performance.instZeroElPad._proof_2 (Playhouse.showing q5 View.high)
        let q149 := Playhouse.Path q5
        let q165 := duet z q72 k
        have q166 := @heard._proof_1 z (Double z) (String z) q165 (smash z a M)
        let q167 := Input.shapes (feed z)
        let q168 := (Sock z).val
        have q174 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_1 z
        have q175 := OAI.NumberTheory.EllipticRank.Casting.Run.sock_vol._proof_4 z
        have q176 := OAI.NumberTheory.EllipticRank.Casting.Run.Voices._proof_3 z
        have q184 := @Input.prodOre._proof_2 (feed z) (Sock z) (Sock z) (lot z q72) (lot z k)
        have q268 := fun (q217 : ShelfModel.Stage) => have q266 := (fun (q218 : ShelfModel.Sample → Production) (q219 : Rep q217 q6 q218) => have q220 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
          (@Transfer.Prog.models_push q217 (PUnit.{1}) _ q4 _ _ _ q218 (@Transfer.Prog.models_empty q217) q219) :); have q221 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i =>
          Production.frame (q218 i)) (@Transfer.Prog.models_empty q217) q220 :); have q222 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q221 :); have q265 := (fun (q223 : Reidx q217) (q224 : (i : ShelfModel.Sample) → Shape
          (Production.frame (q218 (q223.run i))).g) (q225 : Rep q223.stage (String z).val q224) => have q226 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q218 (q223.run i))
          (@Transfer.Prog.models_empty q223.stage) (Rep.reidx q219 q223) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((Playhouse.wire q5 z.v z.r).val) _ q224 q226 q225 :);
          have q228 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q227 :); have q264 := (fun (q229 : Reidx q223.stage) (q230 : (i : ShelfModel.Sample) → Production.Panel (q218 (q223.run (q229.run i))) (q224
          (q229.run i))) (q231 : Rep q229.stage q29 q230) => have q262 := (fun (q232 : Reidx q229.stage) (q233 : (i : ShelfModel.Sample) → Scenery.Path (q218 (q223.run (q229.run (q232.run i)))).toScenery) (q234 : Rep q232.stage a q233) =>
          have q235 := (Rep.reidx (Rep.reidx (Rep.reidx q219 q223) q229) q232 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q218 (q223.run (q229.run (q232.run i))))
          (@Transfer.Prog.models_empty q232.stage) q235 :); have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q49 _ q46 _ (fun i => (q218 (q223.run
          (q229.run (q232.run i)))).toScenery) (@Transfer.Prog.models_empty q232.stage) q237 :); have q239 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q238 :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Type) q55 _
          ((cfg z).L) _ (fun i => (q218 (q223.run (q229.run (q232.run i)))).L) (@Transfer.Prog.models_empty q232.stage) q239 :); have q241 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ ((cfg z).k) _ (fun i => (q218 (q223.run
          (q229.run (q232.run i)))).toStationField) q240 (@Transfer.Prog.rep_read _ _ _ _ _ q52 (snapshot._proof_1 q46) _ q238) :); have q242 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K)
          (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q241 :); have q261 := (fun (q243 : Reidx q232.stage) (q244 : (i : ShelfModel.Sample) → Matrix ((q218 (q223.run (q229.run (q232.run (q243.run i))))).L × Arch (q218 (q223.run (q229.run (q232.run
          (q243.run i))))).K) ((q218 (q223.run (q229.run (q232.run (q243.run i))))).L × Arch (q218 (q223.run (q229.run (q232.run (q243.run i))))).K) ℤ) (q245 : Rep q243.stage M q244) => have q246 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ q5.p _ (fun i => q218 (q223.run (q229.run (q232.run (q243.run i))))) (@Transfer.Prog.models_empty q243.stage) (Rep.reidx q235 q243) :); have q247 := (Rep.reidx (@Rep.reidx _ q15 _ _ _
          (@Rep.reidx _ q15 _ _ q224 q225 q229) q232) q243 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q224 (q229.run (q232.run (q243.run i)))) q246 q247 :);
          have q249 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 _ q29 _ (fun i => q230 (q232.run (q243.run i))) q248 (@Rep.reidx _ q25 _ q29 _ (@Rep.reidx _ q25 _ q29 q230 q231 q232) q243) :);
          have q250 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.1.2.toScenery) q149 _ a _ (fun i => q233 (q243.run i)) q249 (@Rep.reidx _ q149 _ a q233 q234 q243) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Matrix
          (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) q102 _ M _ q244 q250 q245 :); have q252 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ (@Transfer.Prog.models_push _ _ _ q25 _ _ _ _ q248
          (@Rep.reidx _ q25 _ q29 _ (@Rep.reidx _ q25 _ q29 q230 q231 q232) q243)) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q218 (q223.run (q229.run (q232.run
          (q243.run i)))))) (@Transfer.Prog.models_empty q243.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
          (@Transfer.Prog.models_empty q243.stage) (Rep.reidx q235 q243))) :); have q254 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q167 _ q168 _ (fun i => Production.Panel.Sock (q230 (q232.run (q243.run i)))) q253 q252 :);
          have q255 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q167 _ q168 _ (fun i => Production.Panel.Sock (q230 (q232.run (q243.run i)))) q254 q252 :); have q256 := (Transfer.Prog.rep_read _ _ _ _ _
          (Input.pairShape._proof_1 (feed z) q168 q168) _ q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q167 _ ((Double z).val) _ (fun i => Shape.prod (Production.Panel.Sock (q230 (q232.run (q243.run i))))
          (Production.Panel.Sock (q230 (q232.run (q243.run i))))) q253 q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q167 _ ((String z).val) _ (fun i => q224 (q229.run (q232.run (q243.run i)))) q257 q247 :);
          have q259 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q258 :); have q260 := (@Transfer.Prog.fits q243.stage ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
          (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Scenery.Path ρ.1.1.2.toScenery) × Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) (fun ρ => Shape.Hom (Production.Panel.Twin ρ.1.1.2) ρ.1.1.1.2)
          (fun ρ => Production.Panel.zip ρ.1.1.2 (Sum.inl 0) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Scenery.Path ρ.1.1.2.toScenery)
          (fun ρ => Matrix (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) q102 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ =>
          Scenery.Path ρ.1.1.2.toScenery) q149 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Shape (Production.frame ρ.2).g) q15 q24 (String z).val) q29) a) M) (Input.Map (feed z) (Double z) (String z)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q218 (q223.run (q229.run (q232.run (q243.run i))))⟩, q224 (q229.run (q232.run
          (q243.run i)))⟩, q230 (q232.run (q243.run i))⟩, q233 (q243.run i)⟩, q244 i⟩) q251 q259 :); (Transfer.doneBase q243.stage _ q260 :) :); (Transfer.discharge _ _ q102 _ _ q242 q261 :) :); (Transfer.discharge _ _ q149 _ _
          (@Transfer.Prog.rep_readType _ _ _ q24 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q219 q223) q229))) q262 :) :);
          (Transfer.discharge _ _ _ _ _ q228 q264 :) :); (Transfer.discharge _ _ q15 _ _ q222 q265 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q217 (Type 2) Production) q266 :)
        let q278 : (Hy ℝ) := hnatCast (Playhouse.n q5)
        let q279 := u / q278
        let q280 := Advert.width g a + q279
        let q281 := max x q280
        have q282 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
        let q283 := 3 / q278
        let q284 := q281 + q283
        have q285 := @instMulHy._proof_1 ℝ Real.instMul (strings z) q284
        have q286 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (Voices z))
        have q290 := @instAddHy._proof_1 ℝ Real.instAdd (Advert.width g a) q279
        have q297 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv u q278
        have q301 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n q5)
        have q310 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 3 q278
        have q354 := fun (q1 : ShelfModel.Stage) => have q352 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q350 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
          have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
          have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
          have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q349 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
          (String z).val q13) => have q347 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2
          (q7.run (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
          ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q346 := (fun
          (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : Rep q21.stage q29 q22) => have q344 := (fun (q30 : Reidx q21.stage)
          (q31 : ∀ (i : ShelfModel.Sample), q22 (q30.run i) = q22 (q30.run i)) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run i))))))
          (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q30) :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Nonempty ρ.2.U) _ _ q35 :);
          have q342 := (fun (q32 : ShelfModel.Sample → ℝ) (q33 : Rep q30.stage x q32) => have q340 := (fun (q37 : Reidx q30.stage) (q38 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q7.run (q12.run (q16.run (q21.run (q30.run
          (q37.run i))))))).U) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q30) q37) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _
          (fun i => default) q39 (@Transfer.tr_std q37.stage Stamp default) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _ (fun i => q32 (q37.run i)) q43 (Rep.reidx q33 q37) :); have q45 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q34 _ 0 _ (fun i => 0) q44 (@Transfer.tr_std q37.stage ℝ 0) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i)))))))
          (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q30) q37) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 q6) _ q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q49 _ q46 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toScenery)
          (@Transfer.Prog.models_empty q37.stage) q48 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q46) _ q50 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ q40 _ (fun i => (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toStationField) (@Transfer.Prog.models_empty q37.stage) q51 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q53 :);
          have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q55 _ q41 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).K/ℚ)) (@Transfer.Prog.models_empty q37.stage) q54 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q55 _ q42 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).L) q56 (@Transfer.Prog.rep_readType _ _ _ _ _ q50) :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ q40 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toStationField) q57 q51 :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.instZeroElArrMat._proof_1 q40 q41 q42) _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Playhouse.Col q5) _ 0 _ (fun i => 0) q45 q59 :);
          have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default x 0 0) _ q60 :); have q64 := (@Transfer.Prog.models_push q37.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q62 q24 q63
          (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toScenery default (q32 (q37.run i)) 0 0) q39 q61 :);
          have q66 := (@Transfer.Prog.models_assumeProof q37.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q24 (@Playhouse.opened _ qi1 qi2) (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run
          (q37.run i))))))⟩) q38 q39 :); have q68 := (@Transfer.Prog.models_push q37.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) q62 (Transfer.Prog.assumeProof
          ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q24 q67) q63 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))⟩, q38 i⟩) (fun i => Flyer.single (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toScenery default (q32 (q37.run i)) 0 0) q66 q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _ (fun i => q32 (q37.run i)) q68 (Rep.reidx q33 q37) :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ 0 _ (fun i => 0) q69 (@Transfer.tr_std q37.stage ℝ 0) :); have q73 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
          (fun ρ => ρ.1.2.U) q71 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q62 q24 q63) q72 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))⟩, Flyer.single (q2
          (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toScenery default (q32 (q37.run i)) 0 0⟩) (fun i => Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toProgram (Flyer.single (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run i))))))).toScenery default (q32 (q37.run i)) 0 0) (q32 (q37.run i)) 0) q64 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q70) :); have q74 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q73 :); have q107 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q30) q37 :); have q339 := (fun
          (q75 : Reidx q37.stage) (q76 : ∀ (i : ShelfModel.Sample), Flyer.Print (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run i)))))))).toScenery default (q32 (q37.run (q75.run i))) 0 0) ((q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run i)))))))).item (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run i)))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run
          (q30.run (q37.run (q75.run i)))))))).toScenery default (q32 (q37.run (q75.run i))) 0 0) (q32 (q37.run (q75.run i))) 0)).sku (Scenery.tix (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run i)))))))).toScenery)) =>
          have q77 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q30) q37) q75 :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run i)))))))) (@Transfer.Prog.models_empty q75.stage) q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Flyer ρ.2.toScenery) _ _ q78 :); have q338 := (fun (q80 : Reidx q75.stage) (q81 : (i : ShelfModel.Sample) → Flyer (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run i))))))))).toScenery)
          (q82 : Rep q80.stage g q81) => have q110 := (Rep.reidx (@Rep.reidx _ q25 _ q29 _ (@Rep.reidx _ q25 _ q29 _ (@Rep.reidx _ q25 _ q29 q22 q23 q30) q37) q75) q80 :); have q126 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q37) q75) q80 :);
          have q336 := (fun (q83 : Reidx q80.stage) (q84 : (i : ShelfModel.Sample) → (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run i)))))))))).U) (q85 : Rep q83.stage k q84) =>
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run i)))))))))) (@Transfer.Prog.models_empty q83.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q77 q80) q83) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q62 _ g _ (fun i => q81 (q83.run i)) q86 (Rep.reidx q82 q83) :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2.U) q71 _ k _ q84 q87 q85 :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Print ρ.1.2 (ρ.1.1.2.item ρ.2).sku (Scenery.tix ρ.1.1.2.toScenery)) _ _ q88 :);
          have q108 := (Rep.reidx (Rep.reidx (Rep.reidx q107 q75) q80) q83 :); have q335 := (fun (q90 : Reidx q83.stage) (q91 : ∀ (i : ShelfModel.Sample), Flyer.Print (q81 (q83.run (q90.run i))) ((q2 (q7.run (q12.run (q16.run (q21.run
          (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run i))))))))))).item (q84 (q90.run i))).sku (Scenery.tix (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run i))))))))))).toScenery)) =>
          have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run i))))))))))) (@Transfer.Prog.models_empty q90.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q77 q80) q83) q90) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) q49 _ q46 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run i))))))))))).toScenery) (@Transfer.Prog.models_empty q90.stage) q93 :);
          have q95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q55 _ ((cfg z).L) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run i))))))))))).L) (@Transfer.Prog.models_empty q90.stage) q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ ((cfg z).k) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run
          (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run i))))))))))).toStationField) q96 (@Transfer.Prog.rep_read _ _ _ _ _ q52 (snapshot._proof_1 q46) _ q94) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix
          (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q97 :); have q334 := (fun (q99 : Reidx q90.stage) (q100 : (i : ShelfModel.Sample) → Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run i)))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run i)))))))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run (q99.run i)))))))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run i)))))))))))).K) ℤ) (q101 : Rep q99.stage M q100) =>
          have q105 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q77 q80) q83) q90) q99 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run
          (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run i)))))))))))) (@Transfer.Prog.models_empty q99.stage) q105 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Shape
          (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run i)))))))))) q106 (Rep.reidx (Rep.reidx q108 q90) q99) :); have q111 := (Rep.reidx
          (Rep.reidx (Rep.reidx q110 q83) q90) q99 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 _ q29 _ (fun i => q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run
          (q99.run i)))))))) q109 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) q102 _ M _ q100 q112 q101 :); have q127 := (Rep.reidx (Rep.reidx
          (Rep.reidx q126 q83) q90) q99 :); have q332 := (fun (q103 : ShelfModel.Sample → ℝ) (q104 : Rep q99.stage u q103) => have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ u _ q103 q113 q104 :);
          have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Panel.Budgeted ρ.1.1.2 ρ.1.2 ρ.2) _ _ q114 :); have q331 := (fun (q116 : Reidx q99.stage) (q117 : ∀ (i : ShelfModel.Sample), Production.Panel.Budgeted (q22 (q30.run
          (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run i))))))))) (q100 (q116.run i)) (q103 (q116.run i))) => have q329 := (fun (q118 : Reidx q116.stage) (q119 : ∀ (i : ShelfModel.Sample), Scenery.Curtained (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run i)))))))))))))).toScenery) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2
          (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run i)))))))))))))) (@Transfer.Prog.models_empty q118.stage) (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ q105 q116) q118) :); have q121 := (Transfer.Prog.tr_readProp _ (fun ρ => Score (Theater.P (Scenery.theater ρ.2.toScenery)) ρ.2.K0) _ _ q120 :); have q211 := (Rep.reidx (@Rep.reidx _ q71 _ k _
          (@Rep.reidx _ q71 _ k _ (@Rep.reidx _ q71 _ k q84 q85 q90) q99) q116) q118 :); have q291 := (Rep.reidx (@Rep.reidx _ q62 _ g _ (@Rep.reidx _ q62 _ g _ (@Rep.reidx _ q62 _ g _ (Rep.reidx q82 q83) q90) q99) q116) q118 :);
          have q328 := (fun (q122 : Reidx q118.stage) (q123 : ∀ (i : ShelfModel.Sample), Score (Theater.P (Scenery.theater (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
          (q118.run (q122.run i))))))))))))))).toScenery)) (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))).K0) =>
          have q125 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run
          (q122.run i))))))))))))))) (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q105 q116) q118) q122) :); have q128 := (Rep.reidx (Rep.reidx
          (Rep.reidx q127 q116) q118) q122 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q125 (@Transfer.tr_std q122.stage Stamp default) :);
          have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _ (fun i => q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i)))))))))) q129 q128 :); have q131 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q34 _ 0 _ (fun i => 0) q130 (@Transfer.tr_std q122.stage ℝ 0) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))) (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q105 q116) q118) q122) :);
          have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q49 _ q46 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))).toScenery) (@Transfer.Prog.models_empty q122.stage) q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q46) _ q134 :);
          have q136 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ q40 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run
          (q122.run i))))))))))))))).toStationField) (@Transfer.Prog.models_empty q122.stage) q135 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q55 _ q41 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))).K/ℚ))
          (@Transfer.Prog.models_empty q122.stage) q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q55 _ q42 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run
          (q99.run (q116.run (q118.run (q122.run i))))))))))))))).L) q138 (@Transfer.Prog.rep_readType _ _ _ _ _ q134) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ q40 _ (fun i => (q2 (q7.run (q12.run (q16.run
          (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))).toStationField) q139 q135 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _
          (NF.instZeroElArrMat._proof_1 q40 q41 q42) _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Playhouse.Col q5) _ 0 _ (fun i => 0) q131 q141 :);
          have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.card._proof_1 q5 default x 0 0) _ q142 :); have q144 := (@Transfer.Prog.models_push q122.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q62 q24 q63
          (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))⟩) (fun i => Flyer.single (q2 (q7.run (q12.run (q16.run
          (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run
          (q122.run i)))))))))) 0 0) q125 q143 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 View.high).p) _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))) (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q105 q116) q118) q122) :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery) (Playhouse.Pod q5) _ 0 _ (fun i => 0) q125 (Transfer.Prog.rep_read _ _ _ _ _ q145 _ q146) :); have q148 := (Transfer.Prog.rep_read _ _ _ _ _
          (Playhouse.stepIn._proof_1 q5 0) _ q147 :); have q150 := (@Transfer.Prog.models_push q122.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q149 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q62 q24 q63) (Playhouse.here q5) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
          (q118.run (q122.run i))))))))))))))⟩, Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i))))))))))))))).toScenery default (q32
          (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run i)))))))))) 0 0⟩) (fun i => Sum.inl 0) q144 q148 :); have q151 := (Transfer.tr_eq _ _ (Advert.width q63 (Playhouse.here q5)) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q150) q128 :); have q298 := (Rep.reidx (Rep.reidx (Rep.reidx q104 q116) q118) q122 :); have q327 := (fun (q152 : Reidx q122.stage) (q153 : ∀ (i : ShelfModel.Sample), Flyer.span
          (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run i)))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run
          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run i))))))))))) 0 0) (Sum.inl 0) = q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run i))))))))))) =>
          have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q152.stage) (@Transfer.tr_std q152.stage ℝ 0) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _
          (fun i => q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run i))))))))))) q154 (@Rep.reidx _ q34 _ x _ q128 q152) :); have q156 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q155 :); have q159 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q105 q116) q118) q122) q152 :); have q170 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
          (@Rep.reidx _ q15 _ _ _ (Rep.reidx (Rep.reidx q108 q90) q99) q116) q118) q122) q152 :); have q173 := (Rep.reidx (@Rep.reidx _ q25 _ q29 _ (@Rep.reidx _ q25 _ q29 _ (@Rep.reidx _ q25 _ q29 _ q111 q116) q118) q122) q152 :);
          have q269 := (Rep.reidx (@Rep.reidx _ q102 _ M _ (@Rep.reidx _ q102 _ M _ (@Rep.reidx _ q102 _ M q100 q101 q116) q118) q122) q152 :); have q326 := (fun (q157 : Reidx q152.stage) (q158 : ∀ (i : ShelfModel.Sample), 0 ≤ q32 (q37.run
          (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run i)))))))))))) => have q160 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run
          (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run i))))))))))))))))) (@Transfer.Prog.models_empty q157.stage) (Rep.reidx q159 q157) :);
          have q161 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q160 :); have q212 := (Rep.reidx (Rep.reidx (Rep.reidx q211 q122) q152) q157 :); have q292 := (Rep.reidx (Rep.reidx
          (Rep.reidx q291 q122) q152) q157 :); have q325 := (fun (q162 : Reidx q157.stage) (q163 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toScenery) (q164 : Rep q162.stage a q163) => have q169 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
          Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))))
          (@Transfer.Prog.models_empty q162.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q162.stage)
          (@Rep.reidx _ q4 _ _ _ (Rep.reidx q159 q157) q162))) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))) (@Transfer.Prog.models_empty q162.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q159 q157) q162) :);
          have q172 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run
          (q122.run (q152.run (q157.run (q162.run i)))))))))))))))) q171 (Rep.reidx (Rep.reidx q170 q157) q162) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 _ (thePanel.match_1 (fun (x : Rack) =>
          NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
          (Playhouse.wire q5 z.v Rack.solo)))) q174) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
          fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x
          fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
          Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x
          fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
          (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
          (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
          fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x
          fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
          Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
          fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun
          (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val
          (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q175) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q176) _ (fun i => q22 (q30.run (q37.run (q75.run (q80.run
          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) q172 (Rep.reidx (Rep.reidx q173 q157) q162) :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (Sock._proof_1 z) _ q177 :);
          have q179 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q167 _ q168 _ (fun i => Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i))))))))))))))) q169 q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q167 _ q168 _ (fun i => Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))) q179 q178 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) q168 q168) _ q180 :);
          have q182 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q167 _ ((Double z).val) _ (fun i => Shape.prod (Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))) (Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))) q171 q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q167 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))) q182 (Rep.reidx (Rep.reidx q170 q157) q162) :); have q187 := (fun (q185 : ShelfModel.Sample) => q38 (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q185))))))))))) :); have q188 := (@Transfer.Prog.models_assumeProof q162.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ q24 q67
          (fun i => ⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))⟩) q187 q171 :);
          have q189 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q171 (@Transfer.tr_std q162.stage Stamp default) :); have q190 := (Rep.reidx (@Rep.reidx _ q34 _ x _
          (@Rep.reidx _ q34 _ x _ q128 q152) q157) q162 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _ (fun i => q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
          (q157.run (q162.run i))))))))))))) q189 q190 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ 0 _ (fun i => 0) q191 (@Transfer.tr_std q162.stage ℝ 0) :); have q193 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery) q49 _ q46 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toScenery)
          (@Transfer.Prog.models_empty q162.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q49 (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q162.stage) (@Rep.reidx _ q4 _ _ _
          (Rep.reidx q159 q157) q162))) :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q46) _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ q40 _ (fun i => (q2 (q7.run (q12.run
          (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toStationField) (@Transfer.Prog.models_empty q162.stage) q194 :);
          have q196 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q195 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Type) q55 _ q41 _ (fun i => Gal((q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).K/ℚ)) (@Transfer.Prog.models_empty q162.stage) q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q55 _ q42 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).L) q197
          (@Transfer.Prog.rep_readType _ _ _ _ _ q193) :); have q199 := (Transfer.Prog.models_push _ (fun ρ => StationField) q52 _ q40 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run
          (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toStationField) q198 q194 :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElArrMat._proof_1 q40 q41 q42) _ q199 :);
          have q201 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Playhouse.Col q5) _ 0 _ (fun i => 0) q192 q200 :); have q202 := (Transfer.Prog.rep_read _ _ _ _ _
          (Playhouse.card._proof_1 q5 default x 0 0) _ q201 :); have q203 := (@Transfer.Prog.models_push q162.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) q62 (Transfer.Prog.assumeProof
          ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Playhouse.Open q5) q24 q67) q63 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
          (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))⟩, q38 (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))⟩) (fun i => Flyer.single (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) q188 q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _ (fun i => q32 (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) q203 q190 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ 0 _ (fun i => 0) q204 (@Transfer.tr_std q162.stage ℝ 0) :);
          have q206 := (@Transfer.Prog.models_push q162.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) (fun ρ => ρ.1.1.2.U) q71 (Transfer.Prog.push (@Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) q25 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) =>
          NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) q24
          (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
          (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a)
          (Playhouse.wire q5 z.v Rack.solo)))) q174) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
          fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x
          fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
          (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
          Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
          (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x
          fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
          (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
          (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
          (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
          fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
          (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x
          fun (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
          (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
          Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
          fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Nat) => Production) q4 (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) q6) (@Subtype.val (NSA.Obj.El q15) (fun
          (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
          Production) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) q15 (Transfer.Prog.push
          (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) q24 (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val
          (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big))) q175) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
          (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
          Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
          (Production.frame ρ.2).g) q15 q24 (@Subtype.val (NSA.Obj.El q15) (fun (a : NSA.Obj.El q15) => Input.Active (Playhouse.input q5 z.v) a) (Playhouse.wire q5 z.v Rack.big)))) q176)) q72 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run
          (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))⟩, q13 (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))⟩, q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))⟩) (fun i => Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0) q177 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q205) :); have q207 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z q72) _ q206 :);
          have q208 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q167 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
          (q157.run (q162.run i))))))))))))))) q169 q178 :); have q209 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q167 _ ((Sock z).val) _ (fun i => Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))) q208 q178 :); have q210 := (@Transfer.Prog.models_push q162.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
          (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) (Sock z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q167 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
          Shape ρ.2.g) q167 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q168) q168) (lot z q72) (fun i => ⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q30.run
          (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))))))⟩, Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))⟩, Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i))))))))))))))⟩) (fun i => Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) (Program.index (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run
          (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i))))))))))))) 0)) q209 q207 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2.U) q71 _ k _ (fun i => q84 (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))) q177
          (Rep.reidx q212 q162) :); have q214 := (Transfer.Prog.rep_read _ _ _ _ _ (lot._proof_1 z k) _ q213 :); have q215 := (@Transfer.Prog.models_push q162.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Bundle ρ.1.1.2.C ρ.1.2) (fun ρ => Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) (Sock z)) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) (Sock z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q167
          (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q167 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) q168) q168) (lot z q72)) (lot z k) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i))))))))))))))))))⟩, Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))⟩, Production.Panel.Sock (q22
          (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))⟩, Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run
          (q152.run (q157.run (q162.run i)))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0)⟩) (fun i => Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run
          (q152.run (q157.run (q162.run i)))))))))))))) (q84 (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))) q210 q214 :); have q216 := (@Transfer.Prog.models_push q162.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (Double z)) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q167 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q167 q24
          (Double z).val) (String z).val) q165 (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))⟩, Shape.prod (Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))
          (Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))⟩, q13 (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run
          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))⟩) (fun i => Bundle.prod (Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
          (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
          (q157.run (q162.run i)))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0)) (Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
          (q157.run (q162.run i)))))))))))))) (q84 (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))) q183 (Transfer.Prog.rep_read _ _ _ _ _ q184 _ q215) :); have q270 := (Transfer.Prog.models_push _
          (fun ρ => Production.Panel ρ.1.2 ρ.2) q25 _ q29 _ (fun i => q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) q172 (Rep.reidx
          (Rep.reidx q173 q157) q162) :); have q271 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.1.2.toScenery) q149 _ a _ q163 q270 q164 :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Matrix
          (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) (ρ.1.1.1.2.L × Arch ρ.1.1.1.2.K) ℤ) q102 _ M _ (fun i => q100 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))) q271 (Rep.reidx (Rep.reidx q269 q157) q162) :);
          have q273 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q268) _ q272 :); have q274 := (@Transfer.Prog.models_push q162.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape
          (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) (Double z) (String z)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
          (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z (Double z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g)
          (fun ρ => Shape (Production.frame ρ.1.2).g) q167 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q167 q24 (Double z).val) (String z).val) q165) (smash z a M) (fun i =>
          ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))⟩, Shape.prod
          (Production.Panel.Sock (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))) (Production.Panel.Sock (q22 (q30.run (q37.run (q75.run
          (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))⟩, q13 (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run
          (q152.run (q157.run (q162.run i)))))))))))))))⟩, Bundle.prod (Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))))
          (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toProgram (Flyer.single (q2
          (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run
          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i))))))))))))) 0)) (Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) (q84 (q90.run (q99.run (q116.run
          (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))⟩) (fun i => Production.Panel.zip (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))) (Sum.inl 0) (q163 i) (q100 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))) q216 q273 :); have q275 := (@Transfer.Prog.models_empty q162.stage :);
          have q276 := (Transfer.Prog.rep_read _ _ _ _ _ q166 _ q274 :); have q277 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (heard z q165 (smash z a M)) _ (fun i => Production.heardEnt (q2 (q7.run (q12.run (q16.run (q21.run
          (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))) (Bundle.prod (Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run
          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) (Program.index (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run
          (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
          (q157.run (q162.run i)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run
          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))))) 0)) (Production.Panel.lot (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run
          (q152.run (q157.run (q162.run i)))))))))))))) (q84 (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))))) (Production.Panel.zip (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run
          (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))) (Sum.inl 0) (q163 i) (q100 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))))) q275 q276 :);
          have q287 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Voices z)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q55 _ _ _ _ q275 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q25 _ _ _ _ q172
          (Rep.reidx (Rep.reidx q173 q157) q162)))) :); have q288 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (Voices z)) _ (fun i => Nat.card (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
          (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))).T) q275 q287 :); have q289 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (strings z) _ (fun i => Nat.cast (Nat.card (q22 (q30.run (q37.run (q75.run (q80.run
          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))).T)) q275 (Transfer.Prog.rep_read _ _ _ _ _ q286 _ q288) :); have q293 := (Transfer.Prog.models_push _ (fun ρ =>
          Flyer ρ.2.toScenery) q62 _ g _ (fun i => q81 (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))) q171 (Rep.reidx q292 q162) :); have q294 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q149 _ a _ q163 q293 q164 :); have q295 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.width._proof_1 q5 g a) _ q294 :); have q296 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _
          (Advert.width g a) _ (fun i => Flyer.span (q81 (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))) (q163 i)) q275 q295 :); have q299 := (Rep.reidx (Rep.reidx
          (Rep.reidx q298 q152) q157) q162 :); have q300 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ u _ (fun i => q103 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i))))))) q275 q299 :);
          have q302 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q46) _ q193 :); have q303 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Playhouse.n q5) _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q30.run
          (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n) q275 q302 :); have q304 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q278 _
          (fun i => Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n) q300
          (Transfer.Prog.rep_read _ _ _ _ _ q301 _ q303) :); have q305 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q279 _ (fun i => q103 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))) / Nat.cast (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n) q296
          (Transfer.Prog.rep_read _ _ _ _ _ q297 _ q304) :); have q306 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ x _ (fun i => q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
          (q157.run (q162.run i))))))))))))) q275 q190 :); have q307 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q280 _ (fun i => Flyer.span (q81 (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))) (q163 i) + q103 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
          (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n) q306 (Transfer.Prog.rep_read _ _ _ _ _ q290 _ q305) :); have q308 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instMaxHy._proof_1 ℝ Real.instMax x q280) _ q307 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q281 _ (fun i => max (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run
          (q152.run (q157.run (q162.run i))))))))))))) (Flyer.span (q81 (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))) (q163 i) + q103 (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).dial.n)) q275 q308 :); have q311 := (Transfer.Prog.rep_read _ _ _ _ _ q310 _ (@Transfer.Prog.models_push _ _ _ q34 _ q278 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q34 _ _ _ _ q275
          (@Transfer.tr_std _ ℝ _)) (Transfer.Prog.rep_read _ _ _ _ _ q301 _ q303)) :); have q312 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q283 _ (fun i => Nat.cast 3 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run
          (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n) q309 q311 :); have q313 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instAddHy._proof_1 ℝ Real.instAdd q281 q283) _ q312 :); have q314 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ q284 _ (fun i => max (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run
          (q152.run (q157.run (q162.run i))))))))))))) (Flyer.span (q81 (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))) (q163 i) + q103 (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).dial.n) + Nat.cast 3 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
          (q162.run i)))))))))))))))))).dial.n) q289 q313 :); have q315 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q34 _ (strings z * q284) _ (fun i => Nat.cast (Nat.card (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))).T) * (max (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))
          (Flyer.span (q81 (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))) (q163 i) + q103 (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))) / Nat.cast (q2 (q7.run
          (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n) + Nat.cast 3 / Nat.cast (q2 (q7.run (q12.run
          (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run i)))))))))))))))))).dial.n)) q277 (Transfer.Prog.rep_read _ _ _ _ _ q285 _ q314) :);
          have q316 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q315 :); have q323 : (∀ (q317 : ShelfModel.Sample), Production.heardEnt (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run
                                                                                          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))))))) (Bundle.prod (Production.Panel.lot (q22 (q30.run
                                                                                          (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))) (Program.index
                                                                                          (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run
                                                                                          (q157.run (q162.run q317)))))))))))))))))).toProgram (Flyer.single (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run
                                                                                          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))))))).toScenery default (q32 (q37.run (q75.run (q80.run
                                                                                          (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317))))))))))))) 0 0) (q32 (q37.run (q75.run (q80.run (q83.run
                                                                                          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317))))))))))))) 0)) (Production.Panel.lot (q22 (q30.run (q37.run
                                                                                          (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))) (q84 (q90.run (q99.run
                                                                                          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317))))))))))) (Production.Panel.zip (q22 (q30.run (q37.run (q75.run (q80.run (q83.run
                                                                                          (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))) (Sum.inl 0) (q163 q317) (q100 (q116.run (q118.run
                                                                                          (q122.run (q152.run (q157.run (q162.run q317)))))))) ≤ Nat.cast (Nat.card (q22 (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
                                                                                          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))).T) * (max (q32 (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run
                                                                                          (q116.run (q118.run (q122.run (q152.run (q157.run (q162.run q317))))))))))))) (Flyer.span (q81 (q83.run (q90.run (q99.run (q116.run (q118.run
                                                                                          (q122.run (q152.run (q157.run (q162.run q317)))))))))) (q163 q317) + q103 (q116.run (q118.run (q122.run (q152.run (q157.run
                                                                                          (q162.run q317)))))) / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run
                                                                                          (q118.run (q122.run (q152.run (q157.run (q162.run q317)))))))))))))))))).dial.n) + Nat.cast 3 / Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run
                                                                                          (q30.run (q37.run (q75.run (q80.run (q83.run (q90.run (q99.run (q116.run (q118.run (q122.run (q152.run (q157.run
                                                                                          (q162.run q317)))))))))))))))))).dial.n)) := (fun (q317 : ShelfModel.Sample) => let q318 := (q152.run (q157.run (q162.run q317)) :);
          let q319 := (q118.run (q122.run q318) :); let q320 := (q99.run (q116.run q319) :); let q321 := (q80.run (q83.run (q90.run q320)) :); (@q0 _ _ _ _ (q38 (q75.run q321)) (q76 q321) _ _ (q91 q320) _ _ (q117 q319) (q119
          (q122.run q318)) (q123 q318) (q153 (q157.run (q162.run q317))) (q158 (q162.run q317)) (q163 q317) :) :); (Transfer.doneBase q162.stage _ (Transfer.finish _ _ q316 q323) :) :); (Transfer.discharge _ _ q149 _ _ q161 q325 :) :);
          (Transfer.dischargeProof _ _ _ n _ q156 q326 :) :); (Transfer.dischargeProof _ _ _ w _ q151 q327 :) :); (Transfer.dischargeProof _ _ _ r _ q121 q328 :) :); (Transfer.dischargeProof _ _ _ c _ (@Transfer.Prog.tr_readProp _ _ _ q24 _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q105 q116))) q329 :) :); (Transfer.dischargeProof _ _ _ b _ q115 q331 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q99.stage Type ℝ) q332 :) :); (Transfer.discharge _ _ q102 _ _ q98 q334 :) :); (Transfer.dischargeProof _ _ _ t _ q89 q335 :) :); (Transfer.discharge _ _ q71 _ _ (@Transfer.Prog.rep_readType _ _ _ q24 _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ q77 q80))) q336 :) :); (Transfer.discharge _ _ q62 _ _ q79 q338 :) :);
          (Transfer.dischargeProof _ _ _ p _ q74 q339 :) :); (Transfer.dischargeProof _ _ _ (id (@Playhouse.opened _ qi1 qi2)) _ q36 q340 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30.stage Type ℝ) q342 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q344 :) :); (Transfer.discharge _ _ _ _ _ q20 q346 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q347 :) :); (Transfer.discharge _ _ q15 _ _ q11 q349 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q350 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q352 :)
        exact Transfer.doneClose _ _ q354); clear x hx g k t a M u b cover c r p w n; intro P S F x capture p g k t M u b c r w n a)
    let := r.laws
    have nn := n.trans w.symm.le
    simpa only [w] using! F.hear_cap p t c _ a b nn
  have q := z.mul_strings (show max x (g.width a + u/z.n) + 3/(z.n : ℝˢ) ≤ₐ[z.G.v] x by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
     let q3 := Advert.width g a + u / q2
     let q4 := max x q3
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
     let q6 := q4 + 3 / q2
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Op.sub q8 q4 x
     let q10 := Tropic.Op.inv q8 q2
     let q11 := q6 - x
     let q12 := max q11 0
     let q13 := Tropic.Step.zero q8
     let q14 := Tropic.Step.cost q8 (Scale.v (G z))
     let q15 := Tropic.Step.one q8
     let q16 := (Playhouse.high z.toPlayhouse).toSettings
     let q17 : (Hy ℝ) := hnatCast q16.T
     let q18 := Tropic.Step.cost q8 (Scale.v (EjS 50))
     let q19 := Q 700000000
     let q20 := Scale.v q16.sharp
     have q21 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q22 : (Tropic.Basis q8) := { base := 35, env := Tropic.fork q8 15 (Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => x) (Tropic.fork q8 2 (fun h => q4) fun h => 3 / q2)) (Tropic.fork q8 5
                                        (Tropic.fork q8 4 (fun h => q10) fun h => q6) (Tropic.fork q8 6 (fun h => q11) fun h => Tropic.Op.sub q8 q12 q11))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q12) fun h =>
                                        Tropic.Op.sub q8 q12 q13) (Tropic.fork q8 10 (fun h => q13) fun h => q14)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q15) fun h => q17 ^ 4) (Tropic.fork q8 14 (fun h => q2) fun h => q17))))
                                        (Tropic.fork q8 23 (Tropic.fork q8 19 (Tropic.fork q8 17 (Tropic.fork q8 16 (fun h => q18) fun h => Scale.v (EjS 50)) (Tropic.fork q8 18 (fun h => Scale.v (G z)) fun h => q19)) (Tropic.fork q8 21
       (Tropic.fork q8 20 (fun h => Q 510000001) fun h => Tropic.Step.cost q8 (Q 510000001)) (Tropic.fork q8 22 (fun h => q20) fun h => Tropic.Op.sub q8 q20 (Scale.v (EjS 50))))) (Tropic.fork q8 27 (Tropic.fork q8 25 (Tropic.fork q8 24
       (fun h => 2) fun h => Tropic.Op.sub q8 2 (Scale.v (G z))) (Tropic.fork q8 26 (fun h => Tropic.Op.sub q8 q17 q19) fun h => Tropic.Op.sub q8 q4 q3)) (Tropic.fork q8 29 (Tropic.fork q8 28 (fun h => q3) fun h => q3 - x)
       (Tropic.fork q8 30 (fun h => Tropic.Op.sub q8 (max (q3 - x) 0) (q3 - x)) fun h => max (q3 - x) 0)))) }
     have q23 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.divRow q8 3 q2) (Tropic.Op.castRow q8 3)
     have q24 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q22 3 (3 / q2) 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q10 35 rfl rfl) _ _ q23
     have q25 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q22 q4 _ (@Tropic.spot_intro q8 q22 2 q4 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 3 (3 / q2) 35 rfl rfl) q6 _ (@Tropic.spot_intro q8 q22 5 q6 35 rfl rfl) rfl)
     have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 0 q9 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 x 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 2 q4 35 rfl rfl) (Tropic.Op.subRow q8 q4 x)
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q22 6 q11 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 1 x 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 5 q6 35 rfl rfl) (Tropic.Op.subRow q8 q6 x)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 7 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 6 q11 35 rfl rfl) q12 _
       (@Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) (@Tropic.Op.subRow q8 q12 q11))) _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 9 _ 35 rfl rfl) q13 _ (@Tropic.spot_intro q8 q22 10 q13 35 rfl rfl) q12 _
       (@Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) (@Tropic.Op.subRow q8 q12 q13))
     have q30 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
     have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
     have q32 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q8 q22 10 q13 35 rfl rfl) q31
     have q33 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))) q32
     have q34 := Tropic.Lin.ofGood _ _ true q10 false _ _ (Tropic.spot_intro q8 q22 0 q9 35 rfl rfl) (Tropic.Op.maxX q8 x q3)
     let q36 := Tropic.Step.two q8
     have q37 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 7 _ 35 rfl rfl) q11 _ (Tropic.spot_intro q8 q22 6 q11 35 rfl rfl) q12 _
       (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) (@Tropic.Op.subRow q8 q12 q11)))
     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q22 _ (Tropic.Lin.rzNeg _ _ _ q26) _ q24) _ (Tropic.Lin.rzPlus _ _ _ q25 _ q37)
     have q40 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q16.r) (Scale.v q16.h) q15) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q16))
     have q41 := Tropic.Step.cmp_link q8 (Q 400000000) (Scale.v q16.h) q15 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q40)
     have q42 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q2 (q17 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q16))
     have q43 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q22 14 q2 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q10 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q42)
     let q44 := Tropic.Mag.join q8 (Q 510000001) (Ej 50)
     have q45 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q43)
     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q22 _ _ (@Tropic.Mag.ofUnit q8 q22 _ _ (@Tropic.Mag.ofOne q8 q22 _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl))) 5) _ q45
     have q49 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl)
     have q50 := Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q49)
     have q51 := Tropic.spot_intro q8 q22 18 (Scale.v (G z)) 35 rfl rfl
     have q54 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q17 q15) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q16))
     have q56 := fun (q53 : (Tropic.Good q8 false false (q17 ^ 4) :)) => have q55 := (@Iff.mp (Tropic.Good q8 false false (q17 ^ 4) :) (Tropic.Good q8 false false q17) (@Tropic.Step.pow_zero_link q8 q17 _ 3 rfl) q53 :);
       (Tropic.Step.cmp_z _ _ _ _ q54 q55 :)
     have q57 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q49) 5
     have q58 := Tropic.Mag.ofUnit _ _ q20 _ (Tropic.Mag.negUnit _ _ _ q49)
     have q61 := fun (q59 : Tropic.Good q8 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q59)
     have q66 := Tropic.Mag.ofUnit _ _ q20 _ (@Tropic.Mag.negUnit q8 q22 _ (@Tropic.Mag.ofPow q8 q22 q17 _ (@Tropic.spot_intro q8 q22 15 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 13 _ 35 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q8 q20 q17 q15 q54)))
     have q75 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzPlus q8 q22 _ (@Tropic.Lin.rscale q8 q22 _ _ (@Tropic.spot_intro q8 q22 24 _ 35 rfl rfl) q15 _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
       (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 25 _ 35 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q8 q22 24 _ 35 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q76 := Tropic.spot_intro q8 q22 25 (Tropic.Op.sub q8 2 (Scale.v (G z))) 35 rfl rfl
     have q77 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v (G z)))) (Tropic.Op.leSub q8 2 (Scale.v (G z))) (Scale.two_le (View.level z.v))
     have q80 := fun (q74 : ¬Tropic.Promo q8 true q15 (Scale.v (G z))) => have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q74) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q76 q77) :); (Tropic.Lin.finish q8 q22 true q15 true (Tropic.Pack.spot (Nat.pow 35 12)) (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 35 12)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 25)) (Tropic.Pack.spot (Nat.pow 35 18)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 35 25))))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) 1 (@Tropic.checked q8 q22 _ 35 rfl rfl) (Tropic.Step.pos_one q8) :)
     have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
     have q82 := Tropic.spot_intro q8 q22 17 (Scale.v (EjS 50)) 35 rfl rfl
     have q84 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q49)
     have q87 := fun (q85 : Tropic.Good q8 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q85)
     have q93 := Tropic.Lin.ofGood _ _ false q20 true _ _ (@Tropic.spot_intro q8 q22 23 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q20 _) rfl)
     have q96 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q16.h) q20 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q16))
     have q98 := fun (q92 : ¬Tropic.Cmp q8 q36 q20 (Scale.v (EjS 50))) => have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q82 q92) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 23))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q22 _ q20 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 23 _ 35 rfl rfl) _ _ q82 q20 _
       (Tropic.spot_intro q8 q22 22 q20 35 rfl rfl) (@Tropic.Op.subRow q8 q20 _))) _ q94 :); (Tropic.Lin.finish q8 q22 false q20 true (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.spot_intro q8 q22 22 q20 35 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 35 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 35 23))))) q95 0 (@Tropic.checked q8 q22 _ 35 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q96) :)
     have q99 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q96)
     have q100 := Tropic.Mag.weak _ _ _ q36 _ _ q82 _ _ (Tropic.spot_intro q8 q22 16 q18 35 rfl rfl) (Tropic.Step.cost_lb q8 (Scale.v (EjS 50))) q99 (Tropic.Mag.rootMark q8 q36)
     have q101 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 22 q20 35 rfl rfl) _ _ q82 (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.rootMark q8 q36)
     have q103 := @Iff.mp _ (¬Tropic.Cmp q8 q36 q20 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q16))
     have q104 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 12))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))))) 35 rfl rfl
     have q106 := fun (q83 : Tropic.Cmp q8 q36 q18 q15) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q18 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) q83 q87 (Tropic.Mag.rootMark q8 q36) :);
       have q89 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q18 35 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q84 _ q88) (@Tropic.checked q8 q22 _ 35 rfl rfl) :); have q90 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q8 q22 16 q18 35 rfl rfl) q89 :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q49) _ q90 :); have q102 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) :);
       have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 22 q20 35 rfl rfl) q103 q41 _ q102 q104 :); (Tropic.Mag.finish _ _ q105 :)
     have q107 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q22 16 q18 35 rfl rfl) _ _ q82 (Tropic.Step.cost_ub _ _ q106) q87 (Tropic.Mag.twoMark q8 q44)
     have q108 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q44)
     have q109 := Tropic.Mag.weak _ _ _ _ _ _ q82 _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q99 q108
     have q110 := Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q107 _ q109)
     have q111 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 16 q18 35 rfl rfl) _ q110 (@Tropic.checked q8 q22 _ 35 rfl rfl)
     have q112 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) (And.right (View.range z.v)) (Tropic.Step.cmp_link _ q36 _ _ q81 q41) q111
     have q116 := Tropic.Mag.ofUnit _ _ q44 _ (@Tropic.Mag.negUnit q8 q22 _ (@Tropic.Mag.ofPow q8 q22 q17 _ (@Tropic.spot_intro q8 q22 15 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 13 _ 35 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q8 q20 q17 q15 q54)))
     have q118 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q119 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 510000001) q19 q15) (@Iff.refl _) (Q_gap q118)
     have q120 := Tropic.Mag.strong _ _ q44 _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 19 q19 35 rfl rfl) q119 q41
     have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q8 q22 q44 q20 _ _ (@Tropic.spot_intro q8 q22 13 _ 35 rfl rfl) q2 _ (Tropic.spot_intro q8 q22 14 q2 35 rfl rfl) q42 q56) _ (Tropic.Mag.times _ _ _ _ q120 3)
     have q123 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 26 _ 35 rfl rfl) q19 _ (Tropic.spot_intro q8 q22 19 q19 35 rfl rfl) q17 _
       (Tropic.spot_intro q8 q22 15 q17 35 rfl rfl) (@Tropic.Op.subRow q8 q17 q19)))
     have q125 := Tropic.spot_intro q8 q22 26 (Tropic.Op.sub q8 q17 q19) 35 rfl rfl
     have q126 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q17 q19) (@QN_cast _))
     have q129 := fun (q122 : ¬Tropic.Cmp q8 q36 q19 q17) => have q124 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q22 15 q17 35 rfl rfl) q122 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 15))) q124 (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q125 q126) :);
       (Tropic.Lin.finish q8 q22 true q19 true (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.spot_intro q8 q22 19 q19 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26))
          (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.spot (Nat.pow 35 26))))
          (Tropic.Lin.plus _ _ _ _ _ q123 _ q127) 0 (@Tropic.checked q8 q22 _ 35 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q13 q19) (@And.left _ _ (@Q_large _))) :)
     have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 19 q19 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 15 q17 35 rfl rfl) (Classical.byContradiction q129) (Tropic.Step.cmp_z _ _ _ _ q119) (Tropic.Mag.twoMark q8 q44)
     have q134 := Tropic.checked q8 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 35 12)) 5) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.spot (Nat.pow 35 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 35 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 15)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 13)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 12)))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) 35 rfl rfl
     have q136 := Tropic.spot_intro q8 q22 20 (Q 510000001) 35 rfl rfl
     have q137 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 50) (Q 510000001) q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
     have q138 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q44)
     have q139 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q22 21 _ 35 rfl rfl) q138
     have q140 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q141 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 510000000) (Q 510000001) q15) (@Iff.refl _) (Q_gap q140)
     have q142 := Tropic.Mag.weak _ _ _ q36 _ _ q136 _ _ (@Tropic.spot_intro q8 q22 21 _ 35 rfl rfl) (Tropic.Step.cost_lb q8 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q8 q44)
     have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q49) _ (Tropic.Mag.plus _ _ _ _ q139 _ q142)
     have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ q136 q137 q41 _ q143 (@Tropic.checked q8 q22 _ 35 rfl rfl)
     have q152 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 29 _ 35 rfl rfl) x _ (Tropic.spot_intro q8 q22 1 x 35 rfl rfl) q3 _ (@Tropic.spot_intro q8 q22 28 q3 35 rfl rfl)
       (@Tropic.Op.subRow q8 q3 x)) _ (@Tropic.Lin.rzNeg q8 q22 _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 30 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 29 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 31 _ 35 rfl rfl)
       (@Tropic.Op.subRow q8 _ _)))
     have q153 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q22 _ (Tropic.Lin.rzNeg _ _ _ q26) _ (@Tropic.Lin.radd q8 q22 _ _ (@Tropic.spot_intro q8 q22 27 _ 35 rfl rfl) q3 _ (@Tropic.spot_intro q8 q22 28 q3 35 rfl rfl) q4 _
       (Tropic.spot_intro q8 q22 2 q4 35 rfl rfl) (@Tropic.Op.subRow q8 q4 q3))) _ q152
     have q154 := Tropic.spot_intro q8 q22 27 (Tropic.Op.sub q8 q4 q3) 35 rfl rfl
     have q159 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q8 q22 30 _ 35 rfl rfl) (@Tropic.Op.maxX q8 _ q13)
     have q180 := Tropic.Lin.ofGood _ _ true q10 false _ _ (@Tropic.spot_intro q8 q22 7 _ 35 rfl rfl) (Tropic.Op.maxX q8 q11 q13)
     have q185 := fun (q183 : Tropic.Good q8 true true q10) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q16.n) 0) (¬Tropic.Good q8 true true q2) (Tropic.Op.ltNot q8 q13 q2) (@And.left _ _ (@Settings.on_n q16)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q8 q2 q10 rfl _ _) q183)
     have q187 := fun (q1 : ¬AlmostLE (Scale.v (G z)) q6 x) => have q48 := (fun (q47 : ¬Tropic.Cmp q8 (Scale.v (G z)) q15 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q47) :); have q67 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q48) q41 :); have q146 := (fun (q39 : Tropic.Cmp q8 q36 q12 q10) => have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) _ _
       (Tropic.spot_intro q8 q22 4 q10 35 rfl rfl) q39 q67 (Tropic.Mag.twoMark q8 q20) :); have q69 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q22 q20 _ (@Tropic.Mag.strong q8 q22 q20 q20 q15 _
       (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) q17 _ (@Tropic.spot_intro q8 q22 15 q17 35 rfl rfl) q54 q41) 4) _ q68 :); have q72 := (fun (q52 : Tropic.Cmp q8 q36 q14 q15) => have q62 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q22 11 q14 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) q52 q61 (Tropic.Mag.twoMark q8 q20) :); have q63 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q14 35 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q58 _ q62) (@Tropic.checked q8 q22 _ 35 rfl rfl) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl)
       (Classical.byContradiction q48) q41 q63 :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q22 q20 _ (Tropic.Mag.negUnit _ _ _ q43)) _ q64 :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q57 _ q65) _
       (Tropic.Mag.plus _ _ _ _ q66 _ q69) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 13 _ 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 14 q2 35 rfl rfl) q42 q56 _ q70 (@Tropic.checked q8 q22 _ 35 rfl rfl) :);
       (Tropic.Mag.finish _ _ q71 :) :); have q73 := (Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q8 q22 11 q14 35 rfl rfl) _ _ q51 (Tropic.Step.cost_ub _ _ q72) q61 (Tropic.Mag.twoMark q8 q44) :);
       have q113 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q73 _ q112) :); have q114 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q22 11 q14 35 rfl rfl) _ q113 (@Tropic.checked q8 q22 _ 35 rfl rfl) :);
       have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) (Classical.byContradiction q48) q41 q114 :); have q117 := (Tropic.Mag.plus _ _ _ _ q46 _
       (Tropic.Mag.plus _ _ _ _ q115 _ q116) :); have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 4 q10 35 rfl rfl) q39 q67 (Tropic.Mag.twoMark q8 q44) :);
       have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 4) _ q131 :); have q133 := (Tropic.Mag.plus _ _ _ _ q117 _ (Tropic.Mag.plus _ _ _ _ q121 _ q132) :); have q135 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 19 q19 35 rfl rfl) q119 q41 _ q133 q134 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q144) :) :);
       have q147 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 4 q10 35 rfl rfl) q146 :); have q148 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 4)) q147 3 :); have q149 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ false q12 _ q38) _ q148 :); have q168 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) (Classical.byContradiction q48) q41
       (Tropic.Mag.rootMark q8 (Scale.v (G z))) :); have q171 := (fun (q150 : Tropic.Cmp q8 q36 q12 q9) => have q155 := (Tropic.Op.maxComp q8 x q3 (Tropic.Step.cmp_link _ _ _ _ q150 q67) :);
       have q156 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q154 (Tropic.Step.of_zero _ _ true q155) :); have q157 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q153) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) q156 :);
       have q163 := (fun (q161 : Tropic.Good q8 true true q9) => have q162 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxX q8 x q3) q161 :); (Tropic.Step.cmp_link _ _ _ _ q150 q67 q162 :) :); have q165 := (fun (q151 : ¬Tropic.Promo q8 true q9
       (max (q3 - x) 0)) => have q158 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 31 _ 35 rfl rfl) q151 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) q158
       (Tropic.Pack.spot (Nat.pow 35 30)) q159 :); (Tropic.Lin.finish q8 q22 true q9 true (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.spot_intro q8 q22 0 q9 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 29)) (Tropic.Pack.spot (Nat.pow 35 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 31))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Pack.spot (Nat.pow 35 30)))) (Tropic.Lin.plus _ _ _ _ _ q157 _ q160) 0
       (@Tropic.checked q8 q22 _ 35 rfl rfl) q163 :) :); have q166 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q165) :); have q167 := (Tropic.Step.cmp_link _ q36 _ _ q166 (Tropic.Step.cmp_link _ _ _ _ q150 q67) :);
       have q169 := (Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.plus q8 q22 _ _ (@Tropic.Mag.weak q8 q22 _ q36 q12 _ (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) q9 _ (Tropic.spot_intro q8 q22 0 q9 35 rfl rfl) q150 q67
       (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q22 _ q36 q9 _ (Tropic.spot_intro q8 q22 0 q9 35 rfl rfl) _ _ (@Tropic.spot_intro q8 q22 31 _ 35 rfl rfl) q166 (Tropic.Step.cmp_link _ _ _ _ q150 q67)
       (@Tropic.Mag.twoMark q8 _))) :); have q170 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q22 31 _ 35 rfl rfl) _ _ (Tropic.spot_intro q8 q22 12 q15 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) cover) q167 _ q169
       (@Tropic.checked q8 q22 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q170 :) :); have q172 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q22 0 q9 35 rfl rfl) q171 :); have q176 := (fun (q35 : ¬Tropic.Cmp q8 q36 q12
       (Tropic.Op.sub q8 q12 q11)) => have q173 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q8 q22 7 _ 35 rfl rfl) q35 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 0)) q172 (Tropic.Pack.spot
       (Nat.pow 35 7)) q173 :); (Tropic.Lin.finish q8 q22 false q12 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q8 q22 8 q12 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 4)) 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot
       (Nat.pow 35 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))))) (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 35 4)) 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q174) 0 (@Tropic.checked q8 q22 _ 35 rfl rfl) q67 :) :);
       have q177 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q176) q67 :); have q178 := (Tropic.Step.of_zero _ (Tropic.Op.sub q8 q12 q13) true (Tropic.Op.maxComp q8 q11 q13 q177) :);
       have q179 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q8 q22 9 _ 35 rfl rfl) q178 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 7)) q180 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 35 9))) q179 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 0)) q34 _ q181 :);
       (Tropic.Lin.finish q8 q22 true q10 true (Tropic.Pack.spot (Nat.pow 35 4)) (@Tropic.spot_intro _ _ 4 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
          (Nat.pow 35 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 4)) 3))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.spot (Nat.pow 35 3)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 35 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 9)) (Tropic.Pack.spot (Nat.pow 35 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 10))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9)))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q182) 2
          (@Tropic.checked q8 q22 _ 35 rfl rfl) q185 :)
     exact Classical.byContradiction q187))
  have d := z.size_image (z.feed_duet (z.cubeKey x) k) (z.smash a M)
  rw [← z.smash_rc,z.unit,← Scale.res_mul z.strings_spec.2.2 (z.size_mod hx)]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   let qq2 := (base z).toSettings
   let qq3 := Zone.dim (Zone.image (rc z (duet z (Playhouse.cubeKey z.toPlayhouse x) k)) (smash z a M))
   let qq4 := strings z * x
   have qq6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq6 }
   let qq8 := Scale.v qq2.G
   let qq9 := Tropic.Step.one qq7
   let qq11 := qq4 - Scale.R.val (Scale.res qq2.G qq4)
   let qq13 := Scale.R.val qq3
   let qq14 := Scale.R.val (Scale.res (G z) qq4)
   let qq15 := Tropic.Op.sub qq7 qq13 qq14
   have qq16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let qq17 : (Tropic.Basis qq7) := { base := 25, env := Tropic.fork qq7 7 (Tropic.fork qq7 3 (Tropic.fork qq7 1 (Tropic.fork qq7 0 (fun h => qq9) fun h => qq4) (Tropic.fork qq7 2 (fun h => strings z) fun h => x)) (Tropic.fork qq7 5
                                        (Tropic.fork qq7 4 (fun h => qq11) fun h => qq15) (Tropic.fork qq7 6 (fun h => qq14) fun h => qq13))) (Tropic.fork qq7 11 (Tropic.fork qq7 9 (Tropic.fork qq7 8 (fun h => qq13 - heard z (duet z
     (Playhouse.cubeKey z.toPlayhouse x) k) (smash z a M)) fun h => heard z (duet z (Playhouse.cubeKey z.toPlayhouse x) k) (smash z a M)) (Tropic.fork qq7 10 (fun h => Tropic.Op.sub qq7 (heard z (duet z
     (Playhouse.cubeKey z.toPlayhouse x) k) (smash z a M)) (strings z * (max x (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast (Playhouse.n z.toPlayhouse)))) fun h => strings z * (max x
     (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast (Playhouse.n z.toPlayhouse)))) (Tropic.fork qq7 13 (Tropic.fork qq7 12 (fun h => strings z * (max x (Advert.width g a + u / hnatCast
     (Playhouse.n z.toPlayhouse)) + 3 / hnatCast (Playhouse.n z.toPlayhouse)) - qq4) fun h => Tropic.Op.sub qq7 (max (strings z * (max x (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast
     (Playhouse.n z.toPlayhouse)) - qq4) 0) (strings z * (max x (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast (Playhouse.n z.toPlayhouse)) - qq4)) (Tropic.fork qq7 14 (fun h => max (strings z * (max x
     (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast (Playhouse.n z.toPlayhouse)) - qq4) 0) fun h => Tropic.Op.sub qq7 qq9 (strings z)))) }
   have qq18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq17 5 qq15 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 6 qq14 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 7 qq13 25 rfl rfl) (Tropic.Op.subRow qq7 qq13 qq14)
   have qq19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq17 _ _ (@Tropic.spot_intro qq7 qq17 8 _ 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 9 _ 25 rfl rfl) qq13 _ (Tropic.spot_intro qq7 qq17 7 qq13 25 rfl rfl)
     (@Tropic.Op.subRow qq7 qq13 _)) _ (@Tropic.Lin.radd qq7 qq17 _ _ (@Tropic.spot_intro qq7 qq17 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 9 _ 25 rfl rfl)
     (@Tropic.Op.subRow qq7 _ _))
   have qq20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq18) _ qq19
   have qq21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro qq7 qq17 4 qq11 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 6 qq14 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 1 qq4 25 rfl rfl) (Tropic.Op.subRow qq7 qq4 qq14)
   have qq22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg qq7 qq17 _ (@Tropic.Lin.radd qq7 qq17 _ _ (@Tropic.spot_intro qq7 qq17 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 12 _ 25 rfl rfl) _ _
     (@Tropic.spot_intro qq7 qq17 14 _ 25 rfl rfl) (@Tropic.Op.subRow qq7 _ _))) _ qq21
   have qq23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd qq7 qq17 _ _ (@Tropic.spot_intro qq7 qq17 12 _ 25 rfl rfl) qq4 _ (@Tropic.spot_intro qq7 qq17 1 qq4 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 11 _ 25 rfl rfl)
     (@Tropic.Op.subRow qq7 _ qq4)) _ qq22
   have qq24 := Tropic.Lin.ofZero _ _ true qq15 _ (Tropic.Lin.rzPlus _ _ _ qq20 _ qq23)
   let qq30 := Tropic.Step.two qq7
   have qq41 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have qq42 := @Iff.mp _ (¬Tropic.Cmp qq7 (Q 300000000) (Q 400000000) qq9) (@Iff.refl _) (Q_gap qq41)
   have qq43 := Tropic.Step.cmp_link qq7 (Scale.v qq2.h) (Q 400000000) qq9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq42)
   have qq49 := Tropic.spot_intro qq7 qq17 10 (Tropic.Op.sub qq7 (heard z (duet z (Playhouse.cubeKey z.toPlayhouse x) k) (smash z a M)) (strings z * (max x (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast
     (Playhouse.n z.toPlayhouse)))) 25 rfl rfl
   have qq50 := @Iff.mp _ (Tropic.Good qq7 true true (Tropic.Op.sub qq7 (heard z (duet z (Playhouse.cubeKey z.toPlayhouse x) k) (smash z a M)) (strings z * (max x (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast
     (Playhouse.n z.toPlayhouse))))) (@Tropic.Op.leSub qq7 _ _) h
   have qq57 := Tropic.Lin.ofGood _ _ true qq15 false _ _ (@Tropic.spot_intro qq7 qq17 13 _ 25 rfl rfl) (@Tropic.Op.maxX qq7 _ _)
   have qq71 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl)
   have qq72 := Tropic.Mag.ofUnit _ _ qq8 _ (Tropic.Mag.negUnit _ _ _ qq71)
   have qq74 := Tropic.spot_intro qq7 qq17 2 (strings z) 25 rfl rfl
   have qq76 := Tropic.spot_intro qq7 qq17 15 (Tropic.Op.sub qq7 qq9 (strings z)) 25 rfl rfl
   have qq77 := @Iff.mp (1 ≤ strings z) (Tropic.Good qq7 true true (Tropic.Op.sub qq7 qq9 (strings z))) (Tropic.Op.leSub qq7 qq9 (strings z)) (@And.left _ _ (@strings_spec z))
   have qq81 := fun (qq75 : ¬Tropic.Promo qq7 true qq9 (strings z)) => have qq78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ qq74 qq75) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 15))) (Tropic.Lin.ofGood _ _ _ qq9 _ _ _ qq76 qq77) :); have qq79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero qq7 qq17 _ qq9 _ (@Tropic.Lin.radd qq7 qq17 _ _
     (@Tropic.spot_intro qq7 qq17 15 _ 25 rfl rfl) _ _ qq74 qq9 _ (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl) (@Tropic.Op.subRow qq7 qq9 _))) _ qq78 :);
     (Tropic.Lin.finish qq7 qq17 true qq9 true (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot
        (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))) qq79 0
        (@Tropic.checked qq7 qq17 _ 25 rfl rfl) (Tropic.Step.pos_one qq7) :)
   have qq82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq81)
   have qq83 := Tropic.Mag.weak _ _ _ _ _ _ qq74 _ _ (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ qq30 _ _ qq82 qq43) (Tropic.Mag.rootMark qq7 qq8)
   have qq90 := fun (qq1 : ¬qq3 ≤ Scale.res (G z) qq4) => have qq29 := (fun (qq26 : Tropic.Good qq7 false false qq15) => have qq27 := (@Iff.mpr _ (Tropic.Good qq7 true true qq15) (Tropic.Op.leSub qq7 qq13 qq14)
     (Tropic.Step.of_zero _ _ true qq26) :); have qq28 := (Iff.mpr (@RTrop.le qq2.G qq3 (Scale.res (G z) qq4)) qq27 :); (qq1 qq28 :) :); have qq37 := (fun (qq33 : qq13 = qq14) => have qq34 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
     (@Tropic.Op.eqSub qq7 qq13 qq14) qq33) :); have qq35 := (@Iff.mpr _ (Tropic.Good qq7 true true qq15) (Tropic.Op.leSub qq7 qq13 qq14) qq34 :); have qq36 := (Iff.mpr (@RTrop.le qq2.G qq3 (Scale.res (G z) qq4)) qq35 :); (qq1 qq36 :) :);
     have qq38 := (Tropic.Op.impApp _ _ (@Scale.R.gap qq2.G qq3 (Scale.res (G z) qq4)) (Iff.mpr (@Iff.refl _) qq37) :); have qq40 := (fun (qq32 : ¬Tropic.Cmp qq7 qq8 qq9 qq15) => @Iff.mp _ (¬¬Grow qq8 1 (qq13 - qq14)) (@Iff.refl _) qq38
     (@Iff.mpr _ _ (@Iff.refl _) qq32) :); have qq44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 5 qq15 25 rfl rfl) (Classical.byContradiction qq40) qq43
     (Tropic.Mag.rootMark qq7 qq8) :); have qq47 := (fun (qq25 : Tropic.Promo qq7 true qq15 (qq13 - heard z (duet z (Playhouse.cubeKey z.toPlayhouse x) k) (smash z a M))) => have qq31 := (Tropic.Step.cmp_link _ qq30 _ _
     (@Tropic.Step.promo_cmp qq7 qq15 _ _ qq25) qq29 :); have qq45 := (Tropic.Mag.plus _ _ _ _ qq44 _ (@Tropic.Mag.weak qq7 qq17 qq8 qq30 qq15 _ (Tropic.spot_intro qq7 qq17 5 qq15 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 8 _ 25 rfl rfl)
     (@Tropic.Step.promo_cmp qq7 qq15 _ _ qq25) qq29 (@Tropic.Mag.twoMark qq7 qq8)) :); have qq46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq17 8 _ 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) d) qq31 _ qq45 (@Tropic.checked qq7 qq17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ qq46 :) :); have qq48 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq17 8 _ 25 rfl rfl) qq47 :);
     have qq51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) qq48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ _ qq15 _ _ _ qq49 qq50) :); have qq54 := (fun
     (qq52 : Tropic.Promo qq7 true qq15 (max (strings z * (max x (Advert.width g a + u / hnatCast (Playhouse.n z.toPlayhouse)) + 3 / hnatCast (Playhouse.n z.toPlayhouse)) - qq4) 0)) => have qq53 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq7 qq17 14 _ 25 rfl rfl) _ _ (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) q) (@Tropic.Step.cmp_link qq7 qq30 qq15 _ (@Tropic.Step.promo_cmp qq7 qq15 _ _ qq52) qq29) _
     (@Tropic.Mag.plus qq7 qq17 qq8 _ qq44 _ (@Tropic.Mag.weak qq7 qq17 qq8 qq30 qq15 _ (Tropic.spot_intro qq7 qq17 5 qq15 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 qq17 14 _ 25 rfl rfl) (@Tropic.Step.promo_cmp qq7 qq15 _ _ qq52) qq29
     (@Tropic.Mag.twoMark qq7 qq8))) (@Tropic.checked qq7 qq17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ qq53 :) :); have qq55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro qq7 qq17 14 _ 25 rfl rfl) qq54 :); have qq63 := (fun
     (qq61 : Tropic.Good qq7 true true qq15) => qq1 (@Iff.mpr _ _ (@RTrop.le qq2.G qq3 (Scale.res (G z) qq4)) (@Iff.mpr _ _ (Tropic.Op.leSub qq7 qq13 qq14) qq61)) :); have qq65 := (fun (qq12 : ¬Tropic.Promo qq7 true qq15 qq11) =>
     have qq56 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro qq7 qq17 4 qq11 25 rfl rfl) qq12 :); have qq58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 13)) qq57 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))) qq56 :); have qq59 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) qq55 _ qq58 :); have qq60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq24 _ qq51) _ qq59 :);
     (Tropic.Lin.finish qq7 qq17 true qq15 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro qq7 _ 5 qq15 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
     (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
     (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))))) qq60 0
     (@Tropic.checked qq7 qq17 _ 25 rfl rfl) qq63 :) :); have qq66 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction qq65) :); have qq68 := (fun (qq10 : ¬Tropic.Cmp qq7 qq8 qq9 qq11) =>
     have qq67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq7 _ 4 qq11 25 rfl rfl) _ _ (@Tropic.spot_intro qq7 _ 0 qq9 25 rfl rfl) qq10 (Tropic.Step.cmp_link _ qq30 _ _ qq66 qq29) _ (@Tropic.Mag.plus qq7 qq17 qq8 _ qq44 _
     (@Tropic.Mag.weak qq7 qq17 qq8 qq30 qq15 _ (Tropic.spot_intro qq7 qq17 5 qq15 25 rfl rfl) qq11 _ (Tropic.spot_intro qq7 qq17 4 qq11 25 rfl rfl) qq66 qq29 (@Tropic.Mag.twoMark qq7 qq8))) (@Tropic.checked qq7 qq17 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ qq67 :) :); have qq70 := (fun (qq5 : Tropic.Cmp qq7 qq8 qq4 qq9) => @Iff.mp _ (¬Tropic.Cmp qq7 qq8 qq9 qq11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx _ qq4) qq5)
     (Classical.byContradiction qq68) :); have qq73 := (Tropic.Mag.plus _ _ _ _ qq72 _ (@Tropic.Mag.ofUnit qq7 qq17 qq8 _ (@Tropic.Mag.ofMul qq7 qq17 _ _ (@Tropic.spot_intro qq7 qq17 2 _ 25 rfl rfl) x _
     (@Tropic.spot_intro qq7 qq17 3 x 25 rfl rfl) qq4 _ (Tropic.spot_intro qq7 qq17 1 qq4 25 rfl rfl) rfl (@Tropic.Step.cmp_z qq7 qq8 qq4 qq9 qq70))) :); have qq86 := (fun (qq84 : Tropic.Good qq7 false false x) =>
     have qq85 := (Tropic.Step.prod_right qq7 (strings z) x qq4 rfl qq84 :); (Tropic.Step.cmp_z _ _ _ _ qq70 qq85 :) :); have qq87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro qq7 qq17 3 x 25 rfl rfl) _ _
     (Tropic.spot_intro qq7 qq17 0 qq9 25 rfl rfl) (size_mod _ hx) qq86 (Tropic.Mag.rootMark qq7 qq8) :); have qq88 := (Tropic.Mag.plus _ _ _ _ qq73 _ (Tropic.Mag.plus _ _ _ _ qq83 _ qq87) :); have qq89 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 qq4 25 rfl rfl) qq70 qq43 _ qq88 (@Tropic.checked qq7 qq17 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ qq89 :)
   exact Classical.byContradiction qq90)

omit [PrismAPI] [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 4000000 in
lemma score_guard {M u} (b : z.cfg.Scoped u (z.cfg.gloss M)) : z.Scored M u := by
  (suffices q0 : ∀ (P : Production) (S : Shape (Production.frame P).g) (F : Production.Panel P S) {u : ℝ} {M : Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ}, Glaze.Guard u (Glaze.pushZ M) → Production.Panel.Budgeted F M u from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q14 := Input.shapes (Playhouse.input q5 z.v)
      have q23 := thePanel._proof_3 q5 z.v
      have q24 := piPresent q5 z.v
      have q25 := thePanel._proof_6 q5 z.v
      let q31 := sceneOf q5.p
      have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5.p q2) => have q77 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q6)) :);
        have q9 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q8 :);
        have q10 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q9 :); have q76 := (fun (q11 : Reidx q6.stage) (q12 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q6.run (q11.run i)))).g) (q13 : Rep q11.stage
        (String z).val q12) => have q74 := (fun (q15 : Reidx q11.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run
        (q11.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q12 (q15.run i)) q17 (@Rep.reidx _ q14 _ _ q12 q13 q15) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q18 :); have q73 := (fun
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
        have q71 := (fun (q26 : Reidx q20.stage) (q27 : ∀ (i : ShelfModel.Sample), q21 (q26.run i) = q21 (q26.run i)) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5.p) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26)) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) (fixed Scenery) _ q31 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q26.run i)))))).toScenery) (@Transfer.Prog.models_empty q26.stage) q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q26.run i)))))).L) (@Transfer.Prog.models_empty q26.stage) q33 :);
        have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q31) _ q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run
        (q26.run i)))))).toStationField) q34 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q36 :); have q69 := (fun (q28 : ShelfModel.Sample → ℝ)
        (q29 : Rep q26.stage u q28) => have q67 := (fun (q38 : Reidx q26.stage) (q39 : (i : ShelfModel.Sample) → Matrix ((q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))).L × Arch (q2 (q6.run (q11.run (q15.run (q20.run
        (q26.run (q38.run i))))))).K) ((q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))).L × Arch (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))).K) ℤ) (q40 : Rep q38.stage M q39) =>
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))) (@Transfer.Prog.models_empty q38.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q38) :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5.p) _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q31 _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))).toScenery) (@Transfer.Prog.models_empty q38.stage) q42 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q26.run
        (q38.run i))))))).L) (@Transfer.Prog.models_empty q38.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q6.run (q11.run (q15.run (q20.run (q26.run
        (q38.run i))))))).toStationField) q45 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_1 q31) _ q43) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ (fun i => q28 (q38.run i)) q46
        (Rep.reidx q29 q38) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.gloss._proof_1 (cfg z) M) _ (@Transfer.Prog.models_push _ _ _ _ _ M _ q39 q46 q40) :); have q49 := (@Transfer.Prog.models_push q38.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ℝ) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℝ) (Params.realGrid (cfg z)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (cfg z).L) (cfg z).k) u) (Params.gloss
        (cfg z) M) (fun i => ⟨⟨⟨PUnit.unit, (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))).L⟩, (q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run i))))))).toStationField⟩, q28 (q38.run i)⟩) (fun i => Glaze.pushZ
        (q39 i)) q47 q48 :); have q50 := (Transfer.Prog.tr_readProp _ (fun ρ => Glaze.Guard ρ.1.2 ρ.2) _ _ q49 :); have q55 := (Rep.reidx (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ _ (@Rep.reidx _ q14 _ _ q12 q13 q15) q20) q26) q38 :);
        have q66 := (fun (q51 : Reidx q38.stage) (q52 : ∀ (i : ShelfModel.Sample), Glaze.Guard (q28 (q38.run (q51.run i))) (Glaze.pushZ (q39 (q51.run i)))) => have q53 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q11) q15) q20) q26) q38) q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q6.run (q11.run (q15.run (q20.run (q26.run
        (q38.run (q51.run i)))))))) (@Transfer.Prog.models_empty q51.stage) q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q14 _ ((String z).val) _ (fun i => q12 (q15.run (q20.run (q26.run
        (q38.run (q51.run i)))))) q54 (Rep.reidx q55 q51) :); have q57 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q21 q22 q26) q38) q51 :); have q58 := (@Transfer.Prog.models_push.{2, 1} q51.stage
        ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p)
        (Playhouse.wire q5 z.v z.r).val)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q5.p) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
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
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q25) (fun i =>
        ⟨⟨PUnit.unit, q2 (q6.run (q11.run (q15.run (q20.run (q26.run (q38.run (q51.run i)))))))⟩, q12 (q15.run (q20.run (q26.run (q38.run (q51.run i)))))⟩) (fun i => q21 (q26.run (q38.run (q51.run i)))) q56 q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid (cfg z)) _ M _ (fun i => q39 (q51.run i)) q58 (@Rep.reidx _ _ _ M q39 q40 q51) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ (fun i => q28 (q38.run (q51.run i))) q59 (Rep.reidx (Rep.reidx q29 q38) q51) :); have q61 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Production.Panel.Budgeted ρ.1.1.2 ρ.1.2 ρ.2) _ _ q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => q0 _ (q12 (q15.run (q20.run (q26.run (q38.run (q51.run q62)))))) (q21 (q26.run (q38.run (q51.run q62)))) (q52 q62) :);
        (Transfer.doneBase q51.stage _ (Transfer.finish (Scored z M u) _ q61 q64) :) :); (Transfer.dischargeProof _ _ _ b _ q50 q66 :) :); (Transfer.discharge _ _ (Params.intGrid (cfg z)) _ _ q37 q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q26.stage Type ℝ) q69 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q21 q21 q22 q22) q71 :) :); (Transfer.discharge _ _ _ _ _ q19 q73 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q14 _ _ _ q12 q12 q13 q13) q74 :) :); (Transfer.discharge _ _ q14 _ _ q10 q76 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q79 :)
      exact Transfer.doneClose _ _ q81); clear M u b; intro P S F u M b)
  exact F.budgeted_guard b

omit [PrismAPI] [z.toPlayhouse.OffBook] in
set_option maxHeartbeats 4000000 in
lemma scored_one : z.Scored 1 0 := by
  apply z.score_guard
  (suffices q0 : ∀ (P : Production), ∀ (S : Shape (Production.frame P).g), (Production.Panel P S) → @Glaze.Guard ℝ (P.L × Arch P.K) (P.L × Arch P.K) _ 0 (@Glaze.pushZ (P.L × Arch P.K) (P.L × Arch P.K) (@OfNat.ofNat (Matrix (P.L × Arch P.K)
     (P.L × Arch P.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (@Matrix.one (P.L × Arch P.K) ℤ (fun (a : P.L × Arch P.K) => fun (b : P.L × Arch P.K) => @instDecidableEqProd P.L (Arch P.K) (fun a b =>
     Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.toPlayhouse
      have q21 := thePanel._proof_3 q4 z.v
      have q22 := piPresent q4 z.v
      have q23 := thePanel._proof_6 q4 z.v
      have q53 := fun (q1 : ShelfModel.Stage) => have q51 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4.p q2) => have q49 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q4 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ _ q2 q3 q5)) :);
        have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q4 z.v).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q7 :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q47 := (fun (q10 : Reidx q5.stage) (q11 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q10.run i)))).g) (q12 : Rep q10.stage
        (String z).val q11) => have q45 := (fun (q13 : Reidx q10.stage) (q14 : ∀ (i : ShelfModel.Sample), q11 (q13.run i) = q11 (q13.run i)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4.p _
        (fun i => q2 (q5.run (q10.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q13) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input q4 z.v)) _ ((Playhouse.wire q4 z.v z.r).val) _ (fun i => q11 (q13.run i)) q15 (@Rep.reidx _ _ _ _ q11 q12 q13) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) _ _ q16 :); have q44 := (fun (q18 : Reidx q13.stage) (q19 : (i : ShelfModel.Sample) → Production.Panel (q2 (q5.run (q10.run (q13.run (q18.run i))))) (q11 (q13.run (q18.run i)))) (q20 : @Rep (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q13) q18) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q5 (@Reidx.run
        (@Reidx.stage q1 q5) q10 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q13) q18 i))))) (q11 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q10) q13
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q10) q13) q18 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q21) fun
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
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q22) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q23) q19) =>
        have q42 := (fun (q24 : Reidx q18.stage) (q25 : ∀ (i : ShelfModel.Sample), q19 (q24.run i) = q19 (q24.run i)) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4.p) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q10) q13) q18) q24)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ (sceneOf q4.p) _ (fun i => (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).toScenery) (@Transfer.Prog.models_empty q24.stage) q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L) (@Transfer.Prog.models_empty q24.stage) q28 :);
        have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf q4.p)) _ q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q2 (q5.run (q10.run (q13.run
        (q18.run (q24.run i)))))).toStationField) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q31 (@Transfer.tr_std q24.stage ℝ 0) :); have q33 := (Transfer.Prog.rep_read _ _ _ _ _
        (Params.instOneElIntGrid._proof_1 (cfg z)) _ q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) (Params.intGrid (cfg z)) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat
        (Matrix ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run
        (q18.run (q24.run i)))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ((q2 (q5.run (q10.run (q13.run (q18.run
        (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ℤ) (@Matrix.one ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ℤ (fun
        (a : (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) => fun (b : (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run
        (q13.run (q18.run (q24.run i)))))).K) => @instDecidableEqProd ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L) (Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) a b) _ _))) q31 q33 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.gloss._proof_1 (cfg z) 1) _ q34 :); have q36 := (@Transfer.Prog.models_push q24.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × StationField) × ℝ) (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℝ) (Params.realGrid (cfg z)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (cfg z).L) (cfg z).k) 0) (Params.gloss
        (cfg z) 1) (fun i => ⟨⟨⟨PUnit.unit, (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L⟩, (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).toStationField⟩, 0⟩) (fun (i : ShelfModel.Sample) => @Glaze.pushZ ((q2 (q5.run
        (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run
        (q24.run i)))))).K) (@OfNat.ofNat (Matrix ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch
        (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ((q2
        (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) ℤ) (@Matrix.one ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run
        (q18.run (q24.run i)))))).K) ℤ (fun (a : (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) => fun (b : (q2 (q5.run (q10.run (q13.run (q18.run
        (q24.run i)))))).L × Arch (q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).K) => @instDecidableEqProd ((q2 (q5.run (q10.run (q13.run (q18.run (q24.run i)))))).L) (Arch (q2 (q5.run (q10.run (q13.run (q18.run
        (q24.run i)))))).K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _)))) q32 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Glaze.Guard ρ.1.2 ρ.2) _ _ q36 :);
        have q40 := (fun (q38 : ShelfModel.Sample) => q0 (q2 (q5.run (q10.run (q13.run (q18.run (q24.run q38)))))) (q11 (q13.run (q18.run (q24.run q38)))) (q19 (q24.run q38)) :); have q41 := (Transfer.finish (Params.Scoped (cfg z) 0
        (Params.gloss (cfg z) 1)) _ q37 q40 :); (Transfer.doneBase q24.stage _ q41 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q19 q19 q20 q20) q42 :) :); (Transfer.discharge _ _ _ _ _ q17 q44 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q11 q11 q12 q12) q45 :) :); (Transfer.discharge _ _ (Input.shapes (Playhouse.input q4 z.v)) _ _ q9 q47 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q51 :)
      exact Transfer.doneClose _ _ q53); intro P S F)
  classical
  simpa [Glaze.pushZ] using
    (Glaze.Guard.one (I := P.Rows) (K := ℝ))

lemma dim_ceiling {x} (hx : z.Size x) :
    (z.axis x).dim ≤ z.base.unit * z.G.res x :=
  (Zone.dim_mono le_sup_left).trans
    (z.crash_limit hx (z.cube_print hx) (a := z.here) z.scored_one
      (by rw [cube_width]; (set_option backward.isDefEq.respectTransparency false in
                            let q2 := x + 0 / hnatCast (Playhouse.n z.toPlayhouse)
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := q2 - x
                            let q6 := max q5 0
                            let q7 := Tropic.Op.sub q4 q6 q5
                            let q8 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => 0 / hnatCast (Playhouse.n z.toPlayhouse)) fun h => Tropic.Op.inv q4 (hnatCast
                                                              (Playhouse.n z.toPlayhouse))) (Tropic.fork q4 2 (fun h => x) fun h => q2)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q5) fun h => q7) (Tropic.fork q4 6 (fun h => q6)
                              (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)) fun h => Tropic.Step.zero q4))) }
                            have q9 := Tropic.spot_intro q4 q8 0 (0 / hnatCast (Playhouse.n z.toPlayhouse)) 17 rfl rfl
                            have q10 := Tropic.spot_intro q4 q8 1 (Tropic.Op.inv q4 (hnatCast (Playhouse.n z.toPlayhouse))) 17 rfl rfl
                            have q11 := Tropic.Op.divRow q4 (Tropic.Step.zero q4) (hnatCast (Playhouse.n z.toPlayhouse))
                            have q12 := Tropic.Op.scaleMul _ _ _ (0 / hnatCast (Playhouse.n z.toPlayhouse)) _ _ q11 (Tropic.Op.zeroRow q4)
                            have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ q12)
                            have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.radd q4 q8 x _ (@Tropic.spot_intro q4 q8 2 x 17 rfl rfl) _ _ q9 q2 _ (@Tropic.spot_intro q4 q8 3 q2 17 rfl rfl) rfl)
                            have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 5 q7 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 6 q6 17 rfl rfl) (Tropic.Op.subRow q4 q6 q5)
                            have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q5 _ (@Tropic.spot_intro q4 q8 4 q5 17 rfl rfl) x _ (@Tropic.spot_intro q4 q8 2 x 17 rfl rfl) q2 _
                              (@Tropic.spot_intro q4 q8 3 q2 17 rfl rfl) (@Tropic.Op.subRow q4 q2 x))) _ q15
                            have q17 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                            let q20 := Tropic.Step.one q4
                            have q22 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                            have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 300000000) (Q 400000000) q20) (@Iff.refl _) (Q_gap q22)
                            have q24 := Tropic.Step.cmp_link q4 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q20 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
                            have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ q12) _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 x _ (@Tropic.spot_intro q4 q8 2 x 17 rfl rfl) _ _ q9 q2 _
                              (@Tropic.spot_intro q4 q8 3 q2 17 rfl rfl) rfl))
                            have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 4 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 x 17 rfl rfl) _ _ (Tropic.spot_intro q4 q8 3 q2 17 rfl rfl) (Tropic.Op.subRow q4 q2 x)
                            have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.rzPlus q4 q8 _ (@Tropic.Lin.rzNeg q4 q8 _ q15) _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 7 _ 17 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q8 8 _ 17 rfl rfl) q6 _ (Tropic.spot_intro q4 q8 6 q6 17 rfl rfl) (@Tropic.Op.subRow q4 q6 _)))
                            have q30 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29)
                            have q31 := Tropic.spot_intro q4 q8 8 (Tropic.Step.zero q4) 17 rfl rfl
                            have q32 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                            have q33 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ q31 (Tropic.Step.of_zero _ _ true q32)
                            have q34 := Tropic.spot_intro q4 q8 7 (Tropic.Op.sub q4 q6 (Tropic.Step.zero q4)) 17 rfl rfl
                            have q42 := fun (q26 : ¬Tropic.Good q4 false false q7) => have q35 := (Tropic.Op.maxComp q4 q5 (Tropic.Step.zero q4) q26 :); have q36 := (Tropic.Step.of_zero _ (Tropic.Op.sub q4 q6
                              (Tropic.Step.zero q4)) true q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))
                              (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q34 q36) :); have q40 := (fun (q38 : Tropic.Good q4 true true q7) => have q39 := (Tropic.Step.sign_zero _ q7 (Tropic.Op.maxX q4 q5 (Tropic.Step.zero q4)) q38 :);
                              (q26 q39 :) :); (Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q4 q8 5 q7 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 0))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q37) 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q40 :)
                            have q48 := fun (q1 : ¬AlmostLE (Scale.v (G z)) q2 x) => have q21 := (fun (q19 : ¬Tropic.Cmp q4 (Scale.v (G z)) q20 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q25 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q21) q24 :); have q44 := (fun (q18 : Tropic.Cmp q4 (Tropic.Step.two q4) q6 q7) => Tropic.Step.cmp_link _ _ _ _ q18 q25 (Classical.byContradiction q42) :);
                              have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q8 5 q7 17 rfl rfl) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q45 :);
                              (Tropic.Lin.finish q4 q8 false q6 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                 (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                 (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) q46 0 (@Tropic.checked q4 q8 _ 17 rfl rfl) q25 :)
                            exact Classical.byContradiction q48)))

lemma dim_zero : z.axis 0 = ⊥ := by
  have h := z.dim_ceiling z.size_zero
  rw [Scale.res_zero,mul_zero] at h
  exact Zone.dim_eq_zero.mp (le_antisymm h (Zone.dim_nonneg _))
