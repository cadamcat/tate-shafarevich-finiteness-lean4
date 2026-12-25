-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Rebound
public import OAI.NumberTheory.EllipticRank.Ambient.Gallery.Listener
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits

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

/-- A cue bundle and active pin. -/
structure Bench where
  R : z.feed.sig.Wire
  x : z.Pool R
  play : z.Feed x
  a : z.C.Pin ⊤ R
  mem : a ∈ₕ z.rc x

namespace Bench
variable {z} (b : z.Bench) {S T : z.feed.sig.Wire}
open Filter

/-- Null tap lead. -/
def ZeroCue (f : z.Via b.R S) := z.C.act f b.a = 0

/-- Hyperdesks on this cue bundle. -/
def Desks : NSA.Obj := Transfer.Prog.readType ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Production.Row
  (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z
  (delta% b.1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
  (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% b.2))

def Pass (d : b.Desks) (f : z.Via b.R S) : Prop :=
  Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame
    (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) × Production.Row (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2))
    (fun ρ => Production.StepsTo (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C
    (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Production.Row (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% ρ.1).2)) (Desks b) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2))
    (fun ρ => Shape.Hom (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2)) (Input.Map (feed z) b.R S) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame
    (delta% (delta% ρ.1).2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (Pool z (delta% b.1)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) (fun ρ => Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (feed z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% S.1)) (delta% b.2)) f) d)

def Off (d : b.Desks) (f : z.Via b.R S) : Prop :=
  @Transfer.Prog.readProp ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Shape (Production.frame
    (delta% (delta% (delta% ρ.1).1).2)).g) × Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun
    (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Shape (Production.frame
    (delta% (delta% (delta% ρ.1).1).2)).g) × Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) => @DeskTheory.Desk.Vanish
    ((Scenery.theater (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).toScenery).K) _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Production.Row._proof_1 hpb0.fst.fst.fst.fst.fst.snd))) : ∀ (ρ : (ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) × Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)), NumberField (Scenery.theater (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).toScenery).K) ρ) ((Scenery.theater (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).toScenery).scene) (Theater.P (Scenery.theater (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).toScenery)) ((Production.floor (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)).Ω) (Shape.Label (delta% (delta% (delta% ρ.1).1).2)) (delta% (delta% ρ.1).2) (Production.hear (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2))) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) × Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (Input.Map (feed z) b.R S) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) (fun ρ => Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2)) (Desks b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Shape (Production.frame (delta% (delta% (delta% ρ.1).1).2)).g) (Input.shapes (feed z)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z (delta% b.1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% b.2)) (delta% S.1)) d) f)

/-- We say a desk is late if it's an admissible tap (`StepsTo`) at some pin-zero via. -/
def Late (d : b.Desks) : Prop :=
  ∃ (S : z.feed.sig.Wire) (f : z.Via b.R S), b.ZeroCue f ∧ b.Pass d f

/-- Filter basis: passing some null tap (Late) and silencing queried f. -/
def samples (f : z.Via b.R S) : Set b.Desks := {d | b.Late d ∧ b.Off d f}

set_option maxHeartbeats 4000000 in
/-- Recovery under factoring. -/
lemma off_comp (d) (f : z.Via b.R S) (g : z.Via S T)
    (h : b.Off d f) : b.Off d (g.comp f) := by
  (suffices q0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) (capture_1 : Bundle (Production.frame P).C capture) (capture_2 : Shape (Production.frame P).g) (d : Production.Row P capture_1)
     (f : Shape.Hom capture capture_2), DeskTheory.Desk.Vanish d (Production.hear P capture_1 f) → ∀ (capture_3 : Shape (Production.frame P).g) (g : Shape.Hom capture_2 capture_3), DeskTheory.Desk.Vanish d (Production.hear P capture_1
     (g ∘ₗ f)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := (Playhouse.showing z.toPlayhouse z.v).p
      let q9 := fixed Frame
      let q15 := Input.shapes (feed z)
      let q44 := Input.Map (feed z) b.R S
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q103 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q6) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q8 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q102 := (fun (q12 : Reidx q4.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run i)))).g)
        (q14 : Rep q12.stage b.R.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q4) q12))) :);
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ b.R.val _ q13 q16 q14 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q17 :); have q101 := (fun (q19 : Reidx q12.stage)
        (q20 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q12.run (q19.run i))))).C (q13 (q19.run i))) (q21 : Rep q19.stage b.x q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q6) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q24 :); have q100 := (fun (q26 : Reidx q19.stage) (q27 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run (q19.run (q26.run i)))))).g)
        (q28 : Rep q26.stage S.val q27) => have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q12) q19) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run
        (q12.run (q19.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ b.R.val _ (fun i => q13 (q19.run (q26.run i))) q30 (Rep.reidx
        (@Rep.reidx _ q15 _ _ q13 q14 q19) q26) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q20 (q26.run i)) q31 (Rep.reidx q21 q26) :);
        have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q32 :); have q99 := (fun (q34 : Reidx q26.stage) (q35 : (i : ShelfModel.Sample) → Production.Row (q2 (q4.run (q12.run (q19.run (q26.run
        (q34.run i)))))) (q20 (q26.run (q34.run i)))) (q36 : Rep q34.stage d q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run
        (q34.run i))))))) (@Transfer.Prog.models_empty q34.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q34.stage)
        (@Rep.reidx _ _ _ _ _ q29 q34))) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ b.R.val _ (fun i => q13 (q19.run (q26.run (q34.run i)))) q37 (@Rep.reidx _ q15 _ _ _ (Rep.reidx
        (@Rep.reidx _ q15 _ _ q13 q14 q19) q26) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _ (fun i => q27 (q34.run i)) q38 (@Rep.reidx _ q15 _ S.val q27 q28 q34) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q39 :); have q98 := (fun (q41 : Reidx q34.stage) (q42 : (i : ShelfModel.Sample) → Shape.Hom (q13 (q19.run (q26.run (q34.run (q41.run i))))) (q27 (q34.run
        (q41.run i)))) (q43 : Rep q41.stage f q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run i)))))))
        (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q29 q34) q41) :); have q46 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (Rep.reidx (@Rep.reidx _ q15 _ _ q13 q14 q19) q26) q34) q41 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ b.R.val _ (fun i => q13 (q19.run (q26.run (q34.run (q41.run i))))) q45 q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Bundle
        (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q20 (q26.run (q34.run (q41.run i)))) q47 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (Rep.reidx q21 q26) q34) q41) :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15 _ S.val _ (fun i => q27 (q34.run (q41.run i))) q48 (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q27 q28 q34) q41) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) _ d _ (fun i => q35 (q41.run i)) q49 (@Rep.reidx _ _ _ d q35 q36 q41) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q44 _ f _ q42 q50 q43 :);
        have q52 := (@Transfer.Prog.tr_readProp q41.stage ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape
        (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2) (fun ρ => DeskTheory.Desk.Vanish ρ.1.2 (Production.hear ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2)) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.2) q44 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ =>
        Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) b.R.val) b.x) S.val) d) f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q19.run (q26.run (q34.run
        (q41.run i))))))⟩, q13 (q19.run (q26.run (q34.run (q41.run i))))⟩, q20 (q26.run (q34.run (q41.run i)))⟩, q27 (q34.run (q41.run i))⟩, q35 (q41.run i)⟩, q42 i⟩) q51 :); have q97 := (fun (q53 : Reidx q41.stage)
        (q54 : ∀ (i : ShelfModel.Sample), DeskTheory.Desk.Vanish (q35 (q41.run (q53.run i))) (Production.hear (q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run i)))))))) (q20 (q26.run (q34.run (q41.run (q53.run i))))) (q42
        (q53.run i)))) => have q55 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run i)))))))) (@Transfer.Prog.models_empty q53.stage)
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q29 q34) q41) q53) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q6) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _
        ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run i))))))))) (@Transfer.Prog.models_empty q53.stage) q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape ρ.2.g) _ _ q57 :); have q96 := (fun (q59 : Reidx q53.stage) (q60 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run i)))))))))).g)
        (q61 : Rep q59.stage T.val q60) => have q62 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q29 q34) q41) q53) q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ q6 _ (fun i => q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run i))))))))) (@Transfer.Prog.models_empty q59.stage) q62 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 q6) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run i))))))))))
        (@Transfer.Prog.models_empty q59.stage) q64 :); have q66 := (Rep.reidx (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q27 q28 q34) q41) q53) q59 :); have q67 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.2.g) q15 _ S.val _ (fun i => q27 (q34.run (q41.run (q53.run (q59.run i))))) q65 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ T.val _ q60 q67 q61 :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q68 :); have q76 := (Rep.reidx (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (Rep.reidx q21 q26) q34) q41) q53) q59 :);
        have q94 := (fun (q70 : Reidx q59.stage) (q71 : (i : ShelfModel.Sample) → Shape.Hom (q27 (q34.run (q41.run (q53.run (q59.run (q70.run i)))))) (q60 (q70.run i))) (q72 : Rep q70.stage g q71) => have q73 := (Transfer.Prog.models_push _
        (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i)))))))))) (@Transfer.Prog.models_empty q70.stage) (@Rep.reidx _ _ _ _ _ q62 q70) :);
        have q74 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ q46 q53) q59) q70 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ b.R.val _ (fun i => q13 (q19.run (q26.run (q34.run
        (q41.run (q53.run (q59.run (q70.run i)))))))) q73 q74 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q20 (q26.run (q34.run (q41.run (q53.run (q59.run
        (q70.run i))))))) q75 (Rep.reidx q76 q70) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15 _ T.val _ (fun i => q60 (q70.run i)) q77 (@Rep.reidx _ q15 _ T.val q60 q61 q70) :);
        have q79 := (Rep.reidx (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q35 q36 q41) q53) q59) q70 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) _ d _ (fun i => q35
        (q41.run (q53.run (q59.run (q70.run i))))) q78 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Frame) q9 _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run
        (q59.run (q70.run i))))))))))) (@Transfer.Prog.models_empty q70.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q9 (frameOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q6 _ _ (@Transfer.Prog.models_empty q70.stage)
        (@Rep.reidx _ _ _ _ _ q62 q70))) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ b.R.val _ (fun i => q13 (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i)))))))) q81 q74 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _ (fun i => q27 (q34.run (q41.run (q53.run (q59.run (q70.run i)))))) q82 (@Rep.reidx _ q15 _ S.val _ q66 q70) :); have q84 := (Transfer.Prog.models_push _
        (fun ρ => Shape ρ.1.1.2.g) q15 _ T.val _ (fun i => q60 (q70.run i)) q83 (@Rep.reidx _ q15 _ T.val q60 q61 q70) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) (Input.Map
        (feed z) S T) _ g _ q71 q84 q72 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q44 _ f _ (fun i => q42 (q53.run (q59.run (q70.run i)))) q85 (@Rep.reidx _ q44 _ f _ (@Rep.reidx _ q44 _ f _
        (@Rep.reidx _ q44 _ f q42 q43 q53) q59) q70) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_3 (feed z) b.R S T g f) _ q86 :); have q88 := (@Transfer.Prog.models_push q70.stage
        ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) (fun ρ =>
        Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map (feed z) b.R T) (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g)
        (fun ρ => Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape
        (Production.frame ρ.1.1.2).g) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) b.R.val) b.x) T.val) d) (Knobs.Arr.comp g f) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i)))))))))⟩, q13 (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i)))))))⟩, q20 (q26.run (q34.run (q41.run (q53.run
        (q59.run (q70.run i))))))⟩, q60 (q70.run i)⟩, q35 (q41.run (q53.run (q59.run (q70.run i))))⟩) (fun i => q71 i ∘ₗ q42 (q53.run (q59.run (q70.run i)))) q80 q87 :); have q89 := (@Transfer.Prog.tr_readProp q70.stage
        ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2)
        (fun ρ => DeskTheory.Desk.Vanish ρ.1.2 (Production.hear ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
        (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) (Input.Map (feed z) b.R T) (Transfer.Prog.push
        ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ => Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) (Transfer.Prog.push
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Production) (fixed Production) Transfer.Prog.empty z.p) b.R.val) b.x) T.val) d) (Knobs.Arr.comp g f)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q12.run (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i)))))))))⟩, q13
        (q19.run (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i)))))))⟩, q20 (q26.run (q34.run (q41.run (q53.run (q59.run (q70.run i))))))⟩, q60 (q70.run i)⟩, q35 (q41.run (q53.run (q59.run (q70.run i))))⟩, q71 i ∘ₗ q42 (q53.run
        (q59.run (q70.run i)))⟩) q88 :); have q92 := (fun (q90 : ShelfModel.Sample) => q0 _ _ _ _ _ _ (q54 (q59.run (q70.run q90))) (q60 (q70.run q90)) (q71 q90) :); have q93 := (Transfer.finish (Off b d (Knobs.Arr.comp g f)) _ q89 q92 :);
        (Transfer.doneBase q70.stage _ q93 :) :); (Transfer.discharge _ _ (Input.Map (feed z) S T) _ _ q69 q94 :) :); (Transfer.discharge _ _ q15 _ _ q58 q96 :) :); (Transfer.dischargeProof _ _ _ h _ q52 q97 :) :);
        (Transfer.discharge _ _ q44 _ _ q40 q98 :) :); (Transfer.discharge _ _ (Desks b) _ _ q33 q99 :) :); (Transfer.discharge _ _ q15 _ _ q25 q100 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q18 q101 :) :);
        (Transfer.discharge _ _ q15 _ _ q11 q102 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q105 :)
      exact Transfer.doneClose _ _ q107); clear d f g h; intro P capture capture capture d f h capture g)
  exact h.comp (fun a i => g (a i))

/-- Focus filter on desks: require late; require vanishing of any given pin-zero test.
 Proper by pairing tests and `steps` (reveal). -/
def rows : Filter b.Desks where
  sets := {E | ∃ (S : z.feed.sig.Wire) (f : z.Via b.R S), b.ZeroCue f ∧ b.samples f ⊆ E}
  univ_sets := ⟨b.R, 0, HX.act_zero_map _, Set.subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨S,f,n,h⟩ t
    exact ⟨S,f,n,h.trans t⟩
  inter_sets := by
    rintro _ _ ⟨S,f,n,h⟩ ⟨T,g,m,k⟩
    let := z.feed.sig.coherent
    refine ⟨_, f.pair g, ?_, ?_⟩
    · unfold ZeroCue at *
      rw [HX.act_pair,n,m,Pin.pair_zero]
    · rintro d ⟨l,w⟩
      refine ⟨h ⟨l,?_⟩, k ⟨l,?_⟩⟩
      · rw [←Knobs.Coherent.fst_pair f g]
        exact b.off_comp _ _ _ w
      · rw [←Knobs.Coherent.snd_pair f g]
        exact b.off_comp _ _ _ w

lemma late : ∀ᶠ d in b.rows, b.Late d :=
  ⟨b.R, 0, HX.act_zero_map _, fun _ h => h.1⟩

lemma off {f : z.Via b.R S} (n : b.ZeroCue f) :
    ∀ᶠ d in b.rows, b.Off d f :=
  ⟨_,f,n,fun _ h => h.2⟩

set_option maxHeartbeats 4000000 in
lemma carries {d} (l : b.Late d) :
    (Transfer.Prog.readProp ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) × Production.Row (delta% (delta% (delta% ρ.1).1).2)
       (delta% ρ.2)) (fun ρ => Production.Attends (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
      (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => Production.Row (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Desks b) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape
      (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z (delta% b.1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g)
      (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% b.2)) d)) := by
  obtain ⟨_,_,_,p⟩ := l
  (suffices q0 : ∀ (P : Production) (capture capture_1 : Shape (Production.frame P).g) (capture_2 : Bundle (Production.frame P).C capture)
     (w : Shape.Hom capture capture_1) {d : Production.Row P capture_2}, Production.StepsTo P capture_2 w d → Production.Attends P capture_2 d from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      have q6 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
      let q13 := Input.shapes (feed z)
      have q71 := fun (q1 : ShelfModel.Stage) => have q69 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q67 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
        Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q66 := (fun
        (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q10.run i)))).g) (q12 : Rep q10.stage b.R.val q11) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q4) q10)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
        Production.frame (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q15 :); have q65 := (fun (q17 : Reidx q10.stage)
        (q18 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q10.run (q17.run i))))).g) (q19 : Rep q17.stage qi1.val q18) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _
        ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i => q2 (q4.run (q10.run (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q17.run i))))) (@Transfer.Prog.models_empty q17.stage) (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q20) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ b.R.val _ (fun i => q11 (q17.run i)) q21 (@Rep.reidx _ q13 _ _ q11 q12 q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Bundle ρ.1.2.C ρ.2) _ _ q22 :); have q64 := (fun (q24 : Reidx q17.stage) (q25 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q10.run (q17.run (q24.run i)))))).C (q11 (q17.run (q24.run i))))
        (q26 : Rep q24.stage b.x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q17.run (q24.run i))))))
        (@Transfer.Prog.models_empty q24.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q24.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q17) q24))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ b.R.val _ (fun i => q11 (q17.run (q24.run i))) q27 (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q17) q24) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ qi1.val _ (fun i => q18 (q24.run i)) q28 (@Rep.reidx _ q13 _ qi1.val q18 q19 q24) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Shape.Hom ρ.1.2 ρ.2) _ _ q29 :); have q62 := (fun (q31 : Reidx q24.stage) (q32 : (i : ShelfModel.Sample) → Shape.Hom (q11 (q17.run (q24.run (q31.run i)))) (q18 (q24.run (q31.run i)))) (q33 : Rep q31.stage qi2 q32) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q17.run (q24.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q17) q24) q31) :); have q35 := (Rep.reidx (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ q11 q12 q17) q24) q31 :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        Shape (Production.frame ρ.2).g) q13 _ b.R.val _ (fun i => q11 (q17.run (q24.run (q31.run i)))) q34 q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q25
        (q31.run i)) q36 (@Rep.reidx _ _ _ b.x q25 q26 q31) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q37 :); have q61 := (fun (q39 : Reidx q31.stage)
        (q40 : (i : ShelfModel.Sample) → Production.Row (q2 (q4.run (q10.run (q17.run (q24.run (q31.run (q39.run i))))))) (q25 (q31.run (q39.run i)))) (q41 : Rep q39.stage d q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q17.run (q24.run (q31.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q4) q10) q17) q24) q31) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ b.R.val _ (fun i => q11 (q17.run (q24.run (q31.run (q39.run i))))) q42
        (@Rep.reidx _ q13 _ _ _ q35 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q13 _ qi1.val _ (fun i => q18 (q24.run (q31.run (q39.run i)))) q43 (@Rep.reidx _ q13 _ qi1.val _
        (@Rep.reidx _ q13 _ qi1.val _ (@Rep.reidx _ q13 _ qi1.val q18 q19 q24) q31) q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q25 (q31.run
        (q39.run i))) q44 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q25 q26 q31) q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) b.R qi1) _ qi2 _ (fun i => q32 (q39.run i)) q45
        (@Rep.reidx _ _ _ qi2 q32 q33 q39) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.1.2 ρ.1.2) (Desks b) _ d _ q40 q46 q41 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Production.StepsTo ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q47 :); have q60 := (fun (q49 : Reidx q39.stage) (q50 : ∀ (i : ShelfModel.Sample), Production.StepsTo (q2 (q4.run (q10.run (q17.run (q24.run (q31.run (q39.run
        (q49.run i)))))))) (q25 (q31.run (q39.run (q49.run i)))) (q32 (q39.run (q49.run i))) (q40 (q49.run i))) => have q51 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q4) q10) q17) q24) q31) q39) q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q17.run (q24.run (q31.run (q39.run (q49.run i))))))))
        (@Transfer.Prog.models_empty q49.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ b.R.val _ (fun i => q11 (q17.run (q24.run (q31.run (q39.run (q49.run i)))))) q52
        (@Rep.reidx _ q13 _ _ _ (@Rep.reidx _ q13 _ _ _ q35 q39) q49) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q25 (q31.run (q39.run (q49.run i)))) q53
        (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q25 q26 q31) q39) q49) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) (Desks b) _ d _ (fun i => q40 (q49.run i)) q54
        (@Rep.reidx _ _ _ d q40 q41 q49) :); have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.Attends ρ.1.1.1.2 ρ.1.2 ρ.2) _ _ q55 :); have q58 := (fun (q57 : ShelfModel.Sample) => q0 _ _ _ _ _ (q50 q57) :);
        (Transfer.doneBase q49.stage _ (Transfer.finish _ _ q56 q58) :) :); (Transfer.dischargeProof _ _ _ p _ q48 q60 :) :); (Transfer.discharge _ _ (Desks b) _ _ q38 q61 :) :); (Transfer.discharge _ _ (Input.Map
        (feed z) b.R qi1) _ _ q30 q62 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q23 q64 :) :); (Transfer.discharge _ _ q13 _ _ q16 q65 :) :); (Transfer.discharge _ _ q13 _ _ q9 q66 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q69 :)
      exact Transfer.doneClose _ _ q71); rename_i qc1 qc0; clear d qc1 qc0 p; intro P capture capture capture _ d p)
  exact p.attends

variable [z.toPlayhouse.OffBook]

set_option maxHeartbeats 4000000 in
instance : b.rows.NeBot := by
  apply Filter.neBot_iff.mpr
  intro h
  have e : ∅ ∈ b.rows := by rw [h]; exact Filter.mem_bot
  obtain ⟨S,f,n,s⟩ := e
  have : ∃ d, b.Pass d f ∧ b.Off d f := by
    have t := z.score
    (suffices q0 : ∀ (P : Production), (Score (Theater.P (Scenery.theater P.toScenery)) P.K0) → ∀ (capture : Shape (Production.frame P).g), ∀ (x15 : Bundle (Production.frame P).C capture), ∀ (x16 : Shape
       (Production.frame P).g), ∀ (x17 : Shape.Hom capture x16), @Exists (Production.Row P x15) (fun (d : Production.Row P x15) => @And (Production.StepsTo P x15 x17 d) (@DeskTheory.Desk.Vanish ((Scenery.theater P.toScenery).K) _
       (Off._proof_1 ⟨⟨⟨⟨⟨⟨PUnit.unit, P⟩, capture⟩, x15⟩, x16⟩, d⟩, x17⟩) ((Scenery.theater P.toScenery).scene) (Theater.P (Scenery.theater P.toScenery)) ((Production.floor P x15).Ω) (Shape.Label x16) d (Production.hear P x15 x17))) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        have q8 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
        let q15 := Input.shapes (feed z)
        let q36 := Input.Map (feed z) b.R S
        have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q72 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q70 := (fun (q6 : Reidx q4.stage) (q7 : ∀ (i : ShelfModel.Sample), Score (Theater.P (Scenery.theater (q2 (q4.run (q6.run i))).toScenery)) (q2 (q4.run (q6.run i))).K0) => have q9 := (Transfer.Prog.rep_read _ _ _ _ _ q8 _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q4) q6)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _
          ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q69 := (fun (q12 : Reidx q6.stage)
          (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q6.run (q12.run i))))).g) (q14 : Rep q12.stage b.R.val q13) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _
          ((Playhouse.showing z.toPlayhouse z.v).p) _ (fun i => q2 (q4.run (q6.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q17 := (Transfer.Prog.models_push _
          (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q6.run (q12.run i))))) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_read _ _ _ _ _ q8 _ q16) :);
          have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ b.R.val _ q13 q17 q14 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q18 :); have q68 := (fun (q20 : Reidx q12.stage)
          (q21 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q6.run (q12.run (q20.run i)))))).C (q13 (q20.run i))) (q22 : Rep q20.stage b.x q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame)
          (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q6.run (q12.run (q20.run i)))))) (@Transfer.Prog.models_empty q20.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q8 _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q20))) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q23 :);
          have q67 := (fun (q25 : Reidx q20.stage) (q26 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q6.run (q12.run (q20.run (q25.run i))))))).g) (q27 : Rep q25.stage S.val q26) =>
          have q28 := (Transfer.Prog.rep_read _ _ _ _ _ q8 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q6) q12) q20) q25)) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q6.run (q12.run (q20.run (q25.run i)))))))
          (@Transfer.Prog.models_empty q25.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ b.R.val _ (fun i => q13 (q20.run (q25.run i))) q29 (@Rep.reidx _ q15 _ _ _
          (@Rep.reidx _ q15 _ _ q13 q14 q20) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ S.val _ q26 q30 q27 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q31 :);
          have q66 := (fun (q33 : Reidx q25.stage) (q34 : (i : ShelfModel.Sample) → Shape.Hom (q13 (q20.run (q25.run (q33.run i)))) (q26 (q33.run i))) (q35 : Rep q33.stage f q34) => have q37 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q12.run (q20.run (q25.run (q33.run i))))))) (@Transfer.Prog.models_empty q33.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q4) q6) q12) q20) q25) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ b.R.val _ (fun i => q13 (q20.run (q25.run (q33.run i)))) q37 (@Rep.reidx _ q15 _ _ _
          (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ q13 q14 q20) q25) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q21 (q25.run (q33.run i))) q38
          (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q21 q22 q25) q33) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q39 :); have q60 := (fun (q41 : NSA.Obj.El (Desks b)) (q42 : Reidx q33.stage)
          (q43 : (i : ShelfModel.Sample) → Production.Row (q2 (q4.run (q6.run (q12.run (q20.run (q25.run (q33.run (q42.run i)))))))) (q21 (q25.run (q33.run (q42.run i))))) (q44 : Rep q42.stage q41 q43) => have q45 := (Rep.reidx
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q20) q25) q33) q42 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
          (fun i => q2 (q4.run (q6.run (q12.run (q20.run (q25.run (q33.run (q42.run i)))))))) (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
          (@Rep.reidx _ q15 _ _ q13 q14 q20) q25) q33) q42 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ b.R.val _ (fun i => q13 (q20.run (q25.run (q33.run (q42.run i))))) q46 q47 :);
          have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q15 _ S.val _ (fun i => q26 (q33.run (q42.run i))) q48 (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q26 q27 q33) q42) :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q21 (q25.run (q33.run (q42.run i)))) q49 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
          (@Rep.reidx _ _ _ b.x q21 q22 q25) q33) q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q36 _ f _ (fun i => q34 (q42.run i)) q50 (@Rep.reidx _ q36 _ f q34 q35 q42) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.1.2 ρ.1.2) (Desks b) _ q41 _ q43 q51 q44 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Production.StepsTo ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ (fun i => q21 (q25.run (q33.run (q42.run i)))) q48
          (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x q21 q22 q25) q33) q42) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15 _ S.val _ (fun i => q26 (q33.run
          (q42.run i))) q54 (@Rep.reidx _ q15 _ S.val _ (@Rep.reidx _ q15 _ S.val q26 q27 q33) q42) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) _ q41 _ q43 q55 q44 :);
          have q57 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q36 _ f _ (fun i => q34 (q42.run i)) q56 (@Rep.reidx _ q36 _ f q34 q35 q42) :); have q58 := (@Transfer.Prog.tr_readProp q42.stage
          ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape
          (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) × Shape.Hom ρ.1.1.1.2 ρ.1.2) (fun ρ => DeskTheory.Desk.Vanish ρ.1.2 (Production.hear ρ.1.1.1.1.1.2 ρ.1.1.1.2 ρ.2)) (Transfer.Prog.push
          ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) × Production.Row ρ.1.1.1.2 ρ.1.2) (fun ρ =>
          Shape.Hom ρ.1.1.1.2 ρ.1.2) q36 (Transfer.Prog.push ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) × Shape (Production.frame ρ.1.1.2).g) (fun ρ =>
          Production.Row ρ.1.1.1.2 ρ.1.2) (Desks b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => Shape (Production.frame ρ.1.1.2).g) q15
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
          (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) b.R.val) b.x) S.val) q41) f) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q12.run (q20.run (q25.run
          (q33.run (q42.run i)))))))⟩, q13 (q20.run (q25.run (q33.run (q42.run i))))⟩, q21 (q25.run (q33.run (q42.run i)))⟩, q26 (q33.run (q42.run i))⟩, q43 i⟩, q34 (q42.run i)⟩) q57 :); (Transfer.tr_and (Pass b q41 f)
          (Off b q41 f) _ _ q53 q58 :) :); have q61 := (@Transfer.tr_ex q33.stage (Desks b) (fun i => Production.Row (q2 (q4.run (q6.run (q12.run (q20.run (q25.run (q33.run i))))))) (q21 (q25.run (q33.run i)))) (fun d =>
          Pass b d f ∧ Off b d f) (fun i d => Production.StepsTo (q2 (q4.run (q6.run (q12.run (q20.run (q25.run (q33.run i))))))) (q21 (q25.run (q33.run i))) (q34 i) d ∧ DeskTheory.Desk.Vanish d (Production.hear (q2 (q4.run (q6.run (q12.run
          (q20.run (q25.run (q33.run i))))))) (q21 (q25.run (q33.run i))) (q34 i))) q40 q60 :); have q64 := (fun (q62 : ShelfModel.Sample) => q0 _ (q7 (q12.run (q20.run (q25.run (q33.run q62))))) (q13 (q20.run (q25.run (q33.run q62)))) (q21
          (q25.run (q33.run q62))) (q26 (q33.run q62)) (q34 q62) :); (Transfer.doneBase q33.stage _ (Transfer.finish _ _ q61 q64) :) :); (Transfer.discharge _ _ q36 _ _ q32 q66 :) :); (Transfer.discharge _ _ q15 _ _ q24 q67 :) :);
          (Transfer.discharge _ _ (Pool z b.R) _ _ q19 q68 :) :); (Transfer.discharge _ _ q15 _ _ q11 q69 :) :); (Transfer.dischargeProof _ _ _ t _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
          (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q70 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q72 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q74 :)
        exact Transfer.doneClose _ _ q76); clear f n s t; intro P t capture capture capture f)
    let := t.laws
    obtain ⟨d,p⟩ := P.steps _ f
    exact ⟨d,p,p.off⟩
  obtain ⟨d,p,u⟩ := this
  exact s (a := d) ⟨⟨S,f,n,p⟩,u⟩
