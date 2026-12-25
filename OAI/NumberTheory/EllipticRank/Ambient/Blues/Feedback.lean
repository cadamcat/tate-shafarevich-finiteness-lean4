-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Backrow
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.TwoTracks

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
namespace Run
variable (z : Run)

namespace Bench
variable {z} (b : z.Bench) {S T : z.feed.sig.Wire}

set_option maxHeartbeats 4000000 in
/-- Normalized hearing cost at a desk. -/
def listen (d : b.Desks) (g : z.Via b.R S) : ℝˢ :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C
    (delta% (delta% ρ.1).2)) × Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) × Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => ℝ) (fun ρ => Production.tOh
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
    (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) × Production.Row
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (fun ρ => Shape.Hom (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (Input.Map (feed z) b.R S) (Transfer.Prog.push
    ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame (delta% (delta% ρ.1).2)).g) × Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2))
    (fun ρ => Production.Row (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% ρ.2)) (Desks b) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Shape (Production.frame
    (delta% (delta% ρ.1).2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% (delta% ρ.1).1).2)).C (delta% (delta% ρ.1).2)) (Pool z (delta% b.1)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame
    (delta% ρ.2)).g) (fun ρ => Shape (Production.frame (delta% (delta% ρ.1).2)).g) (Input.shapes (feed z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z))
    (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% S.1)) (delta% b.2)) d) g) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
       let q11 := Input.shapes (feed z)
       have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
         (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
         have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q51 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage b.R.val q9) =>
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q11 _ b.R.val _ q9 q12 q10 :);
         have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q13 :); have q50 := (fun (q15 : Reidx q8.stage) (q16 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q8.run (q15.run i)))).C (q9 (q15.run i)))
         (q17 : Rep q15.stage b.x q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
         (Rep.reidx q3 q8) q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ b.R.val _ (fun i => q9 (q15.run i)) q18 (@Rep.reidx _ q11 _ _ q9 q10 q15) :);
         have q20 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ q16 q19 q17 :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q20 :);
         have q49 := (fun (q22 : Reidx q15.stage) (q23 : (i : ShelfModel.Sample) → Production.Row (q2 (q8.run (q15.run (q22.run i)))) (q16 (q22.run i))) (q24 : Rep q22.stage d q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ =>
         Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _
         (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q22.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q15) q22))) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q25 :); have q48 := (fun
         (q27 : Reidx q22.stage) (q28 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run (q15.run (q22.run (q27.run i)))))).g) (q29 : Rep q27.stage S.val q28) => have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q15) q22) q27)) :); have q31 := (Transfer.Prog.models_push _
         (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run (q15.run (q22.run (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.2.g) q11 _ b.R.val _ (fun i => q9 (q15.run (q22.run (q27.run i)))) q31 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ q9 q10 q15) q22) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
         Shape ρ.1.2.g) q11 _ S.val _ q28 q32 q29 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q33 :); have q46 := (fun (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Shape.Hom (q9 (q15.run
         (q22.run (q27.run (q35.run i))))) (q28 (q35.run i))) (q37 : Rep q35.stage g q36) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q15.run (q22.run (q27.run
         (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q8) q15) q22) q27) q35) :); have q39 := (Rep.reidx (@Rep.reidx _ q11 _ _ _
         (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ q9 q10 q15) q22) q27) q35 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q11 _ b.R.val _ (fun i => q9 (q15.run (q22.run (q27.run
         (q35.run i))))) q38 q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q11 _ S.val _ (fun i => q28 (q35.run i)) q40 (@Rep.reidx _ q11 _ S.val q28 q29 q35) :);
         have q42 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q16 (q22.run (q27.run (q35.run i)))) q41 (@Rep.reidx _ _ _ b.x _ (@Rep.reidx _ _ _ b.x _
         (@Rep.reidx _ _ _ b.x q16 q17 q22) q27) q35) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.2 ρ.2) (Desks b) _ d _ (fun i => q23 (q27.run (q35.run i))) q42 (@Rep.reidx _ _ _ d _
         (@Rep.reidx _ _ _ d q23 q24 q27) q35) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) (Input.Map (feed z) b.R S) _ g _ q36 q43 q37 :); have q45 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
         Production.tOh ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ (fixed ℝ) _ q44 (@Transfer.tr_std q35.stage Type ℝ) :); (Transfer.doneBase q35.stage _ q45 :) :); (Transfer.discharge _ _ (Input.Map (feed z) b.R S) _ _ q34 q46 :) :);
         (Transfer.discharge _ _ q11 _ _ q26 q48 :) :); (Transfer.discharge _ _ (Desks b) _ _ q21 q49 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q14 q50 :) :); (Transfer.discharge _ _ q11 _ _ q7 q51 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q52 :)
       exact Transfer.doneClose _ _ q54))

set_option maxHeartbeats 4000000 in
/-- Reading bundle zone size two ways (as itself, as sum on two copies)
 makes the doubling defect vanish in residue. -/
lemma noDoubling :
    z.heard b.x (Knobs.id _) =ₐ[z.G.v]
      (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Production.crowd
         (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z
         (delta% b.1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
         (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% b.2)) (fixed ℝ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
           have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
             (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
             have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q22 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage b.R.val q9) =>
             have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes
             (feed z)) _ b.R.val _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :); have q21 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2
             (q8.run (q14.run i)))).C (q9 (q14.run i))) (q16 : Rep q14.stage b.x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q14.run i)))
             (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) _ b.R.val _ (fun i => q9 (q14.run i)) q17
             (@Rep.reidx _ _ _ _ q9 q10 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ q15 q18 q16 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
             Production.crowd ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q19 (@Transfer.tr_std q14.stage Type ℝ) :); (Transfer.doneBase q14.stage _ q20 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q13 q21 :) :); (Transfer.discharge _ _ (Input.shapes
             (feed z)) _ _ q7 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q24 :)
           exact Transfer.doneClose _ _ q26))) := by
  have e : z.heard (z.combine b.x b.x) (Knobs.add b.R) =
      (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Production.crowd
         (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z
         (delta% b.1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
         (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% b.2)) (fixed ℝ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
           have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
             (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i)) (@Transfer.Prog.models_empty q1) q5 :);
             have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q22 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q8.run i))).g) (q10 : Rep q8.stage b.R.val q9) =>
             have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _
             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes
             (feed z)) _ b.R.val _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :); have q21 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2
             (q8.run (q14.run i)))).C (q9 (q14.run i))) (q16 : Rep q14.stage b.x q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q14.run i)))
             (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) _ b.R.val _ (fun i => q9 (q14.run i)) q17
             (@Rep.reidx _ _ _ _ q9 q10 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ q15 q18 q16 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
             Production.crowd ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q19 (@Transfer.tr_std q14.stage Type ℝ) :); (Transfer.doneBase q14.stage _ q20 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q13 q21 :) :); (Transfer.discharge _ _ (Input.shapes
             (feed z)) _ _ q7 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q24 :)
           exact Transfer.doneClose _ _ q26))) := by
    (suffices q0 : ∀ (P : Production) (capture : Shape (Production.frame P).g) (capture_1 : Bundle (Production.frame P).C capture), Production.heardEnt P (Bundle.prod capture_1 capture_1) (HAdd.hAdd (α := Shape.Hom
       (Shape.prod capture capture) capture) (LinearMap.fst (Grid.𝕜 (Production.frame P).g) capture.Sig capture.Sig) (LinearMap.snd (Grid.𝕜 (Production.frame P).g) capture.Sig capture.Sig)) = Production.crowd P capture_1 from (by
        set_option backward.isDefEq.respectTransparency false in
        have q6 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
        let q13 := Input.shapes (feed z)
        let q21 := combine z b.x b.x
        have q22 := @heard._proof_1 z (Knobs.prod b.R b.R) b.R q21 (Knobs.add b.R)
        have q24 := Input.pairShape._proof_1 (feed z) b.R.val b.R.val
        have q36 := Input.instAddElMap._proof_1 (feed z) (Knobs.prod b.R b.R) b.R (Knobs.fst b.R b.R) (Knobs.snd b.R b.R)
        let q38 := Input.Map (feed z) (Knobs.prod b.R b.R) b.R
        have q68 := fun (q45 : ShelfModel.Stage) => have q66 := (fun (q46 : ShelfModel.Sample → Production) (q47 : Rep q45 z.p q46) => have q48 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push q45
          (PUnit.{1}) _ _ _ _ _ q46 (@Transfer.Prog.models_empty q45) q47) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q46 i))
          (@Transfer.Prog.models_empty q45) q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q49 :); have q65 := (fun (q51 : Reidx q45) (q52 : (i : ShelfModel.Sample) → Shape (Production.frame (q46
          (q51.run i))).g) (q53 : Rep q51.stage b.R.val q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q46 (q51.run i))) (@Transfer.Prog.models_empty q51.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q51.stage) (@Rep.reidx q45 _ _ _ q46 q47 q51))) :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q13 _ b.R.val _ q52 q54 q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q55 :); have q64 := (fun (q57 : Reidx q51.stage) (q58 : (i : ShelfModel.Sample) → Bundle (Production.frame
          (q46 (q51.run (q57.run i)))).C (q52 (q57.run i))) (q59 : Rep q57.stage b.x q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q46 (q51.run (q57.run i)))
          (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q47 q51) q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ b.R.val _ (fun i => q52 (q57.run i)) q60
          (@Rep.reidx _ q13 _ _ q52 q53 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ q58 q61 q59 :); have q63 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          Production.crowd ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q62 (@Transfer.tr_std q57.stage Type ℝ) :); (Transfer.doneBase q57.stage _ q63 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q56 q64 :) :);
          (Transfer.discharge _ _ q13 _ _ q50 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Production) q66 :)
        have q81 := fun (q1 : ShelfModel.Stage) => have q79 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q77 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
          have q7 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Rep.reidx q1 _ _ _ q2 q3 q4)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ =>
          Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run i))) (@Transfer.Prog.models_empty q4.stage) q7 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q8 :); have q76 := (fun
          (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q4.run (q10.run i)))).g) (q12 : Rep q10.stage b.R.val q11) => have q14 := (Transfer.Prog.rep_read _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q4) q10)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i =>
          Production.frame (q2 (q4.run (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ b.R.val _ q11 q15 q12 :); have q17 := (Transfer.Prog.rep_readType _
          (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q16 :); have q75 := (fun (q18 : Reidx q10.stage) (q19 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q4.run (q10.run (q18.run i))))).C (q11 (q18.run i)))
          (q20 : Rep q18.stage b.x q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q10.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q4) q10) q18) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q4.run (q10.run (q18.run i))))) (@Transfer.Prog.models_empty q18.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ _ q6 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18))) :);
          have q26 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ b.R.val _ (fun i => q11 (q18.run i)) q25 (Rep.reidx q12 q18) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ b.R.val _ (fun i => q11
          (q18.run i)) q26 (Rep.reidx q12 q18) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q13 _ ((Knobs.prod b.R b.R).val) _ (fun i => Shape.prod (q11 (q18.run i)) (q11 (q18.run i))) q23
          (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q13 _ b.R.val _ (fun i => q11 (q18.run i)) q28 (Rep.reidx q12 q18) :);
          have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ b.R.val _ (fun i => q11 (q18.run i)) q25 (Rep.reidx q12 q18) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ b.R.val _ (fun i => q11
          (q18.run i)) q30 (Rep.reidx q12 q18) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Bundle ρ.1.1.2.C ρ.1.2) (Input.Ore (feed z) b.R) _ b.x _ q19 q31 q20 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle ρ.1.1.1.2.C ρ.1.2) (Input.Ore (feed z) b.R) _ b.x _ q19 q32 q20 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.prodOre._proof_2 (feed z) b.R b.R b.x b.x) _ q33 :);
          have q35 := (@Transfer.Prog.models_push q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z
          (Knobs.prod b.R b.R)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
          (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod b.R b.R).val) b.R.val) q21 (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
          (q18.run i)))⟩, Shape.prod (q11 (q18.run i)) (q11 (q18.run i))⟩, q11 (q18.run i)⟩) (fun i => Bundle.prod (q19 i) (q19 i)) q29 q34 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_6 (feed z) b.R b.R) _ q31 :);
          have q39 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q13 _ ((Knobs.prod b.R b.R).val) _ (fun i => Shape.prod (q11 (q18.run i)) (q11 (q18.run i))) q25 (Transfer.Prog.rep_read _ _ _ _ _ q24 _ q27) :);
          have q40 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q13 _ b.R.val _ (fun i => q11 (q18.run i)) q39 (Rep.reidx q12 q18) :); have q41 := (@Transfer.Prog.models_push q18.stage
          ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) (fun ρ => Shape.Hom ρ.1.2 ρ.2) q38 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q13 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) (Knobs.prod b.R b.R).val) b.R.val) (Knobs.fst b.R b.R) (fun i =>
          ⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run (q10.run (q18.run i))))⟩, Shape.prod (q11 (q18.run i)) (q11 (q18.run i))⟩, q11 (q18.run i)⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q10.run (q18.run i))))).g)
          (q11 (q18.run i)).Sig (q11 (q18.run i)).Sig) q40 q37 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_7 (feed z) b.R b.R) _ q31 :); have q43 := (@Transfer.Prog.models_push q18.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g) × Shape.Hom ρ.1.2 ρ.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q38 (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) × Shape ρ.1.2.g)
          (fun ρ => Shape.Hom ρ.1.2 ρ.2) q38 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Shape ρ.2.g) (fun ρ => Shape ρ.1.2.g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Shape ρ.2.g) q13
          (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (feed z).f) (Knobs.prod b.R b.R).val) b.R.val) (Knobs.fst b.R b.R)) (Knobs.snd b.R b.R) (fun i => ⟨⟨⟨⟨PUnit.unit, Production.frame (q2 (q4.run
          (q10.run (q18.run i))))⟩, Shape.prod (q11 (q18.run i)) (q11 (q18.run i))⟩, q11 (q18.run i)⟩, LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q10.run (q18.run i))))).g) (q11 (q18.run i)).Sig (q11 (q18.run i)).Sig⟩) (fun i =>
          LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q10.run (q18.run i))))).g) (q11 (q18.run i)).Sig (q11 (q18.run i)).Sig) q41 q42 :); have q44 := (@Transfer.Prog.models_push q18.stage
          ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z)
          (Knobs.prod b.R b.R) b.R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z
          (Knobs.prod b.R b.R)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q13 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
          (Production.frame ρ.2).g) q13 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (Knobs.prod b.R b.R).val) b.R.val) q21) (Knobs.add b.R) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run
          (q18.run i)))⟩, Shape.prod (q11 (q18.run i)) (q11 (q18.run i))⟩, q11 (q18.run i)⟩, Bundle.prod (q19 i) (q19 i)⟩) (fun i => LinearMap.fst (Grid.𝕜 (Production.frame (q2 (q4.run (q10.run (q18.run i))))).g) (q11 (q18.run i)).Sig (q11
          (q18.run i)).Sig + LinearMap.snd (Grid.𝕜 (Production.frame (q2 (q4.run (q10.run (q18.run i))))).g) (q11 (q18.run i)).Sig (q11 (q18.run i)).Sig) q35 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q43) :);
          have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q68) _ (@Transfer.Prog.models_push _ _ _ _ _ b.x _ q19 (@Transfer.Prog.models_push _ _ _ q13 _ _ _ _ q23 (Rep.reidx q12 q18)) q20) :);
          have q70 := (Transfer.tr_eq _ _ (heard z q21 (Knobs.add b.R)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q44) q69 :); have q73 := (fun (q71 : ShelfModel.Sample) => q0 (q2 (q4.run (q10.run (q18.run q71)))) (q11 (q18.run q71))
          (q19 q71) :); (Transfer.doneBase q18.stage _ (Transfer.finish _ _ q70 q73) :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q17 q75 :) :); (Transfer.discharge _ _ q13 _ _ q9 q76 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q79 :)
        exact Transfer.doneClose _ _ q81); intro P capture capture)
    exact congrArg (· / _) (P.prod_ent _ _ (fun a b => a + b))
  have i := z.size_image b.play (Knobs.id _)
  have j := z.size_image (b.play.combine b.play) (Knobs.add b.R)
  rw [Zone.image_id] at i
  rw [z.rc_combine b.play b.play] at j
  change (z.rc b.x ⊔ z.rc b.x).dim.val =ₐ[_] _ at j
  rw [sup_idem,e] at j
  exact i.symm.trans j

variable [z.toPlayhouse.OffBook]

set_option maxHeartbeats 4000000 in
/-- If a via has negligible hearing cost at a late desk, it vanishes on the pin.
 Key bridge: we'll deduce exact pin equalities via focused physical tests. -/
lemma reflect {d} (l : b.Late d) (g : z.Via b.R S)
    (low : b.listen d g ≤ₐ[z.G.v] 0) :
    b.ZeroCue g := by
  obtain ⟨T,f,n,p⟩ := l
  let k := f.pair g
  have le : z.heard b.x (Knobs.id _) + z.heard b.x k ≤
      z.heard b.x f + (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) × Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (fun ρ => ℝ) (fun ρ => Production.crowd
        (delta% (delta% (delta% ρ.1).1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame (delta% ρ.2)).g) (fun ρ => Bundle (Production.frame (delta% (delta% ρ.1).2)).C (delta% ρ.2)) (Pool z
        (delta% b.1)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame (delta% ρ.2)).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty
        (delta% z.toPlayhouse.1)) (delta% (delta% b.1).1)) (delta% b.2)) (fixed ℝ) (by
                          (set_option backward.isDefEq.respectTransparency false in
                           have q4 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
                           have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q5 := (Transfer.Prog.rep_read _ _ _ _ _ q4 _ (@Transfer.Prog.models_push q1
                             (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3) :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 i))
                             (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q6 :); have q22 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → Shape (Production.frame (q2
                             (q8.run i))).g) (q10 : Rep q8.stage b.R.val q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q2 (q8.run i)))
                             (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ q4 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ _ q2 q3 q8))) :);
                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _ b.R.val _ q9 q11 q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q12 :);
                             have q21 := (fun (q14 : Reidx q8.stage) (q15 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q8.run (q14.run i)))).C (q9 (q14.run i))) (q16 : Rep q14.stage b.x q15) =>
                             have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q8.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q8) q14) :);
                             have q18 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) _ b.R.val _ (fun i => q9 (q14.run i)) q17 (@Rep.reidx _ _ _ _ q9 q10 q14) :);
                             have q19 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ q15 q18 q16 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                             Production.crowd ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q19 (@Transfer.tr_std q14.stage Type ℝ) :); (Transfer.doneBase q14.stage _ q20 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q13 q21 :) :); (Transfer.discharge _ _
                             (Input.shapes (feed z)) _ _ q7 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q24 :)
                           exact Transfer.doneClose _ _ q26))) + b.listen d g := by
    have t := z.score
    (suffices q0 : ∀ (P : Production) (capture capture_1 : Shape (Production.frame P).g) (capture_2 : Bundle (Production.frame P).C capture)
       (f : Shape.Hom capture capture_1) {d : Production.Row P capture_2}, Production.StepsTo P capture_2 f d → Score (K := (Scenery.theater P.toScenery).K) (Theater.P (Scenery.theater P.toScenery)) P.K0 → ∀ (capture_3 : Shape
       (Production.frame P).g) (g : Shape.Hom capture capture_3), Production.heardEnt P capture_2 LinearMap.id + Production.heardEnt P (T := Shape.prod capture_1 capture_3) capture_2
       (LinearMap.prod f g) ≤ Production.heardEnt P capture_2 f + Production.crowd P capture_2 + Production.tOh P capture_2 d g from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q7 := (Playhouse.showing z.toPlayhouse z.v).p
        let q10 := fixed Frame
        let q16 := Input.shapes (feed z)
        let q30 := Pool z b.R
        let q38 := Input.Map (feed z) b.R T
        let q75 := Input.Map (feed z) b.R S
        let q76 := heard z b.x (Knobs.id b.R)
        have q77 := @instAddHy._proof_1 ℝ Real.instAdd q76 (heard z b.x k)
        let q90 := fixed ℝ
        let q109 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) q30 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
          (Production.frame ρ.2).g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) b.R.val) b.x
        have q134 := fun (q110 : ShelfModel.Stage) => have q132 := (fun (q111 : ShelfModel.Sample → Production) (q112 : Rep q110 z.p q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ q111
          (@Transfer.Prog.models_empty q110) q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame
          (q111 i)) (@Transfer.Prog.models_empty q110) q114 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q115 :); have q131 := (fun (q117 : Reidx q110) (q118 : (i : ShelfModel.Sample) → Shape (Production.frame
          (q111 (q117.run i))).g) (q119 : Rep q117.stage b.R.val q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q111 (q117.run i)))
          (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q117.stage)
          (@Rep.reidx q110 q4 _ _ q111 q112 q117))) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ b.R.val _ q118 q120 q119 :); have q122 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Bundle ρ.1.2.C ρ.2) _ _ q121 :); have q130 := (fun (q123 : Reidx q117.stage) (q124 : (i : ShelfModel.Sample) → Bundle (Production.frame (q111 (q117.run (q123.run i)))).C (q118 (q123.run i))) (q125 : Rep q123.stage b.x q124) =>
          have q126 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q111 (q117.run (q123.run i))) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx (Rep.reidx q112 q117) q123) :);
          have q127 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i => q118 (q123.run i)) q126 (@Rep.reidx _ q16 _ _ q118 q119 q123) :); have q128 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle (Production.frame ρ.1.2).C ρ.2) q30 _ b.x _ q124 q127 q125 :); have q129 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) _ q90 _ q128 (@Transfer.tr_std q123.stage Type ℝ) :);
          (Transfer.doneBase q123.stage _ q129 :) :); (Transfer.discharge _ _ q30 _ _ q122 q130 :) :); (Transfer.discharge _ _ q16 _ _ q116 q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q110 (Type 2) Production) q132 :)
        have q135 := Transfer.doneClose _ _ q134
        let q136 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q109 q90 q135
        let q137 := heard z b.x f + q136
        have q138 := @instAddHy._proof_1 ℝ Real.instAdd q137 (listen b d g)
        have q139 := @instAddHy._proof_1 ℝ Real.instAdd (heard z b.x f) q136
        have q196 := fun (q145 : ShelfModel.Stage) => have q194 := (fun (q146 : ShelfModel.Sample → Production) (q147 : Rep q145 z.p q146) => have q148 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ q146
          (@Transfer.Prog.models_empty q145) q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame
          (q146 i)) (@Transfer.Prog.models_empty q145) q149 :); have q151 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q150 :); have q193 := (fun (q152 : Reidx q145) (q153 : (i : ShelfModel.Sample) → Shape (Production.frame
          (q146 (q152.run i))).g) (q154 : Rep q152.stage b.R.val q153) => have q155 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q146 (q152.run i)))
          (@Transfer.Prog.models_empty q152.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q152.stage)
          (@Rep.reidx q145 q4 _ _ q146 q147 q152))) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ b.R.val _ q153 q155 q154 :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Bundle ρ.1.2.C ρ.2) _ _ q156 :); have q192 := (fun (q158 : Reidx q152.stage) (q159 : (i : ShelfModel.Sample) → Bundle (Production.frame (q146 (q152.run (q158.run i)))).C (q153 (q158.run i))) (q160 : Rep q158.stage b.x q159) =>
          have q161 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q146 (q152.run (q158.run i))) (@Transfer.Prog.models_empty q158.stage) (Rep.reidx (Rep.reidx q147 q152) q158) :);
          have q162 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i => q153 (q158.run i)) q161 (@Rep.reidx _ q16 _ _ q153 q154 q158) :); have q163 := (Transfer.Prog.models_push _ (fun ρ =>
          Bundle (Production.frame ρ.1.2).C ρ.2) q30 _ b.x _ q159 q162 q160 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q163 :); have q191 := (fun (q165 : Reidx q158.stage)
          (q166 : (i : ShelfModel.Sample) → Production.Row (q146 (q152.run (q158.run (q165.run i)))) (q159 (q165.run i))) (q167 : Rep q165.stage d q166) => have q168 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _
          (fun i => Production.frame (q146 (q152.run (q158.run (q165.run i))))) (@Transfer.Prog.models_empty q165.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _
          (@Transfer.Prog.models_empty q165.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q147 q152) q158) q165))) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q168 :); have q190 := (fun
          (q170 : Reidx q165.stage) (q171 : (i : ShelfModel.Sample) → Shape (Production.frame (q146 (q152.run (q158.run (q165.run (q170.run i)))))).g) (q172 : Rep q170.stage S.val q171) => have q173 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q170.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q147 q152) q158) q165) q170)) :);
          have q174 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q146 (q152.run (q158.run (q165.run (q170.run i)))))) (@Transfer.Prog.models_empty q170.stage) q173 :);
          have q175 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ b.R.val _ (fun i => q153 (q158.run (q165.run (q170.run i)))) q174 (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _
          (@Rep.reidx _ q16 _ _ q153 q154 q158) q165) q170) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q16 _ S.val _ q171 q175 q172 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Shape.Hom ρ.1.2 ρ.2) _ _ q176 :); have q189 := (fun (q178 : Reidx q170.stage) (q179 : (i : ShelfModel.Sample) → Shape.Hom (q153 (q158.run (q165.run (q170.run (q178.run i))))) (q171 (q178.run i))) (q180 : Rep q178.stage g q179) =>
          have q181 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q146 (q152.run (q158.run (q165.run (q170.run (q178.run i)))))) (@Transfer.Prog.models_empty q178.stage) (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx q147 q152) q158) q165) q170) q178) :); have q182 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _
          (@Rep.reidx _ q16 _ _ q153 q154 q158) q165) q170) q178 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i => q153 (q158.run (q165.run (q170.run
          (q178.run i))))) q181 q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q16 _ S.val _ (fun i => q171 (q178.run i)) q183 (@Rep.reidx _ q16 _ S.val q171 q172 q178) :);
          have q185 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) q30 _ b.x _ (fun i => q159 (q165.run (q170.run (q178.run i)))) q184 (@Rep.reidx _ q30 _ b.x _ (@Rep.reidx _ q30 _ b.x _
          (@Rep.reidx _ q30 _ b.x q159 q160 q165) q170) q178) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.2 ρ.2) (Desks b) _ d _ (fun i => q166 (q170.run (q178.run i))) q185 (@Rep.reidx _ _ _ d _
          (@Rep.reidx _ _ _ d q166 q167 q170) q178) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q75 _ g _ q179 q186 q180 :); have q188 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          Production.tOh ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ q90 _ q187 (@Transfer.tr_std q178.stage Type ℝ) :); (Transfer.doneBase q178.stage _ q188 :) :); (Transfer.discharge _ _ q75 _ _ q177 q189 :) :);
          (Transfer.discharge _ _ q16 _ _ q169 q190 :) :); (Transfer.discharge _ _ (Desks b) _ _ q164 q191 :) :); (Transfer.discharge _ _ q30 _ _ q157 q192 :) :); (Transfer.discharge _ _ q16 _ _ q151 q193 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q145 (Type 2) Production) q194 :)
        have q224 := fun (q1 : ShelfModel.Stage) => have q222 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q220 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
          (frameOf._proof_1 q7) _ q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run i))) (@Transfer.Prog.models_empty q5.stage) q9 :);
          have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q11 :); have q219 := (fun (q13 : Reidx q5.stage) (q14 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q13.run i)))).g)
          (q15 : Rep q13.stage b.R.val q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run i)))) (@Transfer.Prog.models_empty q13.stage)
          (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q13.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q3 q5) q13))) :);
          have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q17 :); have q218 := (fun (q19 : Reidx q13.stage) (q20 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q13.run (q19.run i))))).g)
          (q21 : Rep q19.stage T.val q20) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run (q13.run (q19.run i)))) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q5) q13) q19) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run
          (q13.run (q19.run i))))) (@Transfer.Prog.models_empty q19.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ b.R.val _ (fun i => q14 (q19.run i)) q24 (@Rep.reidx _ q16 _ _ q14 q15 q19) :);
          have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q25 :); have q217 := (fun (q27 : Reidx q19.stage) (q28 : (i : ShelfModel.Sample) → Bundle (Production.frame (q2 (q5.run (q13.run (q19.run
          (q27.run i)))))).C (q14 (q19.run (q27.run i)))) (q29 : Rep q27.stage b.x q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q19.run
          (q27.run i)))))) (@Transfer.Prog.models_empty q27.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q27.stage)
          (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q19) q27))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ b.R.val _ (fun i => q14 (q19.run (q27.run i))) q31 (@Rep.reidx _ q16 _ _ _
          (@Rep.reidx _ q16 _ _ q14 q15 q19) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q16 _ T.val _ (fun i => q20 (q27.run i)) q32 (@Rep.reidx _ q16 _ T.val q20 q21 q27) :);
          have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q33 :); have q216 := (fun (q35 : Reidx q27.stage) (q36 : (i : ShelfModel.Sample) → Shape.Hom (q14 (q19.run (q27.run (q35.run i)))) (q20 (q27.run
          (q35.run i)))) (q37 : Rep q35.stage f q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q19.run (q27.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q19) q27) q35) :); have q40 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ q14 q15 q19) q27) q35 :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i => q14 (q19.run (q27.run (q35.run i)))) q39 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Production.frame ρ.1.2).C ρ.2) q30 _ b.x _ (fun i => q28 (q35.run i)) q41 (@Rep.reidx _ q30 _ b.x q28 q29 q35) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Row ρ.1.1.2 ρ.2) _ _ q42 :); have q215 := (fun
          (q44 : Reidx q35.stage) (q45 : (i : ShelfModel.Sample) → Production.Row (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run i))))))) (q28 (q35.run (q44.run i)))) (q46 : Rep q44.stage d q45) =>
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run i))))))) (@Transfer.Prog.models_empty q44.stage) (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q19) q27) q35) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i => q14
          (q19.run (q27.run (q35.run (q44.run i))))) q47 (@Rep.reidx _ q16 _ _ _ q40 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q16 _ T.val _ (fun i => q20 (q27.run (q35.run
          (q44.run i)))) q48 (@Rep.reidx _ q16 _ T.val _ (@Rep.reidx _ q16 _ T.val _ (@Rep.reidx _ q16 _ T.val q20 q21 q27) q35) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Bundle
          (Production.frame ρ.1.1.2).C ρ.1.2) q30 _ b.x _ (fun i => q28 (q35.run (q44.run i))) q49 (@Rep.reidx _ q30 _ b.x _ (@Rep.reidx _ q30 _ b.x q28 q29 q35) q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape.Hom ρ.1.1.2 ρ.1.2) q38 _ f _ (fun i => q36 (q44.run i)) q50 (@Rep.reidx _ q38 _ f q36 q37 q44) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Production.Row ρ.1.1.1.1.2 ρ.1.2) (Desks b) _ d _ q45 q51 q46 :);
          have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => Production.StepsTo ρ.1.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q52 :); have q214 := (fun (q54 : Reidx q44.stage) (q55 : ∀ (i : ShelfModel.Sample), Production.StepsTo (q2 (q5.run (q13.run
          (q19.run (q27.run (q35.run (q44.run (q54.run i)))))))) (q28 (q35.run (q44.run (q54.run i)))) (q36 (q44.run (q54.run i))) (q45 (q54.run i))) => have q56 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q13) q19) q27) q35) q44) q54 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q19.run (q27.run (q35.run
          (q44.run (q54.run i)))))))) (@Transfer.Prog.models_empty q54.stage) q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => Score (Theater.P (Scenery.theater ρ.2.toScenery)) ρ.2.K0) _ _ q57 :); have q92 := (Rep.reidx
          (@Rep.reidx _ q16 _ T.val _ (@Rep.reidx _ q16 _ T.val _ (@Rep.reidx _ q16 _ T.val q20 q21 q27) q35) q44) q54 :); have q213 := (fun (q59 : Reidx q54.stage) (q60 : ∀ (i : ShelfModel.Sample), Score (Theater.P (Scenery.theater (q2
          (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run i))))))))).toScenery)) (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run i))))))))).K0) => have q61 := (Transfer.Prog.models_push _
          (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run i)))))))))) (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10
          (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ _ _ q56 q59))) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Shape ρ.2.g) _ _ q61 :); have q81 := (Rep.reidx (@Rep.reidx _ q30 _ b.x _ (@Rep.reidx _ q30 _ b.x _ (@Rep.reidx _ q30 _ b.x q28 q29 q35) q44) q54) q59 :); have q212 := (fun (q63 : Reidx q59.stage)
          (q64 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run i))))))))))).g) (q65 : Rep q63.stage S.val q64) =>
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q7 _ _ (@Transfer.Prog.models_empty q63.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q56 q59) q63)) :);
          have q67 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run i)))))))))))
          (@Transfer.Prog.models_empty q63.stage) q66 :); have q68 := (Rep.reidx (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ (@Rep.reidx _ q16 _ _ _ q40 q44) q54) q59) q63 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.2.g) q16 _ b.R.val _ (fun i => q14 (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run i)))))))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q16 _ S.val _ q64 q69 q65 :);
          have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q70 :); have q99 := (Rep.reidx (@Rep.reidx _ q38 _ f _ (@Rep.reidx _ q38 _ f _ (@Rep.reidx _ q38 _ f q36 q37 q44) q54) q59) q63 :); have q211 := (fun
          (q72 : Reidx q63.stage) (q73 : (i : ShelfModel.Sample) → Shape.Hom (q14 (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))) (q64 (q72.run i))) (q74 : Rep q72.stage g q73) =>
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (@Transfer.Prog.models_empty q72.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q56 q59) q63) q72) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i => q14 (q19.run (q27.run
          (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))) q78 (@Rep.reidx _ q16 _ _ _ q68 q72) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q16 _ b.R.val _ (fun i => q14 (q19.run
          (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))) q79 (@Rep.reidx _ q16 _ _ _ q68 q72) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _
          (fun i => q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) q80 (Rep.reidx (Rep.reidx q81 q63) q72) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q7 _ (fun i => q2 (q5.run (q13.run
          (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (@Transfer.Prog.models_empty q72.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q56 q59) q63) q72) :);
          have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 q7) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Frame) q10 _ ((feed z).f) _ (fun i => Production.frame (q2 (q5.run (q13.run (q19.run (q27.run
          (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))))))) (@Transfer.Prog.models_empty q72.stage) q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ b.R.val _ (fun i => q14 (q19.run (q27.run
          (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))) q85 (@Rep.reidx _ q16 _ _ _ q68 q72) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.knobs._proof_1 (feed z) b.R) _ q86 :);
          have q88 := (@Transfer.Prog.models_push q72.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ =>
          Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) b.R b.R) (Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle
          (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q16 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) b.R.val) b.R.val) b.x) (Knobs.id b.R) (fun i => ⟨⟨⟨⟨PUnit.unit, q2
          (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))⟩, q14 (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))⟩, q14 (q19.run (q27.run (q35.run (q44.run
          (q54.run (q59.run (q63.run (q72.run i))))))))⟩, q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))⟩) (fun i => LinearMap.id) q82 q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@heard._proof_1 z b.R b.R b.x
          (Knobs.id b.R)) _ q88 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q76 _ (fun i => Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))))))
          (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) LinearMap.id) (@Transfer.Prog.models_empty q72.stage) q89 :); have q93 := (Rep.reidx (Rep.reidx (Rep.reidx q92 q59) q63) q72 :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q16 _ T.val _ (fun i => q20 (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))) q85 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape ρ.1.2.g) q16 _ S.val _ (fun i => q64 (q72.run i)) q94 (@Rep.reidx _ q16 _ S.val q64 q65 q72) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.pairShape._proof_1 (feed z) T.val S.val) _ q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q16 _ ((Knobs.prod T S).val) _ (fun i => Shape.prod (q20 (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))) (q64
          (q72.run i))) q79 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) _ b.x _ (fun i => q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) q97
          (Rep.reidx (Rep.reidx q81 q63) q72) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q16 _ T.val _ (fun i => q20 (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))) q86 q93 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.1.2.g) q16 _ S.val _ (fun i => q64 (q72.run i)) q100 (Rep.reidx q65 q72) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) q38 _ f _
          (fun i => q36 (q44.run (q54.run (q59.run (q63.run (q72.run i)))))) q101 (Rep.reidx q99 q72) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape.Hom ρ.1.1.1.2 ρ.1.2) q75 _ g _ q73 q102 q74 :);
          have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@Input.knobs._proof_5 (feed z) T S b.R f g) _ q103 :); have q105 := (@Transfer.Prog.models_push q72.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
          (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) × Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.2) (Input.Map (feed z) b.R (Knobs.prod T S)) (Transfer.Prog.push
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Shape (Production.frame ρ.1.2).g) (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) (Pool z b.R) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Shape (Production.frame ρ.1.2).g) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q16
          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) b.R.val) (Knobs.prod T S).val) b.x) k (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run
          (q72.run i))))))))))⟩, q14 (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))⟩, Shape.prod (q20 (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))) (q64 (q72.run i))⟩, q28
          (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))⟩) (fun i => LinearMap.prod (q36 (q44.run (q54.run (q59.run (q63.run (q72.run i)))))) (q73 i)) q98 q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
          (@heard._proof_1 z b.R (Knobs.prod T S) b.x k) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (heard z b.x k) _ (fun (i : ShelfModel.Sample) => Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run
          (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (T := Shape.prod (q20 (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))) (q64 (q72.run i))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run
          (q72.run i))))))) (LinearMap.prod (q36 (q44.run (q54.run (q59.run (q63.run (q72.run i)))))) (q73 i))) q91 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (q76 + heard z b.x k) _ (fun
          (i : ShelfModel.Sample) => Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run
          (q72.run i))))))) LinearMap.id + Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (T := Shape.prod (q20 (q27.run (q35.run (q44.run (q54.run (q59.run
          (q63.run (q72.run i)))))))) (q64 (q72.run i))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) (LinearMap.prod (q36 (q44.run (q54.run (q59.run (q63.run (q72.run i)))))) (q73 i)))
          (@Transfer.Prog.models_empty q72.stage) (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q107) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@heard._proof_1 z b.R T b.x f) _ (@Transfer.Prog.models_push _ _ _ q38 _ f _ _
          (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q16 _ T.val _ _ q79 q93) (Rep.reidx (Rep.reidx q81 q63) q72)) (Rep.reidx q99 q72)) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _
          (heard z b.x f) _ (fun i => Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) (q36
          (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) (@Transfer.Prog.models_empty q72.stage) q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ q135 _ (@Transfer.Prog.models_push _ _ _ q30 _ b.x _ _
          (@Transfer.Prog.models_push _ _ _ q16 _ _ _ _ q78 (@Rep.reidx _ q16 _ _ _ q68 q72)) (Rep.reidx (Rep.reidx q81 q63) q72)) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ q136 _ (fun i => Production.crowd (q2
          (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))) q141 q142 :); have q144 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q90 _ q137 _ (fun i => Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i)))))))
          (q36 (q44.run (q54.run (q59.run (q63.run (q72.run i)))))) + Production.crowd (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run
          (q63.run (q72.run i)))))))) (@Transfer.Prog.models_empty q72.stage) (Transfer.Prog.rep_read _ _ _ _ _ q139 _ q143) :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q16 _ b.R.val _ (fun i =>
          q14 (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))) q78 (@Rep.reidx _ q16 _ _ _ q68 q72) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.1.2).g) q16 _ S.val _
          (fun i => q64 (q72.run i)) q197 (Rep.reidx q65 q72) :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.1.2).C ρ.1.2) q30 _ b.x _ (fun i => q28 (q35.run (q44.run (q54.run (q59.run (q63.run
          (q72.run i))))))) q198 (Rep.reidx (Rep.reidx q81 q63) q72) :); have q200 := (Rep.reidx (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d _ (@Rep.reidx _ _ _ d q45 q46 q54) q59) q63) q72 :); have q201 := (Transfer.Prog.models_push _
          (fun ρ => Production.Row ρ.1.1.1.2 ρ.2) (Desks b) _ d _ (fun i => q45 (q54.run (q59.run (q63.run (q72.run i))))) q199 q200 :); have q202 := (Transfer.Prog.models_push _ (fun ρ =>
          Shape.Hom ρ.1.1.1.2 ρ.1.1.2) q75 _ g _ q73 q201 q74 :); have q203 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q196) _ q202 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (listen b d g) _
          (fun i => Production.tOh (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) (q45 (q54.run (q59.run (q63.run
          (q72.run i))))) (q73 i)) q144 q203 :); have q205 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q90 _ (q137 + listen b d g) _ (fun i => Production.heardEnt (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run
          (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) (q36 (q44.run (q54.run (q59.run (q63.run (q72.run i)))))) + Production.crowd (q2 (q5.run (q13.run (q19.run (q27.run (q35.run
          (q44.run (q54.run (q59.run (q63.run (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) + Production.tOh (q2 (q5.run (q13.run (q19.run (q27.run (q35.run (q44.run (q54.run (q59.run (q63.run
          (q72.run i))))))))))) (q28 (q35.run (q44.run (q54.run (q59.run (q63.run (q72.run i))))))) (q45 (q54.run (q59.run (q63.run (q72.run i))))) (q73 i)) q108 (Transfer.Prog.rep_read _ _ _ _ _ q138 _ q204) :);
          have q206 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q205 :); have q209 := (fun (q207 : ShelfModel.Sample) => q0 _ _ _ _ _ (q55 (q59.run (q63.run (q72.run q207)))) (q60 (q63.run (q72.run q207))) (q64
          (q72.run q207)) (q73 q207) :); (Transfer.doneBase q72.stage _ (Transfer.finish _ _ q206 q209) :) :); (Transfer.discharge _ _ q75 _ _ q71 q211 :) :); (Transfer.discharge _ _ q16 _ _ q62 q212 :) :);
          (Transfer.dischargeProof _ _ _ t _ q58 q213 :) :); (Transfer.dischargeProof _ _ _ p _ q53 q214 :) :); (Transfer.discharge _ _ (Desks b) _ _ q43 q215 :) :); (Transfer.discharge _ _ q38 _ _ q34 q216 :) :);
          (Transfer.discharge _ _ q30 _ _ q26 q217 :) :); (Transfer.discharge _ _ q16 _ _ q18 q218 :) :); (Transfer.discharge _ _ q16 _ _ q12 q219 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q220 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q222 :)
        exact Transfer.doneClose _ _ q224); clear d g low f n p k t; intro P capture capture capture f d p t capture g)
    have := t.laws
    exact Production.StepsTo.bounds p _
  have dim : ((z.rc b.x).image k).dim ≤ ((z.rc b.x).image f).dim := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (base z).G
     let q3 := Zone.dim (Zone.image (rc z b.x) k)
     let q4 := Zone.dim (Zone.image (rc z b.x) f)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Scale.R.val q3
     let q9 := Scale.R.val q4
     let q10 := Tropic.Op.sub q7 q8 q9
     let q11 := Tropic.Step.one q7
     let q12 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
       (Production.frame ρ.2).g) (Input.shapes (feed z)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) b.R.val) b.x
     have q16 := frameOf._proof_1 ((Playhouse.showing z.toPlayhouse z.v).p)
     have q38 := fun (q13 : ShelfModel.Stage) => have q36 := (fun (q14 : ShelfModel.Sample → Production) (q15 : Rep q13 z.p q14) => have q17 := (Transfer.Prog.rep_read _ _ _ _ _ q16 _ (@Transfer.Prog.models_push q13
       (PUnit.{1}) _ _ _ _ _ q14 (@Transfer.Prog.models_empty q13) q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q14 i))
       (@Transfer.Prog.models_empty q13) q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q18 :); have q34 := (fun (q20 : Reidx q13) (q21 : (i : ShelfModel.Sample) → Shape (Production.frame (q14 (q20.run i))).g)
       (q22 : Rep q20.stage b.R.val q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q14 (q20.run i))) (@Transfer.Prog.models_empty q20.stage)
       (@Transfer.Prog.rep_read _ _ _ _ _ _ q16 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx q13 _ _ _ q14 q15 q20))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
       Shape ρ.2.g) (Input.shapes (feed z)) _ b.R.val _ q21 q23 q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Bundle ρ.1.2.C ρ.2) _ _ q24 :); have q33 := (fun (q26 : Reidx q20.stage) (q27 : (i : ShelfModel.Sample) → Bundle
       (Production.frame (q14 (q20.run (q26.run i)))).C (q21 (q26.run i))) (q28 : Rep q26.stage b.x q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q14 (q20.run (q26.run i)))
       (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q15 q20) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) (Input.shapes (feed z)) _ b.R.val _ (fun i => q21 (q26.run i)) q29
       (@Rep.reidx _ _ _ _ q21 q22 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Bundle (Production.frame ρ.1.2).C ρ.2) (Pool z b.R) _ b.x _ q27 q30 q28 :); have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) _ (fixed ℝ) _ q31 (@Transfer.tr_std q26.stage Type ℝ) :); (Transfer.doneBase q26.stage _ q32 :) :); (Transfer.discharge _ _ (Pool z b.R) _ _ q25 q33 :) :); (Transfer.discharge _ _ (Input.shapes
       (feed z)) _ _ q19 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 (Type 2) Production) q36 :)
     have q39 := Transfer.doneClose _ _ q38
     have q40 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 2 q10 39 rfl rfl
     have q41 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 3 q9 39 rfl rfl
     have q42 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 4 q8 39 rfl rfl
     have q43 := Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 (Tropic.Op.subRow q7 q8 q9)
     have q44 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 5 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 39 rfl rfl) q9 _ q41 (@Tropic.Op.subRow q7 q9 _))
     have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) _ q44
     have q46 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 9 (heard z b.x (Knobs.id b.R)) 39 rfl rfl
     have q47 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 8 (heard z b.x k) 39 rfl rfl
     have q48 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 10 (heard z b.x
       (Knobs.id b.R) + heard z b.x k) 39 rfl rfl
     have q49 := @Eq.refl (Hy ℝ) (heard z b.x (Knobs.id b.R) + heard z b.x k)
     have q50 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q47 _ _ q48 q49)
     have q51 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 6 (heard z b.x f) 39 rfl rfl
     have q52 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 11 (Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) 39 rfl rfl
     have q53 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 12 (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) 39 rfl rfl
     have q54 := @Eq.refl (Hy ℝ) (heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
     have q55 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.radd _ _ _ _ q51 _ _ q52 _ _ q53 q54)
     have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 7 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 8 _ 39 rfl rfl) q8 _ q42 (@Tropic.Op.subRow q7 q8 _)) _ q55
     have q57 := Tropic.Op.subRow q7 (listen b d g) (Tropic.Step.zero q7)
     have q58 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 17 (listen b d g - 0) 39 rfl rfl
     have q59 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 18 (Tropic.Step.zero q7) 39 rfl rfl
     have q60 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 13 (listen b d g) 39 rfl rfl
     have q61 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 19 _ 39 rfl rfl) _ _ q58 _ _ (@Tropic.spot_intro q7 _ 0 _ 39 rfl rfl) (@Tropic.Op.subRow q7 _ _))
     have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 q57) _ q61
     have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 16 _ 39 rfl rfl) _ _ q52 _ _ q46 (@Tropic.Op.subRow q7 _ _))) _ q62
     have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ _ _ q53 _ _ (@Tropic.spot_intro q7 _ 13 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 14 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 _ _ _
       (@Tropic.spot_intro q7 _ 15 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 14 _ 39 rfl rfl) _ _ q48 (@Tropic.Op.subRow q7 _ _))) _ q63
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q56) _ q64
     have q66 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q7))
     have q67 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q59 q66)
     let q72 := Tropic.Step.two q7
     let q83 := Q 300000000
     have q85 := fun (q82 : Tropic.Good q7 false false q83) => @Iff.mp (0 < q83) (¬Tropic.Good q7 true true q83) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q83) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q83 true q82)
     have q86 := Tropic.Step.cmp_link q7 (Scale.v (base z).r) q83 q11 (@And.right _ _ (@QS_cmp _)) q85
     have q89 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 5 (q9 - heard z b.x f) 39 rfl rfl
     have q90 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 1 q11 39 rfl rfl
     have q91 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2) q11 (q9 - heard z b.x f)) (@Iff.refl _) (@size_image _ _ T _ (@play z b) f)
     have q92 := Tropic.checked q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3 (fun h =>
                                        q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h => heard z b.x k)
                                        fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
     have q98 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                           (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                           heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 7 (q8 - heard z b.x k) 39 rfl rfl
     have q103 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                            (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                            heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 16 (heard z b.x (Knobs.id b.R) - Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) 39 rfl rfl
     have q104 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                            (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                            heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 15 (Tropic.Op.sub q7 (heard z b.x
       (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) 39 rfl rfl
     have q105 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
       (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (@Tropic.Op.leSub q7 _ _) le
     have q107 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                            (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                            heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 0 (max (listen b d g - 0) 0) 39 rfl rfl
     have q108 := Tropic.Op.maxX q7 (listen b d g - 0) (Tropic.Step.zero q7)
     have q109 := Tropic.spot_intro q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3
                                            (fun h => q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h =>
                                            heard z b.x k) fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) 19 (Tropic.Op.sub q7 (max (listen b d g - 0) 0)
       (listen b d g - 0)) 39 rfl rfl
     have q110 := Tropic.Lin.ofGood _ _ true q10 false _ _ q109 q108
     have q119 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2) q11 (max (listen b d g - 0) 0)) (@Iff.refl _) low
     have q121 := Tropic.checked q7 ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3 (fun h =>
                                         q9) fun h => q8))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h => heard z b.x k)
                                         fun h => heard z b.x (Knobs.id b.R))))) (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h =>
       heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ =>
       Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16 (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x
       (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)
       (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
     have q123 := fun (q1 : ¬q3 ≤ q4) => have q71 := (fun (q69 : Tropic.Good q7 false false q10) => have q70 := (@Iff.mpr _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q69) :); (q1 (Iff.mpr
       (@RTrop.le q2 q3 q4) q70) :) :); have q78 := (fun (q75 : q8 = q9) => have q76 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 q9) q75) :); have q77 := (@Iff.mpr _ (Tropic.Good q7 true true q10)
       (Tropic.Op.leSub q7 q8 q9) q76 :); (q1 (Iff.mpr (@RTrop.le q2 q3 q4) q77) :) :); have q79 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q3 q4) (Iff.mpr (@Iff.refl _) q78) :); have q81 := (fun (q74 : ¬Tropic.Cmp q7
       (Scale.v q2) q11 q10) => @Iff.mp _ (¬¬Grow (Scale.v q2) 1 (q8 - q9)) (@Iff.refl _) q79 (@Iff.mpr _ _ (@Iff.refl _) q74) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 1 q11 39 rfl rfl) _ _ q40
       (Classical.byContradiction q81) q86 (@Tropic.Mag.rootMark q7 _) :); have q94 := (fun (q68 : Tropic.Promo q7 false q10 (q9 - heard z b.x f)) => have q73 := (Tropic.Step.cmp_link _ q72 _ _
       (@Tropic.Step.promo_cmp q7 q10 _ _ q68) q71 :); have q88 := (Tropic.Mag.plus _ _ _ _ q87 _ (@Tropic.Mag.weak q7 _ _ q72 q10 _ q40 _ _ (@Tropic.spot_intro q7 _ 5 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q68) q71
       (@Tropic.Mag.twoMark q7 _)) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q89 _ _ q90 q91 q73 _ q88 q92 :); (Tropic.Mag.finish _ _ q93 :) :); have q97 := (fun (q95 : Tropic.Promo q7 true q10 (q8 - heard z b.x k)) =>
       have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 7 _ 39 rfl rfl) _ _ q90 (@Iff.mp _ _ (@Iff.refl _) (@size_image z _ _ _ (@play z b) k)) (@Tropic.Step.cmp_link q7 q72 q10 _
       (@Tropic.Step.promo_cmp q7 q10 _ _ q95) q71) _ (@Tropic.Mag.plus q7 _ _ _ q87 _ (@Tropic.Mag.weak q7 _ _ q72 q10 _ q40 _ _ (@Tropic.spot_intro q7 _ 7 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q95) q71
       (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 _ _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q96 :) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q89 q94)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q98 q97) :); have q102 := (fun (q100 : Tropic.Promo q7 false q10 (heard z b.x (Knobs.id b.R) - Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39)) =>
       have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 16 _ 39 rfl rfl) _ _ q90 (@Iff.mp _ _ (@Iff.refl _) (@noDoubling z b)) (@Tropic.Step.cmp_link q7 q72 q10 _ (@Tropic.Step.promo_cmp q7 q10 _ _ q100) q71) _
       (@Tropic.Mag.plus q7 _ _ _ q87 _ (@Tropic.Mag.weak q7 _ _ q72 q10 _ q40 _ _ (@Tropic.spot_intro q7 _ 16 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q100) q71 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 _ _ 39 rfl rfl) :);
       (Tropic.Mag.finish _ _ q101 :) :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q104 q105) (Tropic.Pack.spot (Nat.pow 39 16))
       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q103 q102) :); have q115 := (fun (q113 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le q2 q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q8 q9) q113)) :); have q117 := (fun
       (q5 : ¬Tropic.Promo q7 true q10 (max (listen b d g - 0) 0)) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q107 q5) (Tropic.Pack.spot
       (Nat.pow 39 19)) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q67 _ q99) _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q111) :); (Tropic.Lin.finish q7
       ({ base := 39, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => max (listen b d g - 0) 0) fun h => q11) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3 (fun h => q9) fun h => q8)))
            (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q9 - heard z b.x f) fun h => heard z b.x f) (Tropic.fork q7 7 (fun h => q8 - heard z b.x k) (Tropic.fork q7 8 (fun h => heard z b.x k) fun h => heard z b.x (Knobs.id b.R)))))
            (Tropic.fork q7 14 (Tropic.fork q7 11 (Tropic.fork q7 10 (fun h => heard z b.x (Knobs.id b.R) + heard z b.x k) fun h => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
       (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 12 (fun h => heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
       (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 13 (fun h => listen b d g) fun h => heard z b.x f + Transfer.Prog.read
       ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g))) (Tropic.fork q7 16
       (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 (heard z b.x (Knobs.id b.R) + heard z b.x k) (heard z b.x f + Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) × Bundle
       (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39 + listen b d g)) fun h => heard z b.x (Knobs.id b.R) - Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
       (Production.frame ρ.2).g) × Bundle (Production.frame ρ.1.2).C ρ.2) (fun ρ => ℝ) (fun ρ => Production.crowd ρ.1.1.2 ρ.2) q12 (fixed ℝ) q39) (Tropic.fork q7 17 (fun h => listen b d g - 0) (Tropic.fork q7 18 (fun h =>
       Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 (max (listen b d g - 0) 0) (listen b d g - 0))))) }) true q10 true (Tropic.Pack.spot (Nat.pow 39 2)) (@Tropic.spot_intro q7 _ 2 q10 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 39 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 17)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.spot
       (Nat.pow 39 19))))) q112 0 (@Tropic.checked q7 _ _ 39 rfl rfl) q115 :) :); have q118 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q117) :); have q120 := (Tropic.Mag.plus _ _ _ _ q87 _
       (@Tropic.Mag.weak q7 _ _ q72 q10 _ q40 _ _ q107 q118 q71 (@Tropic.Mag.twoMark q7 _)) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ q107 _ _ q90 q119 (Tropic.Step.cmp_link _ q72 _ _ q118 q71) _ q120 q121 :);
       (Tropic.Mag.finish _ _ q122 :)
     exact Classical.byContradiction q123)
  have e : (z.rc b.x).ker k = (z.rc b.x).ker f := by
    apply Zone.eq_of_le_of_dim_ge
    · rw [Zone.le_iff]
      intro x hx
      obtain ⟨hx, hzero⟩ := Zone.mem_ker.mp hx
      rw [show z.C.act k x = (z.C.act f x).pair (z.C.act g x) from HX.act_pair ..] at hzero
      have hz := congrArg Pin.fst hzero
      exact Zone.mem_ker.mpr ⟨hx, by simpa only [Pin.fst_pair, Pin.fst_zero] using hz⟩
    · linarith only [dim, (z.rc b.x).dim_ker_add_image f, (z.rc b.x).dim_ker_add_image k]
  have m : b.a ∈ₕ (z.rc b.x).ker k :=
    e.symm ▸ Zone.mem_ker.mpr ⟨b.mem,n⟩
  have mz := (Zone.mem_ker.mp m).2
  rw [show z.C.act k b.a = (z.C.act f b.a).pair (z.C.act g b.a) from HX.act_pair ..] at mz
  have hz := congrArg Pin.snd mz
  change z.C.act g b.a = 0
  simpa only [Pin.snd_pair, Pin.snd_zero] using hz
