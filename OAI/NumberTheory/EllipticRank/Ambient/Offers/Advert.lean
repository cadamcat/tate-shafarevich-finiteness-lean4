-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.OffBook

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

def Playhouse.Adverts (z : Playhouse) : Obj :=
  Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))

abbrev Advert (z : Playhouse) := z.Adverts.El

namespace Advert
variable {z : Playhouse} (f : Advert z)

def x : z.Pod ⟶ᵢ (fixed ℝ) := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Pad (delta% (delta% ρ.1).2).toScenery → ℝ) (fun ρ => (delta% ρ.2).x) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (Arr (Playhouse.Pod z) (fixed ℝ)) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q17 := fun (q1 : ShelfModel.Stage) => have q15 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q13 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                                     (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 (q4.run i)).toScenery)
                                     (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage)
                                     (@Rep.reidx q1 _ _ z.p q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q7 (@Transfer.tr_std q4.stage Type ℝ) :);
                                     have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                     (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q10 q6 :);
                                     have q12 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Pad ρ.1.2.toScenery → ℝ) (fun ρ => ρ.2.x) (Transfer.Prog.push
                                     ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) f) (Arr
                                     (Playhouse.Pod z) (fixed ℝ)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q11 q9 :); (Transfer.doneBase q4.stage _ q12 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _
                                     (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q13 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q15 :)
                                   exact Transfer.doneClose _ _ q17))
def y : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => (delta% ρ.2).y) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
  (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery)
                     (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                     have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.y) _ (fixed ℝ) _ q8
                     (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                     (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                   exact Transfer.doneClose _ _ q14))
def s : Slot := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Stamp) (fun ρ => (delta% ρ.2).s) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
  (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed Stamp) (by
                    (set_option backward.isDefEq.respectTransparency false in
                     have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery)
                       (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                       have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => ρ.2.s) _ (fixed Stamp) _ q8
                       (@Transfer.tr_std q4.stage Type Stamp) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                       (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                     exact Transfer.doneClose _ _ q14))
def A : z.Pod ⟶ᵢ z.Col := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Cols (delta% (delta% ρ.1).2).toScenery) (fun ρ => (delta% ρ.2).A) (Transfer.Prog.push
  ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (Arr (Playhouse.Pod z)
  (Playhouse.Col z)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               let q12 := (Playhouse.high z).k
                               have q32 := fun (q1 : ShelfModel.Stage) => have q30 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q28 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                                 (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 (q4.run i)).toScenery)
                                 (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage)
                                 (@Rep.reidx q1 _ _ z.p q2 q3 q4))) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                 (Rep.reidx q3 q4) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2
                                 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q10 :); have q13 := (Transfer.Prog.models_push _
                                 (fun ρ => StationField) (fixed StationField) _ q12 _ (fun i => (q2 (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 Gal(ρ.2.K/ℚ)) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q12) _ (fun i => Gal((q2 (q4.run i)).K/ℚ))
                                 (@Transfer.Prog.models_empty q4.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((Playhouse.high z).L) _ (fun i => (q2 (q4.run i)).L)
                                 (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q10) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q10 :); have q18 := (Transfer.Prog.models_push _
                                 (fun ρ => Type) (GermKit.U.standard Type) _ ((Playhouse.high z).L) _ (fun i => (q2 (q4.run i)).L) q16 q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q12 _
                                 (fun i => (q2 (q4.run i)).toStationField) q18 q11 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q15 q20 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                 ρ.1.2 → ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Col z) _ (fun i => Gal((q2 (q4.run i)).K/ℚ) → Matrix (q2 (q4.run i)).L (q2
                                 (q4.run i)).L (q2 (q4.run i)).K) q7 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                 (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
                                 (Playhouse.Adverts z) _ f _ q5 q25 q6 :); have q27 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Cols ρ.1.2.toScenery) (fun ρ => ρ.2.A)
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) f) (Arr
                                 (Playhouse.Pod z) (Playhouse.Col z)) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q26 q24 :); (Transfer.doneBase q4.stage _ q27 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _
                                 (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q28 :) :);
                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q30 :)
                               exact Transfer.doneClose _ _ q32))

def mk (s : Slot) (x : z.Pod ⟶ᵢ (fixed ℝ)) (y : ℝˢ) (A : z.Pod ⟶ᵢ z.Col) :
    Advert z :=
  Transfer.Prog.read ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad (delta% ρ.2).toScenery → ℝ)) × ℝ) × Stamp) × (Scenery.Pad
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery → Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2).L (delta% (delta% (delta% (delta% ρ.1).1).1).2).L
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)) (fun ρ => Flyer (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery) (fun ρ =>
    { x := (delta% (delta% (delta% (delta% ρ.1).1).1).2), y := (delta% (delta% (delta% ρ.1).1).2), s := (delta% (delta% ρ.1).2), A := (delta% ρ.2) }) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad
    (delta% ρ.2).toScenery → ℝ)) × ℝ) × Stamp) (fun ρ => Scenery.Pad (delta% (delta% (delta% (delta% ρ.1).1).1).2).toScenery → Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2).L
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).L (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (Arr (Playhouse.Pod z) (Playhouse.Col z)) (Transfer.Prog.push ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad
    (delta% ρ.2).toScenery → ℝ)) × ℝ) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad (delta% ρ.2).toScenery → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad (delta% ρ.2).toScenery → ℝ) (Arr (Playhouse.Pod z) (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) x) y) s) A)
    (Playhouse.Adverts z) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q21 := (Playhouse.high z).k
       have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _
         ((Playhouse.showing z View.high).p) _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _
         (fun i => ℝ) q6 (@Transfer.tr_std q1 Type ℝ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q50 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → Scenery.Pad (q2
         (q9.run i)).toScenery → ℝ) (q11 : Rep q9.stage x q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 (q9.run i)).toScenery)
         (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (@Rep.reidx q1 _ _ z.p q2 q3 q9))) :);
         have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
         (sceneOf._proof_1 z.p) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q9.run i)).toScenery) (@Transfer.Prog.models_empty q9.stage) q18 :);
         have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q21 _ (fun i => (q2 (q9.run i)).toStationField)
         (@Transfer.Prog.models_empty q9.stage) q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q21) _
         (fun i => Gal((q2 (q9.run i)).K/ℚ)) (@Transfer.Prog.models_empty q9.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((Playhouse.high z).L) _ (fun i => (q2 (q9.run i)).L)
         (@Transfer.Prog.models_empty q9.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q19) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ ((Playhouse.high z).L) _ (fun i => (q2 (q9.run i)).L) q25 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q21 _ (fun i => (q2
         (q9.run i)).toStationField) q27 q20 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat
         (Playhouse.high z)) _ (fun i => Matrix (q2 (q9.run i)).L (q2 (q9.run i)).L (q2 (q9.run i)).K) q24 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Col z) _ (fun i => Gal((q2 (q9.run i)).K/ℚ) → Matrix (q2 (q9.run i)).L (q2 (q9.run i)).L (q2 (q9.run i)).K) q16 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 → ρ.2) _ _ q32 :); have q48 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q9.stage y q12) => have q46 := (fun (q14 : ShelfModel.Sample → Stamp) (q15 : Rep q9.stage s q14) => have q44 := (fun (q34 : Reidx q9.stage)
         (q35 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q9.run (q34.run i))).toScenery → Gal((q2 (q9.run (q34.run i))).K/ℚ) → Matrix (q2 (q9.run (q34.run i))).L (q2 (q9.run (q34.run i))).L (q2 (q9.run (q34.run i))).K)
         (q36 : Rep q34.stage A q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q9.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx
         (Rep.reidx q3 q9) q34) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) (Arr (Playhouse.Pod z) (fixed ℝ)) _ x _ (fun i => q10 (q34.run i)) q37 (@Rep.reidx _ _ _ x q10 q11 q34) :);
         have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q12 (q34.run i)) q38 (Rep.reidx q13 q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q14
         (q34.run i)) q39 (Rep.reidx q15 q34) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Arr (Playhouse.Pod z)
         (Playhouse.Col z)) _ A _ q35 q40 q36 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q37 :); have q43 := (@Transfer.Prog.fits q34.stage
         ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) × (Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ =>
         Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => { x := ρ.1.1.1.2, y := ρ.1.1.2, s := ρ.1.2, A := ρ.2 }) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) (fun ρ =>
         Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Arr (Playhouse.Pod z) (Playhouse.Col z)) (Transfer.Prog.push
         ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) (fun ρ => ℝ) (fixed ℝ)
         (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) (Arr (Playhouse.Pod z) (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
         (fixed Production) Transfer.Prog.empty z.p) x) y) s) A) (Playhouse.Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q9.run (q34.run i))⟩, q10 (q34.run i)⟩, q12 (q34.run i)⟩, q14 (q34.run i)⟩, q35 i⟩) q41 q42 :);
         (Transfer.doneBase q34.stage _ q43 :) :); (Transfer.discharge _ _ (Arr (Playhouse.Pod z) (Playhouse.Col z)) _ _ q33 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type Stamp) q46 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℝ) q48 :) :); (Transfer.discharge _ _ (Arr (Playhouse.Pod z) (fixed ℝ)) _ _ q8 q50 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q52 :)
       exact Transfer.doneClose _ _ q54))

section
variable (s : Slot) (x : z.Pod ⟶ᵢ (fixed ℝ)) (y : ℝˢ) (A : z.Pod ⟶ᵢ z.Col)
@[simp] theorem x_mk : (mk s x y A).x = x := by (suffices q0 : ∀ (P : Production) (x : Scenery.Pad P.toScenery → ℝ) (y : ℝ) (s : Stamp)
                                                   (A : Scenery.Pad P.toScenery → Gal(P.K/ℚ) → Matrix P.L P.L P.K), { x := x, y := y, s := s, A := A : Flyer P.toScenery }.x = x from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed Production
                                                    let q7 := GermKit.U.standard Type
                                                    let q8 := Playhouse.Pod z
                                                    let q15 := Arr q8 (fixed ℝ)
                                                    let q27 := fixed StationField
                                                    let q28 := (Playhouse.high z).k
                                                    let q44 := Arr q8 (Playhouse.Col z)
                                                    have q61 := fun (q45 : ShelfModel.Stage) => have q59 := (fun (q46 : ShelfModel.Sample → Production) (q47 : Rep q45 z.p q46) => have q57 := (fun (q48 : Reidx q45)
                                                      (q49 : (i : ShelfModel.Sample) → Flyer (q46 (q48.run i)).toScenery) (q50 : Rep q48.stage (mk s x y A) q49) => have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i =>
                                                      Scenery.Pad (q46 (q48.run i)).toScenery) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q48.stage) (@Rep.reidx q45 q4 _ z.p q46 q47 q48))) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q51
                                                      (@Transfer.tr_std q48.stage Type ℝ) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Production) q4 _ z.p _ (fun i => q46 (q48.run i)) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx q47 q48) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
                                                      (Playhouse.Adverts z) _ (mk s x y A) _ q49 q54 q50 :); have q56 := (@Transfer.Prog.fits q48.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
                                                      Scenery.Pad ρ.1.2.toScenery → ℝ) (fun ρ => ρ.2.x) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z)
                                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mk s x y A)) q15 (fun i => ⟨⟨PUnit.unit, q46 (q48.run i)⟩, q49 i⟩) q55 q53 :);
                                                      (Transfer.doneBase q48.stage _ q56 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q45 _ _ _ _ (@Transfer.Prog.models_push q45
                                                      (PUnit.{1}) _ q4 _ z.p _ q46 (@Transfer.Prog.models_empty q45) q47)) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45 (Type 2) Production) q59 :)
                                                    have q111 := fun (q63 : ShelfModel.Stage) => have q109 := (fun (q64 : ShelfModel.Sample → Production) (q65 : Rep q63 z.p q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Production) q4 _ ((Playhouse.showing z View.high).p) _ q64 (@Transfer.Prog.models_empty q63) q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery) _ _ q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q64 i).toScenery)
                                                      (@Transfer.Prog.models_empty q63) q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q68 (@Transfer.tr_std q63 Type ℝ) :);
                                                      have q70 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q69 :); have q108 := (fun (q71 : Reidx q63) (q72 : (i : ShelfModel.Sample) → Scenery.Pad (q64
                                                      (q71.run i)).toScenery → ℝ) (q73 : Rep q71.stage x q72) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q64 (q71.run i)).toScenery)
                                                      (@Transfer.Prog.models_empty q71.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q71.stage)
                                                      (@Rep.reidx q63 q4 _ z.p q64 q65 q71))) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q64 (q71.run i)).toScenery)
                                                      (@Transfer.Prog.models_empty q71.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx q63 q4 _ z.p q64 q65 q71))) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q79 :);
                                                      have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) q27 _ q28 _ (fun i => (q64 (q71.run i)).toStationField) (@Transfer.Prog.models_empty q71.stage) q80 :);
                                                      have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (NF.Gal q28) _ (fun i => Gal((q64
                                                      (q71.run i)).K/ℚ)) (@Transfer.Prog.models_empty q71.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q64 (q71.run i)).L)
                                                      (@Transfer.Prog.models_empty q71.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q79) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q79 :);
                                                      have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q64 (q71.run i)).L) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      StationField) q27 _ q28 _ (fun i => (q64 (q71.run i)).toStationField) q86 q80 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q87 :);
                                                      have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q64 (q71.run i)).L (q64 (q71.run i)).L (q64 (q71.run i)).K) q83 q88 :);
                                                      have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Col z) _ (fun i => Gal((q64
                                                      (q71.run i)).K/ℚ) → Matrix (q64 (q71.run i)).L (q64 (q71.run i)).L (q64 (q71.run i)).K) q78 q90 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :);
                                                      have q106 := (fun (q74 : ShelfModel.Sample → ℝ) (q75 : Rep q71.stage y q74) => have q104 := (fun (q76 : ShelfModel.Sample → Stamp) (q77 : Rep q71.stage s q76) => have q103 := (fun
                                                      (q93 : Reidx q71.stage) (q94 : (i : ShelfModel.Sample) → Scenery.Pad (q64 (q71.run (q93.run i))).toScenery → Gal((q64 (q71.run (q93.run i))).K/ℚ) → Matrix (q64 (q71.run (q93.run i))).L
                                                      (q64 (q71.run (q93.run i))).L (q64 (q71.run (q93.run i))).K) (q95 : Rep q93.stage A q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q64
                                                      (q71.run (q93.run i))) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx (Rep.reidx q65 q71) q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery → ℝ) q15 _ x _ (fun i => q72 (q93.run i)) q96 (@Rep.reidx _ q15 _ x q72 q73 q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _
                                                      (fun i => q74 (q93.run i)) q97 (Rep.reidx q75 q93) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q76 (q93.run i)) q98
                                                      (Rep.reidx q77 q93) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q44 _ A _ q94 q99 q95 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Flyer ρ.2.toScenery) _ _ q96 :); have q102 := (@Transfer.Prog.fits q93.stage
                                                      ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) × (Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K))
                                                      (fun ρ => Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => { x := ρ.1.1.1.2, y := ρ.1.1.2, s := ρ.1.2, A := ρ.2 }) (Transfer.Prog.push
                                                      ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q44 (Transfer.Prog.push
                                                      ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery → ℝ) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) x) y) s) A) (Playhouse.Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q64
                                                      (q71.run (q93.run i))⟩, q72 (q93.run i)⟩, q74 (q93.run i)⟩, q76 (q93.run i)⟩, q94 i⟩) q100 q101 :); (Transfer.doneBase q93.stage _ q102 :) :);
                                                      (Transfer.discharge _ _ q44 _ _ q92 q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71.stage Type Stamp) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q71.stage Type ℝ) q106 :) :); (Transfer.discharge _ _ q15 _ _ q70 q108 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q63 (Type 2) Production) q109 :)
                                                    have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q130 := (fun (q5 : Reidx q1)
                                                      (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q2 (q5.run i)).toScenery)
                                                      (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q5.stage)
                                                      (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :);
                                                      have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q129 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run
                                                      (q12.run i))).toScenery → ℝ) (q14 : Rep q12.stage x q13) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run
                                                      (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q20 :);
                                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q2 (q5.run (q12.run i))).toScenery) (@Transfer.Prog.models_empty q12.stage) q21 :);
                                                      have q23 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :);
                                                      have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2
                                                      (q5.run (q12.run i))).toScenery) (@Transfer.Prog.models_empty q12.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q25 :);
                                                      have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) q27 _ q28 _ (fun i => (q2 (q5.run (q12.run i))).toStationField) (@Transfer.Prog.models_empty q12.stage) q26 :);
                                                      have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (NF.Gal q28) _ (fun i => Gal((q2 (q5.run
                                                      (q12.run i))).K/ℚ)) (@Transfer.Prog.models_empty q12.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run
                                                      (q12.run i))).L) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q25) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q25 :);
                                                      have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run (q12.run i))).L) q32 q33 :); have q35 := (Transfer.Prog.models_push _
                                                      (fun ρ => StationField) q27 _ q28 _ (fun i => (q2 (q5.run (q12.run i))).toStationField) q34 q26 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q2 (q5.run (q12.run i))).L (q2
                                                      (q5.run (q12.run i))).L (q2 (q5.run (q12.run i))).K) q31 q36 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _
                                                      (fun ρ => Type) q7 _ (Playhouse.Col z) _ (fun i => Gal((q2 (q5.run (q12.run i))).K/ℚ) → Matrix (q2 (q5.run (q12.run i))).L (q2 (q5.run (q12.run i))).L (q2 (q5.run
                                                      (q12.run i))).K) q22 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q127 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q12.stage y q16) =>
                                                      have q125 := (fun (q18 : ShelfModel.Sample → Stamp) (q19 : Rep q12.stage s q18) => have q124 := (fun (q41 : Reidx q12.stage) (q42 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run
                                                      (q12.run (q41.run i)))).toScenery → Gal((q2 (q5.run (q12.run (q41.run i)))).K/ℚ) → Matrix (q2 (q5.run (q12.run (q41.run i)))).L (q2 (q5.run (q12.run (q41.run i)))).L (q2 (q5.run (q12.run
                                                      (q41.run i)))).K) (q43 : Rep q41.stage A q42) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q41.run i))))
                                                      (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q41) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q15 _ x _
                                                      (fun i => q13 (q41.run i)) q62 (@Rep.reidx _ q15 _ x q13 q14 q41) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q16 (q41.run i)) q112
                                                      (Rep.reidx q17 q41) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q18 (q41.run i)) q113 (Rep.reidx q19 q41) :);
                                                      have q115 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q44 _ A _ q42 q114 q43 :);
                                                      have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q111) _ q115 :); have q117 := (@Transfer.Prog.models_push q41.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mk s x y A) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run
                                                      (q41.run i)))⟩) (fun i => { x := q13 (q41.run i), y := q16 (q41.run i), s := q18 (q41.run i), A := q42 i }) q62 q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q61) _ q117 :); have q119 := (Transfer.tr_eq _ _ (Advert.x (mk s x y A)) _ _ _ q118 (@Rep.reidx _ q15 _ x q13 q14 q41) :); have q122 := (fun
                                                      (q120 : ShelfModel.Sample) => q0 (q2 (q5.run (q12.run (q41.run q120)))) (q13 (q41.run q120)) (q16 (q41.run q120)) (q18 (q41.run q120)) (q42 q120) :); (Transfer.doneBase q41.stage _
                                                      (Transfer.finish _ _ q119 q122) :) :); (Transfer.discharge _ _ q44 _ _ q40 q124 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Stamp) q125 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q127 :) :); (Transfer.discharge _ _ q15 _ _ q11 q129 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                      (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q132 :)
                                                    exact Transfer.doneClose _ _ q134); clear s x y A x_mk; intro P x y s A); rfl
@[simp] theorem y_mk : (mk s x y A).y = y := by (suffices q0 : ∀ (P : Production) (x : Scenery.Pad P.toScenery → ℝ) (y : ℝ) (s : Stamp)
                                                   (A : Scenery.Pad P.toScenery → Gal(P.K/ℚ) → Matrix P.L P.L P.K), { x := x, y := y, s := s, A := A : Flyer P.toScenery }.y = y from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed Production
                                                    let q7 := GermKit.U.standard Type
                                                    let q14 := Arr (Playhouse.Pod z) (fixed ℝ)
                                                    let q26 := fixed StationField
                                                    let q27 := (Playhouse.high z).k
                                                    let q43 := Arr (Playhouse.Pod z) (Playhouse.Col z)
                                                    have q57 := fun (q44 : ShelfModel.Stage) => have q55 := (fun (q45 : ShelfModel.Sample → Production) (q46 : Rep q44 z.p q45) => have q53 := (fun (q47 : Reidx q44)
                                                      (q48 : (i : ShelfModel.Sample) → Flyer (q45 (q47.run i)).toScenery) (q49 : Rep q47.stage (mk s x y A) q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
                                                      (fun i => q45 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q46 q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _
                                                      (mk s x y A) _ q48 q50 q49 :); have q52 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.y) _ (fixed ℝ) _ q51 (@Transfer.tr_std q47.stage Type ℝ) :);
                                                      (Transfer.doneBase q47.stage _ q52 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q44 _ _ _ _ (@Transfer.Prog.models_push q44
                                                      (PUnit.{1}) _ q4 _ z.p _ q45 (@Transfer.Prog.models_empty q44) q46)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 2) Production) q55 :)
                                                    have q107 := fun (q59 : ShelfModel.Stage) => have q105 := (fun (q60 : ShelfModel.Sample → Production) (q61 : Rep q59 z.p q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Production) q4 _ ((Playhouse.showing z View.high).p) _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q60 i).toScenery)
                                                      (@Transfer.Prog.models_empty q59) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q64 (@Transfer.tr_std q59 Type ℝ) :);
                                                      have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q104 := (fun (q67 : Reidx q59) (q68 : (i : ShelfModel.Sample) → Scenery.Pad (q60
                                                      (q67.run i)).toScenery → ℝ) (q69 : Rep q67.stage x q68) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q60
                                                      (q67.run i)).toScenery) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx q59 q4 _ z.p q60 q61 q67))) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _
                                                      (fun i => (q60 (q67.run i)).toScenery) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _
                                                      (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx q59 q4 _ z.p q60 q61 q67))) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1
                                                      (sceneOf z.p)) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => (q60 (q67.run i)).toStationField)
                                                      (@Transfer.Prog.models_empty q67.stage) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) q7 _ (NF.Gal q27) _ (fun i => Gal((q60 (q67.run i)).K/ℚ)) (@Transfer.Prog.models_empty q67.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                      ((Playhouse.high z).L) _ (fun i => (q60 (q67.run i)).L) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q81 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => ρ.2.L) _ _ q75 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q60 (q67.run i)).L) q80 q81 :);
                                                      have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => (q60 (q67.run i)).toStationField) q82 q76 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q60 (q67.run i)).L (q60
                                                      (q67.run i)).L (q60 (q67.run i)).K) q79 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                      (Playhouse.Col z) _ (fun i => Gal((q60 (q67.run i)).K/ℚ) → Matrix (q60 (q67.run i)).L (q60 (q67.run i)).L (q60 (q67.run i)).K) q74 q86 :); have q88 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q102 := (fun (q70 : ShelfModel.Sample → ℝ) (q71 : Rep q67.stage y q70) => have q100 := (fun (q72 : ShelfModel.Sample → Stamp)
                                                      (q73 : Rep q67.stage s q72) => have q99 := (fun (q89 : Reidx q67.stage) (q90 : (i : ShelfModel.Sample) → Scenery.Pad (q60 (q67.run (q89.run i))).toScenery → Gal((q60 (q67.run
                                                      (q89.run i))).K/ℚ) → Matrix (q60 (q67.run (q89.run i))).L (q60 (q67.run (q89.run i))).L (q60 (q67.run (q89.run i))).K) (q91 : Rep q89.stage A q90) =>
                                                      have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q60 (q67.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx
                                                      (Rep.reidx q61 q67) q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q14 _ x _ (fun i => q68 (q89.run i)) q92
                                                      (@Rep.reidx _ q14 _ x q68 q69 q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q70 (q89.run i)) q93 (Rep.reidx q71 q89) :);
                                                      have q95 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q72 (q89.run i)) q94 (Rep.reidx q73 q89) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q43 _ A _ q90 q95 q91 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Flyer ρ.2.toScenery) _ _ q92 :); have q98 := (@Transfer.Prog.fits q89.stage
                                                      ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) × (Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K))
                                                      (fun ρ => Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => { x := ρ.1.1.1.2, y := ρ.1.1.2, s := ρ.1.2, A := ρ.2 }) (Transfer.Prog.push
                                                      ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q43 (Transfer.Prog.push
                                                      ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery → ℝ) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) x) y) s) A) (Playhouse.Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q60
                                                      (q67.run (q89.run i))⟩, q68 (q89.run i)⟩, q70 (q89.run i)⟩, q72 (q89.run i)⟩, q90 i⟩) q96 q97 :); (Transfer.doneBase q89.stage _ q98 :) :); (Transfer.discharge _ _ q43 _ _ q88 q99 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type Stamp) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type ℝ) q102 :) :);
                                                      (Transfer.discharge _ _ q14 _ _ q66 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Production) q105 :)
                                                    have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q126 := (fun (q5 : Reidx q1)
                                                      (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2
                                                      (q5.run i)).toScenery) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q8
                                                      (@Transfer.tr_std q5.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q125 := (fun (q11 : Reidx q5.stage)
                                                      (q12 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q11.run i))).toScenery → ℝ) (q13 : Rep q11.stage x q12) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _
                                                      ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :);
                                                      have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i =>
                                                      Scenery.Pad (q2 (q5.run (q11.run i))).toScenery) (@Transfer.Prog.models_empty q11.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
                                                      (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q22 :);
                                                      have q24 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q11.run i))).toScenery)
                                                      (@Transfer.Prog.models_empty q11.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q24 :); have q28 := (Transfer.Prog.models_push _
                                                      (fun ρ => StationField) q26 _ q27 _ (fun i => (q2 (q5.run (q11.run i))).toStationField) (@Transfer.Prog.models_empty q11.stage) q25 :); have q29 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (NF.Gal q27) _ (fun i => Gal((q2 (q5.run (q11.run i))).K/ℚ))
                                                      (@Transfer.Prog.models_empty q11.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run (q11.run i))).L)
                                                      (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q24) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q24 :);
                                                      have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run (q11.run i))).L) q31 q32 :); have q34 := (Transfer.Prog.models_push _
                                                      (fun ρ => StationField) q26 _ q27 _ (fun i => (q2 (q5.run (q11.run i))).toStationField) q33 q25 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q2 (q5.run (q11.run i))).L (q2
                                                      (q5.run (q11.run i))).L (q2 (q5.run (q11.run i))).K) q30 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _
                                                      (fun ρ => Type) q7 _ (Playhouse.Col z) _ (fun i => Gal((q2 (q5.run (q11.run i))).K/ℚ) → Matrix (q2 (q5.run (q11.run i))).L (q2 (q5.run (q11.run i))).L (q2 (q5.run
                                                      (q11.run i))).K) q21 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q123 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q11.stage y q15) =>
                                                      have q121 := (fun (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q11.stage s q17) => have q120 := (fun (q40 : Reidx q11.stage) (q41 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run
                                                      (q11.run (q40.run i)))).toScenery → Gal((q2 (q5.run (q11.run (q40.run i)))).K/ℚ) → Matrix (q2 (q5.run (q11.run (q40.run i)))).L (q2 (q5.run (q11.run (q40.run i)))).L (q2 (q5.run (q11.run
                                                      (q40.run i)))).K) (q42 : Rep q40.stage A q41) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q11.run (q40.run i))))
                                                      (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q40) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q14 _ x _
                                                      (fun i => q12 (q40.run i)) q58 (@Rep.reidx _ q14 _ x q12 q13 q40) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q15 (q40.run i)) q108
                                                      (Rep.reidx q16 q40) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q17 (q40.run i)) q109 (Rep.reidx q18 q40) :);
                                                      have q111 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q43 _ A _ q41 q110 q42 :);
                                                      have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q111 :); have q113 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mk s x y A) (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run
                                                      (q40.run i)))⟩) (fun i => { x := q12 (q40.run i), y := q15 (q40.run i), s := q17 (q40.run i), A := q41 i }) q58 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q57) _ q113 :); have q115 := (Transfer.tr_eq _ _ (Advert.y (mk s x y A)) _ _ _ q114 (Rep.reidx q16 q40) :); have q118 := (fun (q116 : ShelfModel.Sample) => q0 (q2
                                                      (q5.run (q11.run (q40.run q116)))) (q12 (q40.run q116)) (q15 (q40.run q116)) (q17 (q40.run q116)) (q41 q116) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q115 q118) :) :);
                                                      (Transfer.discharge _ _ q43 _ _ q39 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type Stamp) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q11.stage Type ℝ) q123 :) :); (Transfer.discharge _ _ q14 _ _ q10 q125 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q126 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q128 :)
                                                    exact Transfer.doneClose _ _ q130); clear s x y A y_mk; intro P x y s A); rfl
@[simp] theorem s_mk : (mk s x y A).s = s := by (suffices q0 : ∀ (P : Production) (x : Scenery.Pad P.toScenery → ℝ) (y : ℝ) (s : Stamp)
                                                   (A : Scenery.Pad P.toScenery → Gal(P.K/ℚ) → Matrix P.L P.L P.K), { x := x, y := y, s := s, A := A : Flyer P.toScenery }.s = s from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed Production
                                                    let q7 := GermKit.U.standard Type
                                                    let q14 := Arr (Playhouse.Pod z) (fixed ℝ)
                                                    let q26 := fixed StationField
                                                    let q27 := (Playhouse.high z).k
                                                    let q43 := Arr (Playhouse.Pod z) (Playhouse.Col z)
                                                    have q57 := fun (q44 : ShelfModel.Stage) => have q55 := (fun (q45 : ShelfModel.Sample → Production) (q46 : Rep q44 z.p q45) => have q53 := (fun (q47 : Reidx q44)
                                                      (q48 : (i : ShelfModel.Sample) → Flyer (q45 (q47.run i)).toScenery) (q49 : Rep q47.stage (mk s x y A) q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
                                                      (fun i => q45 (q47.run i)) (@Transfer.Prog.models_empty q47.stage) (Rep.reidx q46 q47) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _
                                                      (mk s x y A) _ q48 q50 q49 :); have q52 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => ρ.2.s) _ (fixed Stamp) _ q51 (@Transfer.tr_std q47.stage Type Stamp) :);
                                                      (Transfer.doneBase q47.stage _ q52 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q44 _ _ _ _ (@Transfer.Prog.models_push q44
                                                      (PUnit.{1}) _ q4 _ z.p _ q45 (@Transfer.Prog.models_empty q44) q46)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44 (Type 2) Production) q55 :)
                                                    have q107 := fun (q59 : ShelfModel.Stage) => have q105 := (fun (q60 : ShelfModel.Sample → Production) (q61 : Rep q59 z.p q60) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Production) q4 _ ((Playhouse.showing z View.high).p) _ q60 (@Transfer.Prog.models_empty q59) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q60 i).toScenery)
                                                      (@Transfer.Prog.models_empty q59) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q64 (@Transfer.tr_std q59 Type ℝ) :);
                                                      have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q65 :); have q104 := (fun (q67 : Reidx q59) (q68 : (i : ShelfModel.Sample) → Scenery.Pad (q60
                                                      (q67.run i)).toScenery → ℝ) (q69 : Rep q67.stage x q68) => have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q60
                                                      (q67.run i)).toScenery) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx q59 q4 _ z.p q60 q61 q67))) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _
                                                      (fun i => (q60 (q67.run i)).toScenery) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _
                                                      (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx q59 q4 _ z.p q60 q61 q67))) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1
                                                      (sceneOf z.p)) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => (q60 (q67.run i)).toStationField)
                                                      (@Transfer.Prog.models_empty q67.stage) q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Type) q7 _ (NF.Gal q27) _ (fun i => Gal((q60 (q67.run i)).K/ℚ)) (@Transfer.Prog.models_empty q67.stage) q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                      ((Playhouse.high z).L) _ (fun i => (q60 (q67.run i)).L) (@Transfer.Prog.models_empty q67.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q75) :); have q81 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => ρ.2.L) _ _ q75 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q60 (q67.run i)).L) q80 q81 :);
                                                      have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) q26 _ q27 _ (fun i => (q60 (q67.run i)).toStationField) q82 q76 :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q60 (q67.run i)).L (q60
                                                      (q67.run i)).L (q60 (q67.run i)).K) q79 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                      (Playhouse.Col z) _ (fun i => Gal((q60 (q67.run i)).K/ℚ) → Matrix (q60 (q67.run i)).L (q60 (q67.run i)).L (q60 (q67.run i)).K) q74 q86 :); have q88 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => ρ.1.2 → ρ.2) _ _ q87 :); have q102 := (fun (q70 : ShelfModel.Sample → ℝ) (q71 : Rep q67.stage y q70) => have q100 := (fun (q72 : ShelfModel.Sample → Stamp)
                                                      (q73 : Rep q67.stage s q72) => have q99 := (fun (q89 : Reidx q67.stage) (q90 : (i : ShelfModel.Sample) → Scenery.Pad (q60 (q67.run (q89.run i))).toScenery → Gal((q60 (q67.run
                                                      (q89.run i))).K/ℚ) → Matrix (q60 (q67.run (q89.run i))).L (q60 (q67.run (q89.run i))).L (q60 (q67.run (q89.run i))).K) (q91 : Rep q89.stage A q90) =>
                                                      have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q60 (q67.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx
                                                      (Rep.reidx q61 q67) q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q14 _ x _ (fun i => q68 (q89.run i)) q92
                                                      (@Rep.reidx _ q14 _ x q68 q69 q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q70 (q89.run i)) q93 (Rep.reidx q71 q89) :);
                                                      have q95 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q72 (q89.run i)) q94 (Rep.reidx q73 q89) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q43 _ A _ q90 q95 q91 :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Flyer ρ.2.toScenery) _ _ q92 :); have q98 := (@Transfer.Prog.fits q89.stage
                                                      ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) × (Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K))
                                                      (fun ρ => Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => { x := ρ.1.1.1.2, y := ρ.1.1.2, s := ρ.1.2, A := ρ.2 }) (Transfer.Prog.push
                                                      ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q43 (Transfer.Prog.push
                                                      ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery → ℝ) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) x) y) s) A) (Playhouse.Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q60
                                                      (q67.run (q89.run i))⟩, q68 (q89.run i)⟩, q70 (q89.run i)⟩, q72 (q89.run i)⟩, q90 i⟩) q96 q97 :); (Transfer.doneBase q89.stage _ q98 :) :); (Transfer.discharge _ _ q43 _ _ q88 q99 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type Stamp) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67.stage Type ℝ) q102 :) :);
                                                      (Transfer.discharge _ _ q14 _ _ q66 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59 (Type 2) Production) q105 :)
                                                    have q130 := fun (q1 : ShelfModel.Stage) => have q128 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q126 := (fun (q5 : Reidx q1)
                                                      (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2
                                                      (q5.run i)).toScenery) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q8
                                                      (@Transfer.tr_std q5.stage Type ℝ) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q125 := (fun (q11 : Reidx q5.stage)
                                                      (q12 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q11.run i))).toScenery → ℝ) (q13 : Rep q11.stage x q12) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _
                                                      ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :);
                                                      have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Pod z) _ (fun i =>
                                                      Scenery.Pad (q2 (q5.run (q11.run i))).toScenery) (@Transfer.Prog.models_empty q11.stage) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
                                                      (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q22 :);
                                                      have q24 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q11.run i))).toScenery)
                                                      (@Transfer.Prog.models_empty q11.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q24 :); have q28 := (Transfer.Prog.models_push _
                                                      (fun ρ => StationField) q26 _ q27 _ (fun i => (q2 (q5.run (q11.run i))).toStationField) (@Transfer.Prog.models_empty q11.stage) q25 :); have q29 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (NF.Gal q27) _ (fun i => Gal((q2 (q5.run (q11.run i))).K/ℚ))
                                                      (@Transfer.Prog.models_empty q11.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run (q11.run i))).L)
                                                      (@Transfer.Prog.models_empty q11.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q24) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q24 :);
                                                      have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run (q11.run i))).L) q31 q32 :); have q34 := (Transfer.Prog.models_push _
                                                      (fun ρ => StationField) q26 _ q27 _ (fun i => (q2 (q5.run (q11.run i))).toStationField) q33 q25 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q2 (q5.run (q11.run i))).L (q2
                                                      (q5.run (q11.run i))).L (q2 (q5.run (q11.run i))).K) q30 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _
                                                      (fun ρ => Type) q7 _ (Playhouse.Col z) _ (fun i => Gal((q2 (q5.run (q11.run i))).K/ℚ) → Matrix (q2 (q5.run (q11.run i))).L (q2 (q5.run (q11.run i))).L (q2 (q5.run
                                                      (q11.run i))).K) q21 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q123 := (fun (q15 : ShelfModel.Sample → ℝ) (q16 : Rep q11.stage y q15) =>
                                                      have q121 := (fun (q17 : ShelfModel.Sample → Stamp) (q18 : Rep q11.stage s q17) => have q120 := (fun (q40 : Reidx q11.stage) (q41 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run
                                                      (q11.run (q40.run i)))).toScenery → Gal((q2 (q5.run (q11.run (q40.run i)))).K/ℚ) → Matrix (q2 (q5.run (q11.run (q40.run i)))).L (q2 (q5.run (q11.run (q40.run i)))).L (q2 (q5.run (q11.run
                                                      (q40.run i)))).K) (q42 : Rep q40.stage A q41) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q11.run (q40.run i))))
                                                      (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q11) q40) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q14 _ x _
                                                      (fun i => q12 (q40.run i)) q58 (@Rep.reidx _ q14 _ x q12 q13 q40) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q15 (q40.run i)) q108
                                                      (Rep.reidx q16 q40) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q17 (q40.run i)) q109 (Rep.reidx q18 q40) :);
                                                      have q111 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q43 _ A _ q41 q110 q42 :);
                                                      have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q107) _ q111 :); have q113 := (@Transfer.Prog.models_push q40.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mk s x y A) (fun i => ⟨PUnit.unit, q2 (q5.run (q11.run
                                                      (q40.run i)))⟩) (fun i => { x := q12 (q40.run i), y := q15 (q40.run i), s := q17 (q40.run i), A := q41 i }) q58 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q57) _ q113 :); have q115 := (Transfer.tr_eq _ _ (Advert.s (mk s x y A)) _ _ _ q114 (Rep.reidx q18 q40) :); have q118 := (fun (q116 : ShelfModel.Sample) => q0 (q2
                                                      (q5.run (q11.run (q40.run q116)))) (q12 (q40.run q116)) (q15 (q40.run q116)) (q17 (q40.run q116)) (q41 q116) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q115 q118) :) :);
                                                      (Transfer.discharge _ _ q43 _ _ q39 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage Type Stamp) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q11.stage Type ℝ) q123 :) :); (Transfer.discharge _ _ q14 _ _ q10 q125 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q126 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q128 :)
                                                    exact Transfer.doneClose _ _ q130); clear s x y A s_mk; intro P x y s A); rfl
@[simp] theorem A_mk : (mk s x y A).A = A := by (suffices q0 : ∀ (P : Production) (x : Scenery.Pad P.toScenery → ℝ) (y : ℝ) (s : Stamp)
                                                   (A : Scenery.Pad P.toScenery → Gal(P.K/ℚ) → Matrix P.L P.L P.K), { x := x, y := y, s := s, A := A : Flyer P.toScenery }.A = A from (by
                                                    set_option backward.isDefEq.respectTransparency false in
                                                    let q4 := fixed Production
                                                    let q7 := GermKit.U.standard Type
                                                    let q8 := Playhouse.Pod z
                                                    let q15 := Arr q8 (fixed ℝ)
                                                    let q23 := sceneOf z.p
                                                    let q28 := fixed StationField
                                                    let q29 := (Playhouse.high z).k
                                                    let q32 := NF.Gal q29
                                                    let q46 := Arr q8 (Playhouse.Col z)
                                                    have q75 := fun (q47 : ShelfModel.Stage) => have q73 := (fun (q48 : ShelfModel.Sample → Production) (q49 : Rep q47 z.p q48) => have q71 := (fun (q50 : Reidx q47)
                                                      (q51 : (i : ShelfModel.Sample) → Flyer (q48 (q50.run i)).toScenery) (q52 : Rep q50.stage (mk s x y A) q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i =>
                                                      Scenery.Pad (q48 (q50.run i)).toScenery) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx q47 q4 _ z.p q48 q49 q50))) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q23 _ (fun i => (q48
                                                      (q50.run i)).toScenery) (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q50.stage) (@Rep.reidx q47 q4 _ z.p q48 q49 q50))) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q23) _ q54 :);
                                                      have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) q28 _ q29 _ (fun i => (q48 (q50.run i)).toStationField) (@Transfer.Prog.models_empty q50.stage) q55 :);
                                                      have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q32 _ (fun i => Gal((q48 (q50.run i)).K/ℚ))
                                                      (@Transfer.Prog.models_empty q50.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q48 (q50.run i)).L)
                                                      (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q54 :);
                                                      have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q48 (q50.run i)).L) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      StationField) q28 _ q29 _ (fun i => (q48 (q50.run i)).toStationField) q61 q55 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q62 :);
                                                      have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q48 (q50.run i)).L (q48 (q50.run i)).L (q48 (q50.run i)).K) q58 q63 :);
                                                      have q65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Playhouse.Col z) _ (fun i => Gal((q48
                                                      (q50.run i)).K/ℚ) → Matrix (q48 (q50.run i)).L (q48 (q50.run i)).L (q48 (q50.run i)).K) q53 q65 :); have q67 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q66 :);
                                                      have q68 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q48 (q50.run i)) (@Transfer.Prog.models_empty q50.stage) (Rep.reidx q49 q50) :);
                                                      have q69 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ (mk s x y A) _ q51 q68 q52 :); have q70 := (@Transfer.Prog.fits q50.stage
                                                      ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Cols ρ.1.2.toScenery) (fun ρ => ρ.2.A) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mk s x y A)) q46 (fun i => ⟨⟨PUnit.unit, q48
                                                      (q50.run i)⟩, q51 i⟩) q69 q67 :); (Transfer.doneBase q50.stage _ q70 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q47 _ _ _ _
                                                      (@Transfer.Prog.models_push q47 (PUnit.{1}) _ q4 _ z.p _ q48 (@Transfer.Prog.models_empty q47) q49)) q71 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 2) Production) q73 :)
                                                    have q125 := fun (q77 : ShelfModel.Stage) => have q123 := (fun (q78 : ShelfModel.Sample → Production) (q79 : Rep q77 z.p q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      Production) q4 _ ((Playhouse.showing z View.high).p) _ q78 (@Transfer.Prog.models_empty q77) q79 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery) _ _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q78 i).toScenery)
                                                      (@Transfer.Prog.models_empty q77) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q82 (@Transfer.tr_std q77 Type ℝ) :);
                                                      have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q83 :); have q122 := (fun (q85 : Reidx q77) (q86 : (i : ShelfModel.Sample) → Scenery.Pad (q78
                                                      (q85.run i)).toScenery → ℝ) (q87 : Rep q85.stage x q86) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q78 (q85.run i)).toScenery)
                                                      (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q85.stage)
                                                      (@Rep.reidx q77 q4 _ z.p q78 q79 q85))) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q23 _ (fun i => (q78 (q85.run i)).toScenery)
                                                      (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                                      (@Transfer.Prog.models_empty q85.stage) (@Rep.reidx q77 q4 _ z.p q78 q79 q85))) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q23) _ q93 :);
                                                      have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q28 _ q29 _ (fun i => (q78 (q85.run i)).toStationField) (@Transfer.Prog.models_empty q85.stage) q94 :);
                                                      have q96 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q32 _ (fun i => Gal((q78 (q85.run i)).K/ℚ))
                                                      (@Transfer.Prog.models_empty q85.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q78 (q85.run i)).L)
                                                      (@Transfer.Prog.models_empty q85.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q93) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q93 :);
                                                      have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q78 (q85.run i)).L) q98 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                                                      StationField) q28 _ q29 _ (fun i => (q78 (q85.run i)).toStationField) q100 q94 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q101 :);
                                                      have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q78 (q85.run i)).L (q78 (q85.run i)).L (q78
                                                      (q85.run i)).K) q97 q102 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _
                                                      (Playhouse.Col z) _ (fun i => Gal((q78 (q85.run i)).K/ℚ) → Matrix (q78 (q85.run i)).L (q78 (q85.run i)).L (q78 (q85.run i)).K) q92 q104 :); have q106 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => ρ.1.2 → ρ.2) _ _ q105 :); have q120 := (fun (q88 : ShelfModel.Sample → ℝ) (q89 : Rep q85.stage y q88) => have q118 := (fun (q90 : ShelfModel.Sample → Stamp)
                                                      (q91 : Rep q85.stage s q90) => have q117 := (fun (q107 : Reidx q85.stage) (q108 : (i : ShelfModel.Sample) → Scenery.Pad (q78 (q85.run (q107.run i))).toScenery → Gal((q78 (q85.run
                                                      (q107.run i))).K/ℚ) → Matrix (q78 (q85.run (q107.run i))).L (q78 (q85.run (q107.run i))).L (q78 (q85.run (q107.run i))).K) (q109 : Rep q107.stage A q108) =>
                                                      have q110 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q78 (q85.run (q107.run i))) (@Transfer.Prog.models_empty q107.stage) (Rep.reidx
                                                      (Rep.reidx q79 q85) q107) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q15 _ x _ (fun i => q86 (q107.run i)) q110
                                                      (@Rep.reidx _ q15 _ x q86 q87 q107) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q88 (q107.run i)) q111 (Rep.reidx q89 q107) :);
                                                      have q113 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q90 (q107.run i)) q112 (Rep.reidx q91 q107) :); have q114 := (Transfer.Prog.models_push _
                                                      (fun ρ => Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q46 _ A _ q108 q113 q109 :); have q115 := (Transfer.Prog.rep_readType _
                                                      (fun ρ => Flyer ρ.2.toScenery) _ _ q110 :); have q116 := (@Transfer.Prog.fits q107.stage
                                                      ((ρ : (_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) × (Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K))
                                                      (fun ρ => Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => { x := ρ.1.1.1.2, y := ρ.1.1.2, s := ρ.1.2, A := ρ.2 }) (Transfer.Prog.push
                                                      ((_ : (_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) × Stamp) (fun ρ =>
                                                      Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q46 (Transfer.Prog.push
                                                      ((_ : (ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) × ℝ) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
                                                      ((ρ : (_ : PUnit.{1}) × Production) × (Scenery.Pad ρ.2.toScenery → ℝ)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Scenery.Pad ρ.2.toScenery → ℝ) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) x) y) s) A) (Playhouse.Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q78
                                                      (q85.run (q107.run i))⟩, q86 (q107.run i)⟩, q88 (q107.run i)⟩, q90 (q107.run i)⟩, q108 i⟩) q114 q115 :); (Transfer.doneBase q107.stage _ q116 :) :);
                                                      (Transfer.discharge _ _ q46 _ _ q106 q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q85.stage Type Stamp) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q85.stage Type ℝ) q120 :) :); (Transfer.discharge _ _ q15 _ _ q84 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 (Type 2) Production) q123 :)
                                                    have q148 := fun (q1 : ShelfModel.Stage) => have q146 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q144 := (fun (q5 : Reidx q1)
                                                      (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q2 (q5.run i)).toScenery)
                                                      (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q5.stage)
                                                      (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q5.stage Type ℝ) :);
                                                      have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q143 := (fun (q12 : Reidx q5.stage) (q13 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run
                                                      (q12.run i))).toScenery → ℝ) (q14 : Rep q12.stage x q13) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run
                                                      (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q20 :);
                                                      have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q8 _ (fun i => Scenery.Pad (q2 (q5.run (q12.run i))).toScenery) (@Transfer.Prog.models_empty q12.stage) q21 :);
                                                      have q24 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q3 q5) q12) :);
                                                      have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q23 _ (fun i => (q2 (q5.run
                                                      (q12.run i))).toScenery) (@Transfer.Prog.models_empty q12.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q23) _ q26 :);
                                                      have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) q28 _ q29 _ (fun i => (q2 (q5.run (q12.run i))).toStationField) (@Transfer.Prog.models_empty q12.stage) q27 :);
                                                      have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ q32 _ (fun i => Gal((q2 (q5.run
                                                      (q12.run i))).K/ℚ)) (@Transfer.Prog.models_empty q12.stage) q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run
                                                      (q12.run i))).L) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q26 :);
                                                      have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ ((Playhouse.high z).L) _ (fun i => (q2 (q5.run (q12.run i))).L) q34 q35 :); have q37 := (Transfer.Prog.models_push _
                                                      (fun ρ => StationField) q28 _ q29 _ (fun i => (q2 (q5.run (q12.run i))).toStationField) q36 q27 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                      Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q7 _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q2 (q5.run (q12.run i))).L (q2
                                                      (q5.run (q12.run i))).L (q2 (q5.run (q12.run i))).K) q33 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q39 :); have q41 := (Transfer.Prog.models_push _
                                                      (fun ρ => Type) q7 _ (Playhouse.Col z) _ (fun i => Gal((q2 (q5.run (q12.run i))).K/ℚ) → Matrix (q2 (q5.run (q12.run i))).L (q2 (q5.run (q12.run i))).L (q2 (q5.run
                                                      (q12.run i))).K) q22 q40 :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q141 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q12.stage y q16) =>
                                                      have q139 := (fun (q18 : ShelfModel.Sample → Stamp) (q19 : Rep q12.stage s q18) => have q138 := (fun (q43 : Reidx q12.stage) (q44 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run
                                                      (q12.run (q43.run i)))).toScenery → Gal((q2 (q5.run (q12.run (q43.run i)))).K/ℚ) → Matrix (q2 (q5.run (q12.run (q43.run i)))).L (q2 (q5.run (q12.run (q43.run i)))).L (q2 (q5.run (q12.run
                                                      (q43.run i)))).K) (q45 : Rep q43.stage A q44) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q12.run (q43.run i))))
                                                      (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q12) q43) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.2.toScenery → ℝ) q15 _ x _
                                                      (fun i => q13 (q43.run i)) q76 (@Rep.reidx _ q15 _ x q13 q14 q43) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q16 (q43.run i)) q126
                                                      (Rep.reidx q17 q43) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q18 (q43.run i)) q127 (Rep.reidx q19 q43) :);
                                                      have q129 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Pad ρ.1.1.1.2.toScenery → Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q46 _ A _ q44 q128 q45 :);
                                                      have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q125) _ q129 :); have q131 := (@Transfer.Prog.models_push q43.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                      Flyer ρ.2.toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (mk s x y A) (fun i => ⟨PUnit.unit, q2 (q5.run (q12.run
                                                      (q43.run i)))⟩) (fun i => { x := q13 (q43.run i), y := q16 (q43.run i), s := q18 (q43.run i), A := q44 i }) q76 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _
                                                      (Transfer.doneClose _ _ q75) _ q131 :); have q133 := (Transfer.tr_eq _ _ (Advert.A (mk s x y A)) _ _ _ q132 q45 :); have q136 := (fun (q134 : ShelfModel.Sample) => q0 (q2 (q5.run
                                                      (q12.run (q43.run q134)))) (q13 (q43.run q134)) (q16 (q43.run q134)) (q18 (q43.run q134)) (q44 q134) :); (Transfer.doneBase q43.stage _ (Transfer.finish _ _ q133 q136) :) :);
                                                      (Transfer.discharge _ _ q46 _ _ q42 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Stamp) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                      (@Transfer.tr_std q12.stage Type ℝ) q141 :) :); (Transfer.discharge _ _ q15 _ _ q11 q143 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q144 :) :);
                                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q146 :)
                                                    exact Transfer.doneClose _ _ q148); clear s x y A A_mk; intro P x y s A); rfl
end

def Fit :=
  (∀ j, 0 ≤ f.x j ∧ f.x j ≤ z.master) ∧
    0 ≤ f.y ∧ f.y ≤ z.master ∧
    f.s.t ≤ z.master ∧ f.s.b ≤ z.master ∧ f.s.a⁻¹ ≤ z.master ∧
    ∀ j, z.high.priceB (f.A j) ≤ z.master

def total : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => ℝ) (fun ρ => ∑ j, (delta% ρ.2).x j) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer
  (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) (fixed ℝ) (by
                      (set_option backward.isDefEq.respectTransparency false in
                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                         (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ∑ j, ρ.2.x j) _
                         (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                         (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q12 :)
                       exact Transfer.doneClose _ _ q14))

def earn := f.total + f.y - f.s.mu

namespace Fit
variable {f} (h : f.Fit)
include h

theorem range (j) : 0 ≤ f.x j ∧ f.x j ≤ z.master := h.1 j

theorem span :
    0 ≤ f.y ∧ f.y ≤ z.master ∧
      f.s.t ≤ z.master ∧ f.s.b ≤ z.master ∧ f.s.a⁻¹ ≤ z.master :=
  ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

theorem price (j) : z.high.priceB (f.A j) ≤ z.master := h.2.2.2.2.2.2 j

theorem total : 0 ≤ f.total ∧ f.total ≤ hcard z.Pod * z.master := by
  (suffices q0 : ∀ (P : Production) {f : Flyer P.toScenery}, ((∀ (j : Scenery.Pad P.toScenery), 0 ≤ f.x j ∧ f.x j ≤ P.bar ^ 2) ∧ 0 ≤ f.y ∧ f.y ≤ P.bar ^ 2 ∧ f.s.t ≤ P.bar ^ 2 ∧ f.s.b ≤ P.bar ^ 2 ∧ f.s.a⁻¹ ≤ P.bar ^ 2 ∧ ∀ (j : Scenery.Pad P.toScenery), commonPrice
     (f.A j) / Nat.cast P.dial.n ≤ P.bar ^ 2) → 0 ≤ ∑ j, f.x j ∧ ∑ j, f.x j ≤ Nat.cast (Nat.card (Scenery.Pad P.toScenery)) * P.bar ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      let q10 := Playhouse.Adverts z
      let q14 := Playhouse.Pod z
      let q18 := fixed ℝ
      let q20 := GermKit.U.standard Type
      have q39 := fun (q23 : ShelfModel.Stage) => have q37 := (fun (q24 : ShelfModel.Sample → Production) (q25 : Rep q23 z.p q24) => have q35 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → Flyer (q24 (q26.run i)).toScenery)
        (q28 : Rep q26.stage f q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q14 _ (fun i => Scenery.Pad (q24 (q26.run i)).toScenery) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx q23 _ _ z.p q24 q25 q26))) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q18 _ (fun i => ℝ) q29
        (@Transfer.tr_std q26.stage Type ℝ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q24
        (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q27 q32 q28 :); have q34 := (@Transfer.Prog.fits q26.stage
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Pad ρ.1.2.toScenery → ℝ) (fun ρ => ρ.2.x) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) f) (Arr q14 q18) (fun i => ⟨⟨PUnit.unit, q24 (q26.run i)⟩, q27 i⟩) q33 q31 :); (Transfer.doneBase q26.stage _ q34 :) :);
        (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q23 _ _ _ _ (@Transfer.Prog.models_push q23 (PUnit.{1}) _ _ _ z.p _ q24 (@Transfer.Prog.models_empty q23) q25)) q35 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Production) q37 :)
      have q47 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (Playhouse.bar z)
      let q48 := sceneOf z.p
      let q54 := Playhouse.master z
      have q73 := fun (q60 : ShelfModel.Stage) => have q71 := (fun (q61 : ShelfModel.Sample → Production) (q62 : Rep q60 z.p q61) => have q69 := (fun (q63 : Reidx q60) (q64 : (i : ShelfModel.Sample) → Flyer (q61 (q63.run i)).toScenery)
        (q65 : Rep q63.stage f q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q61 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q62 q63) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q64 q66 q65 :); have q68 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ρ.2.y) _ q18 _ q67 (@Transfer.tr_std q63.stage Type ℝ) :);
        (Transfer.doneBase q63.stage _ q68 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q60 _ _ _ _ (@Transfer.Prog.models_push q60 (PUnit.{1}) _ _ _ z.p _ q61 (@Transfer.Prog.models_empty q60) q62)) q69 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60 (Type 2) Production) q71 :)
      have q97 := fun (q84 : ShelfModel.Stage) => have q95 := (fun (q85 : ShelfModel.Sample → Production) (q86 : Rep q84 z.p q85) => have q93 := (fun (q87 : Reidx q84) (q88 : (i : ShelfModel.Sample) → Flyer (q85 (q87.run i)).toScenery)
        (q89 : Rep q87.stage f q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q85 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q86 q87) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q88 q90 q89 :); have q92 := (Transfer.Prog.fits _ (fun ρ => Stamp) (fun ρ => ρ.2.s) _ (fixed Stamp) _ q91 (@Transfer.tr_std q87.stage Type Stamp) :);
        (Transfer.doneBase q87.stage _ q92 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q84 _ _ _ _ (@Transfer.Prog.models_push q84 (PUnit.{1}) _ _ _ z.p _ q85 (@Transfer.Prog.models_empty q84) q86)) q93 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q84 (Type 2) Production) q95 :)
      have q110 := @instInvHy._proof_1 ℝ Real.instInv (Slot.a (s f))
      let q120 := Playhouse.high z
      let q121 := q120.k
      let q122 := q120.L
      let q123 := NF.Gal q121
      let q125 := q120.n
      let q129 := fixed StationField
      have q172 := fun (q144 : ShelfModel.Stage) => have q170 := (fun (q145 : ShelfModel.Sample → Production) (q146 : Rep q144 z.p q145) => have q168 := (fun (q147 : Reidx q144) (q148 : (i : ShelfModel.Sample) → Flyer (q145
        (q147.run i)).toScenery) (q149 : Rep q147.stage f q148) => have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q14 _ (fun i => Scenery.Pad (q145 (q147.run i)).toScenery) (@Transfer.Prog.models_empty q147.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q147.stage) (@Rep.reidx q144 _ _ z.p q145 q146 q147))) :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) (fixed Scenery) _ q48 _ (fun i => (q145 (q147.run i)).toScenery) (@Transfer.Prog.models_empty q147.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q147.stage) (@Rep.reidx q144 _ _ z.p q145 q146 q147))) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q48) _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q129 _ q121 _ (fun i => (q145 (q147.run i)).toStationField) (@Transfer.Prog.models_empty q147.stage) q152 :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q153 :);
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q123 _ (fun i => Gal((q145 (q147.run i)).K/ℚ)) (@Transfer.Prog.models_empty q147.stage) q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q122 _
        (fun i => (q145 (q147.run i)).L) (@Transfer.Prog.models_empty q147.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q151) :); have q157 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q151 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q122 _ (fun i => (q145 (q147.run i)).L) q156 q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => StationField) q129 _ q121 _ (fun i => (q145
        (q147.run i)).toStationField) q158 q152 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Params.mat q120) _ (fun i =>
        Matrix (q145 (q147.run i)).L (q145 (q147.run i)).L (q145 (q147.run i)).K) q155 q160 :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _
        (Playhouse.Col z) _ (fun i => Gal((q145 (q147.run i)).K/ℚ) → Matrix (q145 (q147.run i)).L (q145 (q147.run i)).L (q145 (q147.run i)).K) q150 q162 :); have q164 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q163 :);
        have q165 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q145 (q147.run i)) (@Transfer.Prog.models_empty q147.stage) (Rep.reidx q146 q147) :); have q166 := (Transfer.Prog.models_push _
        (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q148 q165 q149 :); have q167 := (@Transfer.Prog.fits q147.stage ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Cols ρ.1.2.toScenery) (fun ρ => ρ.2.A)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) f) (Arr q14 (Playhouse.Col z)) (fun i =>
        ⟨⟨PUnit.unit, q145 (q147.run i)⟩, q148 i⟩) q166 q164 :); (Transfer.doneBase q147.stage _ q167 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q144 _ _ _ _ (@Transfer.Prog.models_push q144
        (PUnit.{1}) _ _ _ z.p _ q145 (@Transfer.Prog.models_empty q144) q146)) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q144 (Type 2) Production) q170 :)
      have q208 := fun (q195 : ShelfModel.Stage) => have q206 := (fun (q196 : ShelfModel.Sample → Production) (q197 : Rep q195 z.p q196) => have q204 := (fun (q198 : Reidx q195) (q199 : (i : ShelfModel.Sample) → Flyer (q196
        (q198.run i)).toScenery) (q200 : Rep q198.stage f q199) => have q201 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q196 (q198.run i)) (@Transfer.Prog.models_empty q198.stage)
        (Rep.reidx q197 q198) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q199 q201 q200 :); have q203 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => ∑ j, ρ.2.x j) _ q18 _ q202
        (@Transfer.tr_std q198.stage Type ℝ) :); (Transfer.doneBase q198.stage _ q203 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q195 _ _ _ _ (@Transfer.Prog.models_push q195 (PUnit.{1}) _ _ _ z.p _ q196
        (@Transfer.Prog.models_empty q195) q197)) q204 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q195 (Type 2) Production) q206 :)
      let q212 : (Hy ℝ) := hnatCast (hcard q14)
      have q213 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard q14)
      have q238 := fun (q1 : ShelfModel.Stage) => have q236 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q234 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q230 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run (q6.run i))).toScenery) => let q9 := (q6.stage :); fun (q8 : Rep q9 f q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q9) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Scenery.Pad ρ.2.toScenery) _ _ q11 :); have q57 := (fun (q13 : Obj.El q14) (q15 : Reidx q9) (q16 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run (q6.run (q15.run i)))).toScenery) (q17 : Rep q15.stage q13 q16) =>
        have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q15.stage) (@Transfer.tr_std q15.stage ℝ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q14 _ (fun i =>
        Scenery.Pad (q2 (q4.run (q6.run (q15.run i)))).toScenery) (@Transfer.Prog.models_empty q15.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q9 _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q15))) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q18 _ (fun i => ℝ) q21 (@Transfer.tr_std q15.stage Type ℝ) :);
        have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _ _ _ q10 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q15.stage)
        (@Rep.reidx q9 _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q15)) (@Rep.reidx q9 q10 _ f q7 q8 q15)) :); have q41 := (@Transfer.Prog.models_push q15.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q14 q18)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q14) q18) (x f) (fun i => ⟨⟨PUnit.unit, Scenery.Pad (q2 (q4.run (q6.run
        (q15.run i)))).toScenery⟩, ℝ⟩) (fun i => (q7 (q15.run i)).x) q22 q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q13 _ q16 q41 q17 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 q18
        (x f) q13) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (ieval (x f) q13) _ (fun i => (q7 (q15.run i)).x (q16 i)) q19 q43 :); have q45 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (ieval (x f) q13) _ (fun i => (q7 (q15.run i)).x (q16 i)) (@Transfer.Prog.models_empty q15.stage) q43 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q15) :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 z.p) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q48 _ (fun i => (q2 (q4.run (q6.run (q15.run i)))).toScenery) (@Transfer.Prog.models_empty q15.stage) q50 :);
        have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q48) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Playhouse.bar z) _ (fun i => (q2 (q4.run (q6.run (q15.run i)))).bar)
        (@Transfer.Prog.models_empty q15.stage) q52 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q54 _ (fun i => (q2 (q4.run (q6.run (q15.run i)))).bar ^ 2 :) q46 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q53) :);
        have q56 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q55 :); (Transfer.tr_and _ _ _ _ q45 q56 :) :); have q58 := (@Transfer.tr_all q9 q14 (fun i => Scenery.Pad (q2 (q4.run (q6.run i))).toScenery) (fun j => 0 ≤ ieval
        (x f) j ∧ ieval (x f) j ≤ q54) (fun i j => 0 ≤ (q7 i).x j ∧ (q7 i).x j ≤ (q2 (q4.run (q6.run i))).bar ^ 2 :) q12 q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q9)
        (@Transfer.tr_std q9 ℝ 0) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q9) (Rep.reidx (Rep.reidx q3 q4) q6) :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q7 q74 q8 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q73) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ (y f) _ (fun i => (q7 i).y) q59 q76 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (y f) _ (fun i => (q7 i).y)
        (@Transfer.Prog.models_empty q9) q76 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q48) _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ q48 _ _ (@Transfer.Prog.models_empty q9)
        (@Transfer.Prog.rep_read q9 _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push q9 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9) (Rep.reidx (Rep.reidx q3 q4) q6)))) :); have q81 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q18 _ (Playhouse.bar z) _ (fun i => (q2 (q4.run (q6.run i))).bar) (@Transfer.Prog.models_empty q9) q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q54 _ (fun i => (q2 (q4.run
        (q6.run i))).bar ^ 2 :) q79 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q81) :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q82 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q97) _ q75 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q7 i).s) (@Transfer.Prog.models_empty q9) q98 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _
        (Slot.t._proof_1 (s f)) _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Slot.t (s f)) _ (fun i => (q7 i).s.t) (@Transfer.Prog.models_empty q9) q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ q54 _ (fun i => (q2 (q4.run (q6.run i))).bar ^ 2 :) q101 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q81) :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q102 :);
        have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (s f)) _ q99 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (s f)) _ (fun i => (q7 i).s.toBand)
        (@Transfer.Prog.models_empty q9) q104 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (s f))) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Slot.b (s f)) _ (fun i => (q7 i).s.b)
        (@Transfer.Prog.models_empty q9) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q54 _ (fun i => (q2 (q4.run (q6.run i))).bar ^ 2 :) q107 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q81) :);
        have q109 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q108 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (s f))) _ q105 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _
        (Slot.a (s f)) _ (fun i => (q7 i).s.a) (@Transfer.Prog.models_empty q9) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ ((Slot.a (s f))⁻¹) _ (fun i => (q7 i).s.a⁻¹) (@Transfer.Prog.models_empty q9)
        (Transfer.Prog.rep_read _ _ _ _ _ q110 _ q112) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q54 _ (fun i => (q2 (q4.run (q6.run i))).bar ^ 2 :) q113 (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q81) :);
        have q115 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q114 :);
        have q187 : (∀ (q116 : Obj.El q14) (q117 : Reidx q9) (q118 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run (q6.run (q117.run i)))).toScenery), Rep q117.stage (α := fun (i : ShelfModel.Sample) => Scenery.Pad (q2 (q4.run (q6.run
          (q117.run i)))).toScenery) q116 q118 → Transfer.Tr q117.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) =>
          ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q18 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q18 Transfer.Prog.empty (Params.priceB q120 (ieval
          (A f) q116))) q54)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : Unit) => ℝ) () (commonPrice (Flyer.A (q7 (q117.run i)) (q118 i)) / Nat.cast (q2 (q4.run (q6.run (q117.run i)))).dial.n)) ((q2 (q4.run (q6.run (q117.run i)))).bar ^ OfNat.ofNat (nat_lit 2)))) : ℝ) (Sigma.snd (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (commonPrice (Flyer.A (q7 (q117.run i)) (q118 i)) / Nat.cast (q2 (q4.run (q6.run (q117.run i)))).dial.n)) ((q2
          (q4.run (q6.run (q117.run i)))).bar ^ OfNat.ofNat (nat_lit 2))) : ℝ) :) := (fun (q116 : Obj.El q14) (q117 : Reidx q9) (q118 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run (q6.run (q117.run i)))).toScenery)
        (q119 : Rep q117.stage q116 q118) => let q124 := (ieval (A f) q116 :); have q126 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total q124) (hnatCast q125) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ q48 _ (fun i => (q2 (q4.run (q6.run (q117.run i)))).toScenery) (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx q9 _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q117))) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q48) _ q127 :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => StationField) q129 _ q121 _ (fun i => (q2 (q4.run (q6.run (q117.run i)))).toStationField) (@Transfer.Prog.models_empty q117.stage) q128 :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q123 _ (fun i => Gal((q2 (q4.run (q6.run (q117.run i)))).K/ℚ)) q130 (@Transfer.Prog.rep_readType _ _ _ _ _ q130) :); have q132 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q20 _ q122 _ (fun i => (q2 (q4.run (q6.run (q117.run i)))).L) q131 (@Transfer.Prog.rep_readType _ _ _ _ _ q127) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q122 _ (fun i => (q2 (q4.run (q6.run
        (q117.run i)))).L) q132 (@Transfer.Prog.rep_readType _ _ _ _ _ q127) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q14 _ (fun i => Scenery.Pad (q2 (q4.run (q6.run (q117.run i)))).toScenery)
        (@Transfer.Prog.models_empty q117.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx q9 _ _ z.p _ (Rep.reidx
        (Rep.reidx q3 q4) q6) q117))) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q122 _ (fun i => (q2 (q4.run (q6.run (q117.run i)))).L) (@Transfer.Prog.models_empty q117.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q127) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q127 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q122 _ (fun i => (q2 (q4.run (q6.run
        (q117.run i)))).L) q135 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => StationField) q129 _ q121 _ (fun i => (q2 (q4.run (q6.run (q117.run i)))).toStationField) q137 q128 :); have q139 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q123 _ (fun i => Gal((q2 (q4.run (q6.run (q117.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q117.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q130) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Params.mat q120) _ (fun i => Matrix (q2 (q4.run (q6.run (q117.run i)))).L (q2 (q4.run (q6.run (q117.run i)))).L (q2
        (q4.run (q6.run (q117.run i)))).K) q140 q139 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ (Playhouse.Col z) _ (fun i => Gal((q2
        (q4.run (q6.run (q117.run i)))).K/ℚ) → Matrix (q2 (q4.run (q6.run (q117.run i)))).L (q2 (q4.run (q6.run (q117.run i)))).L (q2 (q4.run (q6.run (q117.run i)))).K) q134 q142 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q172) _ (@Transfer.Prog.models_push _ _ _ q10 _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q117.stage) (@Rep.reidx q9 _ _ z.p _ (Rep.reidx
        (Rep.reidx q3 q4) q6) q117)) (@Rep.reidx q9 q10 _ f q7 q8 q117)) :); have q174 := (@Transfer.Prog.models_push q117.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q14 (Playhouse.Col z)) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q20 Transfer.Prog.empty q14) (Playhouse.Col z)) (A f) (fun i => ⟨⟨PUnit.unit, Scenery.Pad (q2 (q4.run (q6.run
        (q117.run i)))).toScenery⟩, Gal((q2 (q4.run (q6.run (q117.run i)))).K/ℚ) → Matrix (q2 (q4.run (q6.run (q117.run i)))).L (q2 (q4.run (q6.run (q117.run i)))).L (q2 (q4.run (q6.run (q117.run i)))).K⟩) (fun i => (q7
        (q117.run i)).A) q143 q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q116 _ q118 q174 q119 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q14 (Playhouse.Col z) (A f) q116) _ q175 :);
        have q177 := (@Transfer.Prog.models_push q117.stage ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr q123 (NF.mat q121 q122 q122)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Type) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
        Type) q20 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q129 Transfer.Prog.empty q121) q123) q122) q122) q124 (fun i => ⟨⟨⟨⟨PUnit.unit, (q2 (q4.run (q6.run (q117.run i)))).toStationField⟩, Gal((q2 (q4.run (q6.run
        (q117.run i)))).K/ℚ)⟩, (q2 (q4.run (q6.run (q117.run i)))).L⟩, (q2 (q4.run (q6.run (q117.run i)))).L⟩) (fun i => (q7 (q117.run i)).A (q118 i)) q133 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
        (@NF.total._proof_1 q121 q122 q122 q123 q124) _ q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (NF.total q124) _ (fun i => commonPrice ((q7 (q117.run i)).A (q118 i)))
        (@Transfer.Prog.models_empty q117.stage) q178 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q48) _ q127 :); have q181 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q125 _ (fun i => (q2 (q4.run
        (q6.run (q117.run i)))).dial.n) (@Transfer.Prog.models_empty q117.stage) q180 :); have q182 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q125) _ q181 :); have q183 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q18 _ (hnatCast q125) _ (fun i => Nat.cast (q2 (q4.run (q6.run (q117.run i)))).dial.n) q179 q182 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Params.priceB q120 q124) _ (fun i => commonPrice ((q7
        (q117.run i)).A (q118 i)) / Nat.cast (q2 (q4.run (q6.run (q117.run i)))).dial.n) (@Transfer.Prog.models_empty q117.stage) (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q183) :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ q54 _ (fun i => (q2 (q4.run (q6.run (q117.run i)))).bar ^ 2 :) q184 (@Transfer.Prog.rep_read _ _ _ _ _ q18 q47 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ _ _ _ (@Transfer.Prog.models_empty q117.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q18 (snapshot._proof_6 q48) _ q127))) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q185 :) :); have q188 := (@Transfer.tr_all q9 q14 (fun i => Scenery.Pad (q2 (q4.run
        (q6.run i))).toScenery) (fun j => Params.priceB q120 (ieval (A f) j) ≤ q54) (fun i j => commonPrice ((q7 i).A j) / Nat.cast (q2 (q4.run (q6.run i))).dial.n ≤ (q2 (q4.run (q6.run i))).bar ^ 2 :) q12 q187 :);
        have q189 := (Transfer.tr_and _ _ _ _ q109 (Transfer.tr_and _ _ _ _ q115 q188) :); have q190 := (Transfer.tr_and _ _ _ _ q83 (Transfer.tr_and _ _ _ _ q103 q189) :); have q191 := (Transfer.tr_and _ _ _ _ q58
        (Transfer.tr_and _ _ _ _ q78 q190) :); have q229 := (fun (q192 : Reidx q9) (q193 : (∀ (i : ShelfModel.Sample), (∀ (j : Scenery.Pad (q2 (q4.run (q6.run (q192.run i)))).toScenery), 0 ≤ (q7 (q192.run i)).x j ∧ (q7
        (q192.run i)).x j ≤ (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2) ∧ 0 ≤ (q7 (q192.run i)).y ∧ (q7 (q192.run i)).y ≤ (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2 ∧ (q7 (q192.run i)).s.t ≤ (q2 (q4.run (q6.run
        (q192.run i)))).bar ^ 2 ∧ (q7 (q192.run i)).s.b ≤ (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2 ∧ (q7 (q192.run i)).s.a⁻¹ ≤ (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2 ∧ ∀ (j : Scenery.Pad (q2 (q4.run (q6.run
        (q192.run i)))).toScenery), commonPrice ((q7 (q192.run i)).A j) / Nat.cast (q2 (q4.run (q6.run (q192.run i)))).dial.n ≤ (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2 :)) => have q194 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q18 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q192.stage) (@Transfer.tr_std q192.stage ℝ 0) :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q208) _ (@Transfer.Prog.models_push _ _ _ q10 _ f _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.p _ _ (@Transfer.Prog.models_empty q192.stage) (@Rep.reidx q9 _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q192)) (@Rep.reidx q9 q10 _ f q7 q8 q192)) :);
        have q210 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Advert.total f) _ (fun i => ∑ j, (q7 (q192.run i)).x j) q194 q209 :); have q211 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q210 :);
        have q214 := (Transfer.Prog.models_push _ (fun ρ => Type) q20 _ q14 _ (fun i => Scenery.Pad (q2 (q4.run (q6.run (q192.run i)))).toScenery) (@Transfer.Prog.models_empty q192.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q192.stage) (@Rep.reidx q9 _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q192))) :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 q14) _ q214 :); have q216 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard q14) _ (fun i => Nat.card (Scenery.Pad (q2 (q4.run (q6.run (q192.run i)))).toScenery))
        (@Transfer.Prog.models_empty q192.stage) q215 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q212 _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2 (q4.run (q6.run (q192.run i)))).toScenery)))
        (@Transfer.Prog.models_empty q192.stage) (Transfer.Prog.rep_read _ _ _ _ _ q213 _ q216) :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q48 _ (fun i => (q2 (q4.run (q6.run
        (q192.run i)))).toScenery) (@Transfer.Prog.models_empty q192.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q192.stage)
        (@Rep.reidx q9 _ _ z.p _ (Rep.reidx (Rep.reidx q3 q4) q6) q192))) :); have q219 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q48) _ q218 :); have q220 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (Playhouse.bar z) _
        (fun i => (q2 (q4.run (q6.run (q192.run i)))).bar) (@Transfer.Prog.models_empty q192.stage) q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ q54 _ (fun i => (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2 :) q217
        (Transfer.Prog.rep_read _ _ _ _ _ q47 _ q220) :); have q222 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q212 q54) _ q221 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _
        (Advert.total f) _ (fun i => ∑ j, (q7 (q192.run i)).x j) (@Transfer.Prog.models_empty q192.stage) q209 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q18 _ (q212 * q54) _ (fun i => Nat.cast (Nat.card (Scenery.Pad (q2
        (q4.run (q6.run (q192.run i)))).toScenery)) * (q2 (q4.run (q6.run (q192.run i)))).bar ^ 2 :) q223 q222 :); have q225 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q224 :); have q227 := (fun (q226 : ShelfModel.Sample) =>
        q0 _ (q193 q226) :); have q228 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q211 q225) q227 :); (Transfer.doneBase q192.stage _ q228 :) :); (Transfer.dischargeProof _ _ _ h _ q191 q229 :) :);
        have q231 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q232 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Flyer ρ.2.toScenery) _ _ q231 :); (@Transfer.discharge.{0} q4.stage ShelfModel.Stage.first (0 ≤ Advert.total f ∧ Advert.total f ≤ q212 * q54) q10 f (fun i => Flyer (q2 (q4.run i)).toScenery) q232 q230 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q234 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q236 :)
      exact Transfer.doneClose _ _ q238); clear f h total; intro P f h)
  exact ⟨Finset.sum_nonneg fun j _ => (h.1 j).1,
    (Finset.sum_le_sum (fun j _ => (h.1 j).2)).trans_eq (by simp)⟩

set_option maxHeartbeats 4000000 in
theorem earnings :
    View.mid.level.Mod f.total ∧ View.mid.level.Mod f.earn := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Advert.total f
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Scale.v (View.level View.mid)
   let q7 := q2 + y f - Slot.mu (s f)
   let q8 := Tropic.Step.one q5
   have q10 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
   have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 17) (Ej 50) q8) (@Iff.refl _) q10
   have q12 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q8 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q13 := (Playhouse.high z).bar
   have q14 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Playhouse.high z).u) q13 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   let q15 := Scale.v (EjS 17)
   let q16 := Tropic.Step.cost q5 q15
   have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q18 := Tropic.Op.sub q5 2 q6
   let q19 := Playhouse.bar z ^ 2
   let q20 := Tropic.Op.sub q5 (y f) q19
   let q21 := Q 510000000
   let q22 := Ej 0
   let q23 := Ej 14
   let q24 := Slot.I (s f)
   let q25 := HB.ell q24
   let q26 := Tropic.Op.sub q5 q8 q25
   let q27 : (Hy ℝ) := hnatCast (hcard (Playhouse.Pod z))
   let q28 := q27 * Playhouse.master z
   let q29 := Slot.t (s f)
   let q30 := q29 * Slot.ell (s f)
   let q31 : (Tropic.Basis q5) := { base := 33, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q16) fun h => Tropic.Step.cost q5 q6) (Tropic.fork q5 2 (fun h => q6)
                                      (Tropic.fork q5 3 (fun h => q15) fun h => q18))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q8) (Tropic.fork q5 6 (fun h => q7) fun h => q13)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                      (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => q20) (Tropic.fork q5 12 (fun h => Scale.v
                                      (Playhouse.high z).h) fun h => q21)) (Tropic.fork q5 14 (fun h => Tropic.Step.cost q5 q22) (Tropic.fork q5 15 (fun h => q22) fun h => q23))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h =>
                                      Tropic.Step.cost q5 q23) (Tropic.fork q5 18 (fun h => Ej 17) fun h => 2)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q25) fun h => Tropic.Step.cost q5 (Ej 17)))))) (Tropic.fork q5 34
     (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => Tropic.Op.sub q5 q6 q15) (Tropic.fork q5 24 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => Tropic.Op.sub q5 (Scale.v ⊥) 2)) (Tropic.fork q5 26
     (fun h => Scale.v ⊥) (Tropic.fork q5 27 (fun h => Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) fun h => q2))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q27) (Tropic.fork q5 30 (fun h => q28)
     fun h => Tropic.Op.sub q5 q27 q23)) (Tropic.fork q5 32 (fun h => Tropic.Op.sub q5 q22 q23) (Tropic.fork q5 33 (fun h => Tropic.Op.sub q5 q22 q21) fun h => Tropic.Op.sub q5 q13 (Scale.v StageSize.R))))) (Tropic.fork q5 40
     (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => Tropic.Op.sub q5 q2 q28) (Tropic.fork q5 36 (fun h => y f) fun h => q2 + y f)) (Tropic.fork q5 38 (fun h => q30) (Tropic.fork q5 39 (fun h => q29) fun h => Tropic.Op.sub q5 q29 q19)))
     (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => Tropic.Op.sub q5 (HB.b q24) q19) (Tropic.fork q5 42 (fun h => HB.b q24) fun h => Tropic.Op.sub q5 (HB.b q24) (HB.a q24))) (Tropic.fork q5 44 (fun h => HB.a q24) (Tropic.fork q5 45
     (fun h => 2 * Slot.a (s f)) fun h => Tropic.Op.sub q5 (HB.b q24) (2 * Slot.a (s f))))))) }
   have q32 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q19) (Tropic.Step.cmp_z _ _ _ _ q14)
   let q33 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q6 (Scale.v StageSize.R)) (Q 400000000)) q22) q23
   have q34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 5 q8 33 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q33 _ q32)
   let q36 := Tropic.Step.two q5
   have q37 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 31 _ 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q27 _
     (Tropic.spot_intro q5 q31 29 q27 33 rfl rfl) (@Tropic.Op.subRow q5 q27 q23)))
   have q39 := Tropic.spot_intro q5 q31 31 (Tropic.Op.sub q5 q27 q23) 33 rfl rfl
   have q40 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q27 q23) (@Playhouse.pods z))
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 32 _ 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q22 _ (@Tropic.spot_intro q5 q31 15 q22 33 rfl rfl)
     (@Tropic.Op.subRow q5 q22 q23)) _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 33 _ 33 rfl rfl) q21 _ (Tropic.spot_intro q5 q31 13 q21 33 rfl rfl) q22 _
     (@Tropic.spot_intro q5 q31 15 q22 33 rfl rfl) (@Tropic.Op.subRow q5 q22 q21)))
   have q46 := Tropic.spot_intro q5 q31 32 (Tropic.Op.sub q5 q22 q23) 33 rfl rfl
   have q47 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q22 q23)) (Tropic.Op.leSub q5 q22 q23) (@And.left _ _ (@Ej_trigger _))
   have q48 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q22 q21)) (Tropic.Op.eqSub q5 q22 q21) (And.left (And.right (Ej_trigger 50)))
   have q49 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q5 q31 33 _ 33 rfl rfl) (Tropic.Step.of_zero _ _ false q48)
   have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q46 q47) (Tropic.Pack.spot (Nat.pow 33 33)) q49
   have q52 := fun (q42 : ¬Tropic.Promo q5 true q21 q23) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q43)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q44 :); (Tropic.Lin.finish q5 q31 true q21 true (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q5 q31 13 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 32)) (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 33)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 33 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32))) (Tropic.Pack.spot
                                                                      (Nat.pow 33 33)))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q50) 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q21) (@And.left _ _ (@Q_large _))) :)
   have q53 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52)
   have q55 := fun (q35 : ¬Tropic.Cmp q5 q36 q23 q27) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 29 q27 33 rfl rfl) q35 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 29))) q38 (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q39 q40) :);
     (Tropic.Lin.finish q5 q31 true q23 true (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 31))
        (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))) (Tropic.Pack.spot (Nat.pow 33 31))))
        (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q53 :)
   have q56 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have q57 := @Iff.mp _ (¬Tropic.Cmp q5 q22 q23 q8) (@Iff.refl _) q56
   have q58 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q57)
   have q61 := fun (q59 : Tropic.Good q5 false false q19) => Tropic.Step.cmp_z _ _ _ _ q14 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q13 q19 1 (@Eq.refl (Obj.El (fixed ℝ)) q19)) q59)
   have q62 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q31 29 q27 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 30 q28 33 rfl rfl) rfl (Tropic.Step.prod_nz q5 q27 q19 q28 rfl q58 q61)
   have q63 := Tropic.spot_intro q5 q31 9 (Tropic.Step.cost q5 (Scale.v StageSize.R)) 33 rfl rfl
   have q64 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q33 _ q22 (@Tropic.Mag.leftMark q5 q33 _ q23 (@Tropic.Mag.rootMark q5 q33)))
   have q65 := Tropic.Mag.marked _ _ _ _ _ q63 (Tropic.Mag.rightMark _ _ _ _ q64)
   have q66 := Tropic.spot_intro q5 q31 10 (Scale.v StageSize.R) 33 rfl rfl
   have q68 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q13 _) (@And.left _ _ (@Playhouse.facts z)))
   have q69 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q31 34 _ 33 rfl rfl) q68
   let q72 := Tropic.Step.zero q5
   have q73 := And.right (Settings.gaps ((Playhouse.high z).toSettings))
   have q74 := @Iff.mp (0 < q13) (¬Tropic.Good q5 true true q13) (Tropic.Op.ltNot q5 q72 q13) (And.left (And.right q73))
   have q76 := fun (q67 : ¬Tropic.Promo q5 true q13 (Scale.v StageSize.R)) => have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q66 q67) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 34))) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q13 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 34 _ 33 rfl rfl) _ _ q66 q13 _
     (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) (@Tropic.Op.subRow q5 q13 _))) _ q70 :); (Tropic.Lin.finish q5 q31 true q13 true (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 34)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 33 34))))) q71 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q74 :)
   have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
   have q78 := Tropic.Step.cmp_link _ q36 _ _ q77 (Tropic.Step.cmp_z _ _ _ _ q14)
   have q79 := Tropic.Mag.weak _ _ _ q36 _ _ q66 _ _ q63 (Tropic.Step.cost_lb q5 (Scale.v StageSize.R)) q78 (Tropic.Mag.twoMark q5 q33)
   have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 2) _ (Tropic.Mag.times _ _ _ _ q79 2)
   have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q62) _ q80
   have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 17 _ 33 rfl rfl) (@Tropic.Mag.rightMark q5 q33 _ q23 (@Tropic.Mag.rootMark q5 q33))
   have q83 := Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.weak q5 q31 q33 q36 q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 17 _ 33 rfl rfl) (@Tropic.Step.cost_lb q5 q23) (Tropic.Step.cmp_z _ _ _ _ q57)
     (Tropic.Mag.twoMark q5 q33))
   have q86 := Tropic.spot_intro q5 q31 35 (Tropic.Op.sub q5 q2 q28) 33 rfl rfl
   have q87 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q28)) (Tropic.Op.leSub q5 q2 q28) (@And.right _ _ (@total z f h))
   have q98 := Tropic.spot_intro q5 q31 37 (q2 + y f) 33 rfl rfl
   have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) _ _ q98 (Tropic.Op.subRow q5 (q2 + y f) q30)
   have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 q20 _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _
     (@Tropic.spot_intro q5 q31 36 _ 33 rfl rfl) (@Tropic.Op.subRow q5 _ q19)))
   have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 q2 _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 36 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro q5 q31 37 _ 33 rfl rfl) rfl)) _ q100
   have q102 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 43 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 44 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 42 _ 33 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) 2
   have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 41 _ 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 42 _ 33 rfl rfl)
     (@Tropic.Op.subRow q5 _ q19)) _ q102
   have q104 := Tropic.spot_intro q5 q31 45 (2 * Slot.a (s f)) 33 rfl rfl
   have q105 := Tropic.spot_intro q5 q31 44 (HB.a q24) 33 rfl rfl
   have q106 := Tropic.Op.scaleMul q5 2 (HB.a q24) (2 * Slot.a (s f)) 1 2 rfl (Tropic.Op.castRow q5 2)
   have q107 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q104 _ _ q105 _ _ q106)
   have q108 := Tropic.Lin.rzPlus _ _ _ q107 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 46 _ 33 rfl rfl) _ _ q104 _ _ (@Tropic.spot_intro q5 q31 42 _ 33 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q109 := Tropic.Lin.rzPlus _ _ _ q101 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q108)
   have q110 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) (@And.left _ _ (@total z f h))
   have q114 := fun (q112 : Tropic.Good q5 false false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q5 true true q29) (Tropic.Op.ltNot q5 q72 q29) (Slot.t_pos (s f)) (Tropic.Step.of_zero q5 q29 true q112)
   have q117 := fun (q115 : Tropic.Good q5 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q5 true true q25) (Tropic.Op.ltNot q5 q72 q25) (HB.ell_pos q24) (Tropic.Step.of_zero q5 q25 true q115)
   have q118 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q31 39 q29 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) rfl (Tropic.Step.prod_nz q5 q29 q25 q30 rfl q114 q117)
   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q118) _ (Tropic.Mag.ofUnit _ _ q33 _ q32)
   have q120 := Tropic.spot_intro q5 q31 24 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 33 rfl rfl
   have q122 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q31 19 2 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.Op.castRow q5 2)
   have q123 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 q26 _ (@Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) q8 _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 q25))) 2
   have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 25 _ 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 19 2 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 26 _ 33 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 27 _ 33 rfl rfl) _ _ q120 _ _ (@Tropic.spot_intro q5 q31 26 _ 33 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q125 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q122 _ q123) _ q124
   have q128 := fun (q126 : ¬Tropic.Good q5 true false q26) => @Iff.mp (q25 < 1) _ (Tropic.Op.ltNot q5 q25 q8) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q25) (@Tropic.Step.sign_cover q5 q26 q126))
   have q129 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) (Classical.byContradiction q128)
   have q130 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 20)) q129 2
   have q131 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q125) _ q130
   have q132 := Tropic.spot_intro q5 q31 25 (Tropic.Op.sub q5 (Scale.v ⊥) 2) 33 rfl rfl
   have q133 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ _) Scale.v_bot)
   have q134 := Tropic.spot_intro q5 q31 27 (Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 33 rfl rfl
   have q135 := Tropic.Op.eqSub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
   have q136 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q135 rfl
   have q137 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ q134 (Tropic.Step.of_zero _ _ true q136)
   have q141 := fun (q121 : ¬Tropic.Promo q5 true q25 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q120 q121) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 25))
     (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q132 q133) _ q138 :); (Tropic.Lin.finish q5 q31 true q25 true (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2)))
                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 33 5))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 25)) (Tropic.Pack.spot
                                                                 (Nat.pow 33 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.Pack.spot
                                                                 (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 20)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 33 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 27))))))
                                                                 (Tropic.Lin.plus _ _ _ _ _ q131 _ q139) 1 (@Tropic.checked q5 q31 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q72 q25) (HB.ell_pos q24)) :)
   have q142 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q141)
   have q143 := Tropic.Mag.weak _ _ _ q36 _ _ q120 _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q36 _ _ q142 q117) (Tropic.Mag.twoMark q5 q33)
   have q144 := Tropic.Mag.plus _ _ _ _ q143 _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77 (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2)
   have q145 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) _ _ q120 q142 q117 (Tropic.Mag.twoMark q5 q33)
   have q148 := And.left (@And.right _ _ (@And.right _ _ (@span z f h)))
   have q149 := @Iff.mp (q29 ≤ Playhouse.master z) (Tropic.Good q5 true true (Tropic.Op.sub q5 q29 q19)) (Tropic.Op.leSub q5 q29 q19) q148
   have q150 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q5 q31 40 _ 33 rfl rfl) q149
   have q154 := fun (q146 : ¬Tropic.Cmp q5 q36 q29 q19) => have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q146 :); have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))) q147 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 40))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q29 _ (@Tropic.Lin.radd q5 q31 _ _
     (@Tropic.spot_intro q5 q31 40 _ 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q29 _ (Tropic.spot_intro q5 q31 39 q29 33 rfl rfl) (@Tropic.Op.subRow q5 q29 q19))) _ q151 :);
     (Tropic.Lin.finish q5 q31 true q29 true (Tropic.Pack.spot (Nat.pow 33 39)) (Tropic.spot_intro q5 q31 39 q29 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 40)) (Tropic.Pack.spot
        (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 39)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 40))))) q152 0
        (@Tropic.checked q5 q31 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q72 q29) (Slot.t_pos (s f))) :)
   have q155 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 39 q29 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) (Classical.byContradiction q154) q114 (Tropic.Mag.twoMark q5 q33)
   have q160 := Tropic.spot_intro q5 q31 12 (Scale.v (Playhouse.high z).h) 33 rfl rfl
   have q161 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v StageSize.R) (Scale.v (Playhouse.high z).h) q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q162 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q33 _ q22 (@Tropic.Mag.leftMark q5 q33 _ q23 (@Tropic.Mag.rootMark q5 q33)))
   have q163 := Tropic.Mag.weak _ _ _ _ _ _ q160 _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q161) q162
   have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ q160 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q12 _ q163 (@Tropic.checked q5 q31 _ 33 rfl rfl)
   have q165 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl)
   have q166 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 14 _ 33 rfl rfl) (@Tropic.Mag.rightMark q5 q33 _ q22 (@Tropic.Mag.leftMark q5 q33 _ q23 (@Tropic.Mag.rootMark q5 q33)))
   have q167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q166
   have q169 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 33 _ 33 rfl rfl) q21 _ (Tropic.spot_intro q5 q31 13 q21 33 rfl rfl) q22 _
     (Tropic.spot_intro q5 q31 15 q22 33 rfl rfl) (@Tropic.Op.subRow q5 q22 q21)))
   have q173 := fun (q168 : ¬Tropic.Promo q5 true q21 q22) => have q170 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q31 15 q22 33 rfl rfl) q168 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 15))) q170 (Tropic.Pack.spot (Nat.pow 33 33)) q49 :); (Tropic.Lin.finish q5 q31 true q21 true (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q5 q31 13 q21 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 33)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.spot (Nat.pow 33 33)))) (Tropic.Lin.plus _ _ _ _ _ q169 _ q171) 0
                                                                          (@Tropic.checked q5 q31 _ 33 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 q72 q21) (@And.left _ _ (@Q_large _))) :)
   have q174 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173)
   have q175 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q176 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 400000000) q21 q8) (@Iff.refl _) (Q_gap q175)
   have q177 := Tropic.Step.cmp_link _ q36 _ _ q174 (Tropic.Step.cmp_z _ _ _ _ q176)
   have q178 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q31 15 q22 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 14 _ 33 rfl rfl) (Tropic.Step.cost_lb q5 q22) q177 (Tropic.Mag.twoMark q5 q33)
   have q179 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q31 13 q21 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 15 q22 33 rfl rfl) q174 (Tropic.Step.cmp_z _ _ _ _ q176) (Tropic.Mag.twoMark q5 q33)
   have q180 := Tropic.Mag.plus _ _ _ _ q167 _ (Tropic.Mag.plus _ _ _ _ q178 _ q179)
   have q181 := Tropic.checked q5 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))) 33 rfl rfl
   have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 13 q21 33 rfl rfl) q176 q12 _ q180 q181
   have q185 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 17 rfl)
   have q186 := @Iff.mp _ (¬Tropic.Cmp q5 q23 (Ej 17) q8) (@Iff.refl _) q185
   have q187 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 1 _ 33 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q64)
   have q189 := Tropic.Lin.rzPlus _ _ _ q122 _ (@Tropic.Lin.rzPlus q5 q31 _ (@Tropic.Lin.radd q5 q31 q18 _ (@Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) q6 _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 19 2 33 rfl rfl) (@Tropic.Op.subRow q5 _ q6)) _ q123)
   have q192 := @Iff.mp _ (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 2 q6) (Scale.two_le (View.level View.mid))
   have q193 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) q192
   have q194 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q193 _ q130
   have q196 := fun (q188 : ¬Tropic.Promo q5 true q25 q6) => have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) q188 :); have q191 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q189)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) q190 :); (Tropic.Lin.finish q5 q31 true q25 true (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))
                                                                      (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 33 5))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))
                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 20)) 2))) (Tropic.Lin.plus _ _ _ _ _ q191 _ q194) 1 (@Tropic.checked q5 q31 _ 33 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q5 q72 q25) (HB.ell_pos q24)) :)
   have q197 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q196)
   have q198 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 1 _ 33 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_link _ q36 _ _ q197 q117) (Tropic.Mag.twoMark q5 q33)
   have q201 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q165)
   have q206 := Tropic.Mag.ofUnit _ _ q23 _ q165
   have q208 := fun (q200 : Tropic.Cmp q5 q36 (Tropic.Step.cost q5 (Ej 17)) q8) => have q202 := (Tropic.Mag.plus _ _ _ _ q201 _ (@Tropic.Mag.weak q5 q31 q23 q36 _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) q8 _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q200 (@Tropic.Step.cmp_link q5 q36 _ _ (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q186)) (@Tropic.Mag.twoMark q5 q23)) :); have q203 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ q202 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q204 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) q203 :); have q205 := (Tropic.Mag.plus _ _ _ _ q204 _
     (@Tropic.Mag.weak q5 q31 q23 q36 _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q186) (@Tropic.Mag.twoMark q5 q23)) :);
     have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) q186 q12 _ (Tropic.Mag.plus _ _ _ _ q206 _ q205) (@Tropic.checked q5 q31 _ 33 rfl rfl) :);
     (Tropic.Mag.finish _ _ q207 :)
   have q209 := Tropic.Mag.ofUnit _ _ q36 _ (Tropic.Mag.negUnit _ _ _ q165)
   have q212 := fun (q210 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q210)
   have q221 := fun (q199 : Tropic.Cmp q5 q36 q16 q8) => have q213 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q199 q212 (Tropic.Mag.rootMark q5 q36) :);
     have q214 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q209 _ q213) (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q215 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q186) q214 :); have q216 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q5 q31 q36 q36 _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) (@Tropic.Step.cost_ub q5 _ q208) (@Tropic.Step.cmp_link q5 q36 _ _ (@Tropic.Step.cost_lb q5 _)
     (Tropic.Step.cmp_z _ _ _ _ q186)) (@Tropic.Mag.rootMark q5 q36)) _ q215 :); have q217 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q209 _ q216)
     (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q218 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) q217 :); have q219 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q36 _ q165) _ q218 :);
     have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) q208 q12 _ q219 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q220 :)
   have q222 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) (Tropic.Step.cost_ub _ _ q221) q212 (Tropic.Mag.twoMark q5 q33)
   have q224 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q31 _ q122) _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 q18 _ (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) q6 _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 19 2 33 rfl rfl) (@Tropic.Op.subRow q5 _ q6)))
   have q225 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 23 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) q6 _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl)
     (@Tropic.Op.subRow q5 q6 q15))) _ (@Tropic.Lin.rzTimes q5 q31 _ (@Tropic.Lin.radd q5 q31 q26 _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) q8 _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 q25)) 2)
   have q226 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q224 _ q225)
   have q228 := Tropic.Mag.weak _ _ _ q36 _ _ q120 _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q36 _ _ q142 q117) (Tropic.Mag.twoMark q5 q23)
   have q229 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) _ _ q120 q142 q117 (Tropic.Mag.twoMark q5 q23)
   have q231 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q31 _ q122 _ (@Tropic.Lin.radd q5 q31 q18 _ (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) q6 _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 19 2 33 rfl rfl) (@Tropic.Op.subRow q5 _ q6))) _ (@Tropic.Lin.rzPlus q5 q31 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 23 _ 33 rfl rfl) q15 _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) q6 _
     (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) (@Tropic.Op.subRow q5 q6 q15)) _ q123)
   have q232 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q231) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q193
   have q234 := Tropic.spot_intro q5 q31 23 (Tropic.Op.sub q5 q6 q15) 33 rfl rfl
   have q235 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 q15) rfl)
   have q236 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q234 q235) _ q130
   have q239 := fun (q230 : ¬Tropic.Promo q5 true q25 q15) => have q233 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) q230 :); have q237 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 3))) q233 _ q236 :); (Tropic.Lin.finish q5 q31 true q25 true (Tropic.Pack.spot (Nat.pow 33 21)) (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 33 23)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4)))) (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 23))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 20)) 2))))
                                         (Tropic.Lin.plus _ _ _ _ _ q232 _ q237) 1 (@Tropic.checked q5 q31 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q72 q25) (HB.ell_pos q24)) :)
   have q240 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q239)
   have q251 := fun (q227 : Tropic.Cmp q5 q36 q15 q25) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) q227 (Tropic.Step.cmp_link _ q36 _ _ q240 q117)
     (Tropic.Mag.twoMark q5 q23) :); have q242 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q229 _ q241) :); have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q23 _ q201 _ (@Tropic.Mag.weak q5 q31 q23 q36 q16 _
     (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) q15 _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) (Tropic.Step.cost_ub _ _ q221) q212 (@Tropic.Mag.twoMark q5 q23))) _ q242 :); have q244 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) _ q243 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl)
     (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q186) q244 :); have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q31 q23 q36 _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18
     (Ej 17) 33 rfl rfl) (@Tropic.Step.cost_ub q5 _ q208) (@Tropic.Step.cmp_link q5 q36 _ _ (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q186)) (@Tropic.Mag.twoMark q5 q23)) _ q245 :); have q247 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q201 _ q246) (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q248 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) q247 :);
     have q249 := (Tropic.Mag.plus _ _ _ _ q248 _ (@Tropic.Mag.weak q5 q31 q23 q36 _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) (@Tropic.Step.cost_lb q5 _)
     (Tropic.Step.cmp_z _ _ _ _ q186) (Tropic.Mag.twoMark q5 q23)) :); have q250 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) q186 q12 _
     (Tropic.Mag.plus _ _ _ _ q206 _ q249) (@Tropic.checked q5 q31 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q250 :)
   have q252 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) q251
   have q253 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) q252 2
   have q255 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q6 q15) rfl)
   have q258 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q5 q31 _ (@Tropic.Lin.radd q5 q31 q26 _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) q8 _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@Tropic.Op.subRow q5 q8 q25)))
   have q262 := fun (q260 : ¬Tropic.Good q5 true false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q5 true true q25) (Tropic.Op.ltNot q5 q72 q25) (HB.ell_pos q24) (Tropic.Step.sign_cover _ _ q260)
   have q263 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) (Classical.byContradiction q262)
   have q267 := fun (q265 : Tropic.Good q5 true true q26) => @Iff.mp (q25 < 1) _ (Tropic.Op.ltNot q5 q25 q8) (Slot.ell_lt (s f)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q8 q25) q265)
   have q269 := fun (q257 : ¬Tropic.Cmp q5 q36 q26 q8) => have q259 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q257 :); have q264 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 5))) q259 (Tropic.Pack.spot (Nat.pow 33 21)) q263 :); (Tropic.Lin.finish q5 q31 true q26 true (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.spot (Nat.pow 33 21)))) (Tropic.Lin.plus _ _ _ _ _ q258 _ q264) 0
                                                                          (@Tropic.checked q5 q31 _ 33 rfl rfl) q267 :)
   have q273 := fun (q270 : Tropic.Good q5 false false q26) => have q271 := (@Iff.mpr _ (Tropic.Good q5 true true q26) (Tropic.Op.leSub q5 q8 q25) (Tropic.Step.of_zero _ _ true q270) :);
     (@Iff.mp (q25 < 1) _ (Tropic.Op.ltNot q5 q25 q8) (Slot.ell_lt (s f)) q271 :)
   have q274 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (Classical.byContradiction q269) q273 (Tropic.Mag.twoMark q5 q23)
   have q284 := fun (q256 : Tropic.Cmp q5 q36 q15 q26) => have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) q256 (Tropic.Step.cmp_link _ q36 _ _ q240 q117)
     (Tropic.Mag.twoMark q5 q23) :); have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q23 _ q201 _ (@Tropic.Mag.weak q5 q31 q23 q36 q16 _ (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) q15 _
     (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) (Tropic.Step.cost_ub _ _ q221) q212 (Tropic.Mag.twoMark q5 q23))) _ (Tropic.Mag.plus _ _ _ _ q274 _ q275) :); have q277 := (Tropic.Mag.forceMark _ _ _ _ _
     (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) _ q276 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl)
     (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q186) q277 :); have q279 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q31 q23 q36 _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18
     (Ej 17) 33 rfl rfl) (@Tropic.Step.cost_ub q5 _ q208) (@Tropic.Step.cmp_link q5 q36 _ _ (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q186)) (Tropic.Mag.twoMark q5 q23)) _ q278 :); have q280 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q201 _ q279) (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q281 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) q280 :);
     have q282 := (Tropic.Mag.plus _ _ _ _ q281 _ (@Tropic.Mag.weak q5 q31 q23 q36 _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (@Tropic.spot_intro q5 q31 22 _ 33 rfl rfl) (@Tropic.Step.cost_lb q5 _)
     (Tropic.Step.cmp_z _ _ _ _ q186) (Tropic.Mag.twoMark q5 q23)) :); have q283 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) q186 q12 _
     (Tropic.Mag.plus _ _ _ _ q206 _ q282) (@Tropic.checked q5 q31 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q283 :)
   have q285 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) q284
   have q286 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) q285 2
   have q287 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q234 q255) _ q286
   have q290 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q239)
   have q292 := fun (q223 : ¬Tropic.Cmp q5 q36 q15 q18) => have q254 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) q223 :); have q288 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 33 4)) q254 _ q287 :); have q289 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q226 _ q253) _ q288 :);
     (Tropic.Lin.finish q5 q31 true q15 true (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4))
        (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23)) (Tropic.Pack.spot
        (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 5)))) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 21))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 23))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) 2)))) q289 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q290 :)
   have q293 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 3 q15 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) (Classical.byContradiction q292) (Tropic.Step.cmp_link _ q36 _ _ q240 q117) (Tropic.Mag.twoMark q5 q33)
   have q295 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q31 21 q25 33 rfl rfl) (Classical.byContradiction q262)
   have q296 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 21)) q295 2
   have q297 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q31 20 q26 33 rfl rfl) (Classical.byContradiction q128)
   have q298 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 20)) q297 2
   have q304 := fun (q302 : Tropic.Good q5 true false q18) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q292) (Tropic.Step.cmp_link _ q36 _ _ q240 q117) (Tropic.Step.sign_zero _ _ q302 q192)
   have q306 := fun (q294 : ¬Tropic.Cmp q5 q36 q18 q6) => have q299 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) q294 :); have q300 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q5 q31 _ q18 _ q189) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) q299 :); have q301 := (Tropic.Lin.plus _ _ _ _ _ q300 _ (Tropic.Lin.plus _ _ _ _ _ q296 _ q298) :);
     (Tropic.Lin.finish q5 q31 true q18 false (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 33 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 5)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 2)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 21))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 5))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 21)) 2) (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 33 20)) 2))) q301 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q304 :)
   have q307 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q292) (Tropic.Step.cmp_link _ q36 _ _ q240 q117)
   have q308 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 4 q18 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 2 q6 33 rfl rfl) (Classical.byContradiction q306) q307 (Tropic.Mag.twoMark q5 q33)
   have q309 := Tropic.Mag.plus _ _ _ _ q222 _ (Tropic.Mag.plus _ _ _ _ q293 _ q308)
   have q310 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q187 _ q198) _ q309
   have q311 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q31 0 q16 33 rfl rfl) _ q310 (@Tropic.checked q5 q31 _ 33 rfl rfl)
   have q312 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q186) q311
   have q313 := Tropic.checked q5 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 18))))) 33 rfl rfl
   have q314 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 18 (Ej 17) 33 rfl rfl) q186 q12 _ q312 q313
   have q321 := And.right (@And.right _ _ (@And.right _ _ (@span z f h)))
   have q322 := @Iff.mp (Slot.b (s f) ≤ Playhouse.master z) (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b q24) q19)) (Tropic.Op.leSub q5 (HB.b q24) q19) (And.left q321)
   have q323 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q31 41 _ 33 rfl rfl) q322
   have q327 := fun (q325 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (HB.b q24) (HB.a q24))) => Iff.mp (Tropic.Op.ltNot q5 (HB.a q24) (HB.b q24)) (HB.lt q24) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ _) (@Tropic.Step.sign_cover q5 _ q325))
   have q328 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q5 q31 43 _ 33 rfl rfl) (Classical.byContradiction q327)
   have q329 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 43)) q328 2
   have q330 := Tropic.spot_intro q5 q31 46 (Tropic.Op.sub q5 (HB.b q24) (2 * Slot.a (s f))) 33 rfl rfl
   have q331 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (HB.b q24) (2 * Slot.a (s f)))) (Tropic.Op.leSub q5 (HB.b q24) (2 * Slot.a (s f))) (Params.b_le (s f))
   have q332 := Tropic.Lin.plus _ _ _ _ _ q329 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 46))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q330 q331)
   have q336 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 36 (y f) 33 rfl rfl) _ _ q98 rfl
   have q337 := Tropic.Lin.rzPlus _ _ _ q336 _ (@Tropic.Lin.rzPlus q5 q31 _ (@Tropic.Lin.rzNeg q5 q31 _ q99) _ (@Tropic.Lin.radd q5 q31 q20 _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 36 (y f) 33 rfl rfl) (@Tropic.Op.subRow q5 _ q19)))
   have q345 := fun (q343 : ¬Tropic.Good q5 true false q29) => @Iff.mp (0 < q29) (¬Tropic.Good q5 true true q29) (Tropic.Op.ltNot q5 q72 q29) (Slot.t_pos (s f)) (Tropic.Step.sign_cover _ _ q343)
   have q346 := Tropic.Step.prod_sign q5 q29 q25 q30 rfl false false (Classical.byContradiction q345) (Classical.byContradiction q262)
   have q347 := Tropic.Lin.ofGood _ _ _ q7 false _ _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q346
   have q357 := @Iff.mp (y f ≤ Playhouse.master z) (Tropic.Good q5 true true q20) (Tropic.Op.leSub q5 (y f) q19) (@And.left _ _ (@And.right _ _ (@span z f h)))
   have q358 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q357
   have q369 := Tropic.Lin.ofGood _ _ true q20 false _ _ (Tropic.spot_intro q5 q31 36 (y f) 33 rfl rfl) (@And.left _ _ (@span z f h))
   have q456 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q27 q23) (@Playhouse.pods z))
   have q460 := Tropic.Step.prod_sign q5 q27 q19 q28 rfl false false (trop_hnatCast (hcard (Playhouse.Pod z))) (Tropic.Step.pow_even q5 q13 q19 1 rfl)
   have q463 := fun (q459 : Tropic.Good q5 true true q27) => have q461 := (Tropic.Step.prod_sign q5 q27 q19 q28 rfl true false q459 (Tropic.Step.pow_even q5 q13 q19 1 rfl) :);
     (Tropic.Step.prod_nz q5 q27 q19 q28 rfl q58 q61 (Tropic.Step.sign_zero _ _ q460 q461) :)
   have q465 := fun (q454 : ¬Tropic.Cmp q5 q36 q27 q23) => have q455 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q454 :); have q457 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 16))) q455 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q39 q456) :); have q458 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q27 _
     (@Tropic.Lin.radd q5 q31 _ _ q39 q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q27 _ (Tropic.spot_intro q5 q31 29 q27 33 rfl rfl) (@Tropic.Op.subRow q5 q27 q23))) _ q457 :);
     (Tropic.Lin.finish q5 q31 true q27 true (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.spot_intro q5 q31 29 q27 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.Pack.spot
        (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) q458 0
        (@Tropic.checked q5 q31 _ 33 rfl rfl) q463 :)
   have q466 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 29 q27 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) (Classical.byContradiction q465) q58 (Tropic.Mag.twoMark q5 q33)
   have q533 := fun (q1 : ¬(Scale.Mod (View.level View.mid) q2 ∧ Scale.Mod (View.level View.mid) (earn f))) => have q386 := (fun (q90 : Tropic.Good q5 true true q2) => have q93 := (Tropic.Step.sign_zero q5 q2 (@And.left _ _
     (@total z f h)) q90 :); have q94 := (fun (q92 : ¬Tropic.Cmp q5 q6 q2 q8) => Tropic.Step.cmp_z _ _ _ _ q92 q93 :); have q96 := (fun (q91 : Tropic.Cmp q5 q6 q7 q8) => have q95 := (@And.intro (Scale.Mod (View.level View.mid) q2)
     (Scale.Mod (View.level View.mid) (earn f)) (Classical.byContradiction q94) q91 :); (q1 q95 :) :); have q316 := (fun (q111 : Tropic.Cmp q5 q36 q7 q30) => have q156 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q111 (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q5 q33) :); have q157 := (Tropic.Mag.plus _ _ _ _ q145 _
     (Tropic.Mag.plus _ _ _ _ q155 _ q156) :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q80) _ (Tropic.Mag.plus _ _ _ _ q144 _ q157) :); have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q96 q12 _ q158 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q183 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q164) q182 :);
     have q184 := (Tropic.Mag.joinOut _ _ _ _ q183 (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _
     (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83) (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q184 q314) :) :); have q317 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q316 :); have q318 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 28)) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))) q317 :); have q319 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q109) _ q318 :); have q340 := (fun (q338 : Tropic.Cmp q5 q36 q7 q2) => Tropic.Step.cmp_link _ _ _ _ q338 (Tropic.Step.cmp_z _ _ _ _ q96) q93 :); have q341 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) q340 :); have q342 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q337) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q341 :); have q355 := (fun
     (q348 : Tropic.Cmp q5 q36 q7 q19) => have q349 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 2) _ (@Tropic.Mag.plus q5 q31 q33 _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _
     (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77 (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2) _ (@Tropic.Mag.weak q5 q31 q33 q36 q7 _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q19 _
     (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q348 (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q5 q33))) :); have q350 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _
     (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.times _ _ _ _ q65 2))) _ q349 :); have q351 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q96 q12 _ q350 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q352 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q351 q164) q182 :); have q353 := (Tropic.Mag.joinOut _ _ _ _ q352
     (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83)
     (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q353 q314) :) :); have q356 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q355 :);
     have q359 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) q356 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q358 :); have q360 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 33 38)) q347 _ q359 :); have q362 := (fun (q335 : ¬Tropic.Good q5 true true q7) => Tropic.Lin.finish q5 q31 true q7 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
     (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 38)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))))) (Tropic.Lin.plus _ _ _ _ _ q342 _ q360) 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q335 :); have q364 := (fun
     (q334 : Tropic.Good q5 true false q7) => have q363 := (Tropic.Step.sign_zero _ _ q334 (Classical.byContradiction q362) :); (Tropic.Step.cmp_z _ _ _ _ q96 q363 :) :); have q366 := (fun (q97 : ¬Tropic.Cmp q5 q36 q7 q20) =>
     have q320 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q97 :); have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q320 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 41))) q323 :); have q333 := (Tropic.Lin.plus _ _ _ _ _ q319 _ (Tropic.Lin.plus _ _ _ _ _ q324 _ q332) :); (Tropic.Lin.finish q5 q31 true q7 false (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 41)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 43)) (Tropic.Pack.spot
     (Nat.pow 33 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 33 44)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 46)) (Tropic.Pack.spot (Nat.pow 33 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 43)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 46)))))) q333 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q364 :) :); have q367 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) (Classical.byContradiction q366) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.twoMark q5 q33) :); have q375 := (fun
     (q373 : Tropic.Good q5 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q366) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Step.sign_zero _ _ q373 q357) :); have q377 := (fun (q368 : ¬Tropic.Cmp q5 q36 q20 q19) =>
     have q370 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q368 :); have q371 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 36)) q369 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))) q370 :); have q372 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q20 _ (@Tropic.Lin.radd q5 q31 q20 _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 36 (y f) 33 rfl rfl) (@Tropic.Op.subRow q5 _ q19))) _ q371 :); (Tropic.Lin.finish q5 q31 true q20 false (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 36)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 8))))) q372 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q375 :) :); have q378 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q366) (Tropic.Step.cmp_z _ _ _ _ q96) :);
     have q379 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) (Classical.byContradiction q377) q378 (Tropic.Mag.twoMark q5 q33) :);
     have q380 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.times _ _ _ _ q79 2) _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77
     (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2)) _ (Tropic.Mag.plus _ _ _ _ q367 _ q379) :); have q381 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (@Tropic.Mag.ofUnit q5 q31 q33 _
     (@Tropic.Mag.ofOne q5 q31 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl))) _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.times _ _ _ _ q65 2))) _ q380 :); have q382 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q96 q12 _ q381 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q383 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q382 q164) q182 :);
     have q384 := (Tropic.Mag.joinOut _ _ _ _ q383 (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _
     (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83) (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q384 q314) :) :); have q388 := (fun (q84 : ¬Tropic.Cmp q5 q36 q2 q28) =>
     have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 30 q28 33 rfl rfl) q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) q85 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 35))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q2 _ (@Tropic.Lin.radd q5 q31 _ _ (@Tropic.spot_intro q5 q31 35 _ 33 rfl rfl) q28 _
     (Tropic.spot_intro q5 q31 30 q28 33 rfl rfl) q2 _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) (@Tropic.Op.subRow q5 q2 q28))) _ q88 :); (Tropic.Lin.finish q5 q31 true q2 true (Tropic.Pack.spot (Nat.pow 33 28))
     (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 35)) (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 35))))) q89 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q386 :) :); have q452 := (fun
     (q389 : Tropic.Good q5 false false q2) => have q392 := (fun (q391 : ¬Tropic.Cmp q5 q6 q2 q8) => Tropic.Step.cmp_z _ _ _ _ q391 q389 :); have q394 := (fun (q390 : Tropic.Cmp q5 q6 q7 q8) => have q393 := (@And.intro (Scale.Mod
     (View.level View.mid) q2) (Scale.Mod (View.level View.mid) (earn f)) (Classical.byContradiction q392) q390 :); (q1 q393 :) :); have q403 := (fun (q396 : Tropic.Cmp q5 q36 q7 q30) => have q397 := (Tropic.Mag.plus _ _ _ _ q145 _
     (@Tropic.Mag.plus q5 q31 q33 _ q155 _ (@Tropic.Mag.weak q5 q31 q33 q36 q7 _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q30 _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q396 (@Tropic.Step.cmp_z q5 q6 q7 q8 q394)
     (Tropic.Mag.twoMark q5 q33))) :); have q398 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q80) _ (Tropic.Mag.plus _ _ _ _ q144 _ q397) :); have q399 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q394 q12 _ q398 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q400 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q399 q164) q182 :); have q401 := (Tropic.Mag.joinOut _ _ _ _ q400 (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _
     (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83) (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q401 q314) :) :); have q404 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q403 :); have q405 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 28)) q110
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))) q404 :); have q406 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q109) _ q405 :); have q414 := (fun (q412 : Tropic.Cmp q5 q36 q7 q2) =>
     Tropic.Step.cmp_link _ _ _ _ q412 (Tropic.Step.cmp_z _ _ _ _ q394) q389 :); have q415 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) q414 :); have q416 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q337) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q415 :); have q424 := (fun (q417 : Tropic.Cmp q5 q36 q7 q19) => have q418 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 2) _
     (@Tropic.Mag.plus q5 q31 q33 _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77 (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2) _
     (@Tropic.Mag.weak q5 q31 q33 q36 q7 _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q417 (Tropic.Step.cmp_z _ _ _ _ q394) (Tropic.Mag.twoMark q5 q33))) :);
     have q419 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.times _ _ _ _ q65 2))) _ q418 :);
     have q420 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q394 q12 _ q419 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q421 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q420 q164) q182 :); have q422 := (Tropic.Mag.joinOut _ _ _ _ q421 (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _
     (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83) (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q422 q314) :) :); have q425 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q424 :); have q426 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))) q425 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q358 :); have q427 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 38)) q347 _ q426 :); have q429 := (fun (q411 : ¬Tropic.Good q5 true true q7) =>
     Tropic.Lin.finish q5 q31 true q7 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
     (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 38)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11)))))) (Tropic.Lin.plus _ _ _ _ _ q416 _ q427) 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q411 :); have q431 := (fun (q410 : Tropic.Good q5 true false q7) => have q430 := (Tropic.Step.sign_zero _ _ q410
     (Classical.byContradiction q429) :); (Tropic.Step.cmp_z _ _ _ _ q394 q430 :) :); have q433 := (fun (q395 : ¬Tropic.Cmp q5 q36 q7 q20) => have q407 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q395 :); have q408 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q407 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41))) q323 :);
     have q409 := (Tropic.Lin.plus _ _ _ _ _ q406 _ (Tropic.Lin.plus _ _ _ _ _ q408 _ q332) :); (Tropic.Lin.finish q5 q31 true q7 false (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 41))
     (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 43)) (Tropic.Pack.spot (Nat.pow 33 44)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 33 44)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 46)) (Tropic.Pack.spot (Nat.pow 33 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42))))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 33 43)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 46)))))) q409 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q431 :) :); have q434 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) (Classical.byContradiction q433) (Tropic.Step.cmp_z _ _ _ _ q394) (Tropic.Mag.twoMark q5 q33) :); have q441 := (fun
     (q439 : Tropic.Good q5 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q433) (Tropic.Step.cmp_z _ _ _ _ q394) (Tropic.Step.sign_zero _ _ q439 q357) :); have q443 := (fun (q435 : ¬Tropic.Cmp q5 q36 q20 q19) =>
     have q436 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q435 :); have q437 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 36)) q369 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))) q436 :); have q438 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q20 _ (@Tropic.Lin.radd q5 q31 q20 _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 36 (y f) 33 rfl rfl) (@Tropic.Op.subRow q5 _ q19))) _ q437 :); (Tropic.Lin.finish q5 q31 true q20 false (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 36)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 8))))) q438 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q441 :) :); have q444 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q433) (Tropic.Step.cmp_z _ _ _ _ q394) :);
     have q445 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) (Classical.byContradiction q443) q444 (Tropic.Mag.twoMark q5 q33) :);
     have q446 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.times _ _ _ _ q79 2) _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77
     (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2)) _ (Tropic.Mag.plus _ _ _ _ q434 _ q445) :); have q447 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _
     (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.times _ _ _ _ q65 2))) _ q446 :); have q448 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q394 q12 _ q447 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q449 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q448 q164) q182 :); have q450 := (Tropic.Mag.joinOut _ _ _ _ q449
     (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83)
     (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q450 q314) :) :); have q453 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 30 q28 33 rfl rfl) (Classical.byContradiction q388) q452 (Tropic.Mag.twoMark q5 q33) :); have q467 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _
     (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77 (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2) _ (Tropic.Mag.plus _ _ _ _ q453 _ q466) :); have q468 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q34 _ q81) _ (Tropic.Mag.plus _ _ _ _ q83 _ q467) :); have q473 := (fun (q9 : ¬Tropic.Cmp q5 q6 q2 q8) => have q469 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 5 q8 33 rfl rfl) _ _
     (@Tropic.spot_intro q5 _ 28 q2 33 rfl rfl) q9 q12 _ q468 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q470 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q469 q164) q182 :); have q471 := (Tropic.Mag.joinOut _ _ _ _ q470
     (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83)
     (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q471 q314) :) :); have q475 := (fun (q3 : Tropic.Cmp q5 q6 q7 q8) => have q474 := (@And.intro (Scale.Mod (View.level View.mid) q2) (Scale.Mod
     (View.level View.mid) (earn f)) (Classical.byContradiction q473) q3 :); (q1 q474 :) :); have q484 := (fun (q477 : Tropic.Cmp q5 q36 q7 q30) => have q478 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q5 q31 q33 _ q155 _
     (@Tropic.Mag.weak q5 q31 q33 q36 q7 _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q30 _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q477 (@Tropic.Step.cmp_z q5 q6 q7 q8 q475) (Tropic.Mag.twoMark q5 q33))) :);
     have q479 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q80) _ (Tropic.Mag.plus _ _ _ _ q144 _ q478) :); have q480 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q475 q12 _ q479 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q481 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q480 q164) q182 :); have q482 := (Tropic.Mag.joinOut _ _ _ _ q481
     (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83)
     (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q482 q314) :) :); have q485 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 38 q30 33 rfl rfl) q484 :);
     have q486 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 28)) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))) q485 :); have q487 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q109) _ q486 :);
     have q495 := (fun (q493 : Tropic.Cmp q5 q36 q7 q2) => have q494 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q475 q12 _ (@Tropic.Mag.plus q5 q31 q6 _
     (@Tropic.Mag.weak q5 q31 q6 q6 q2 _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) (Classical.byContradiction q473) q452 (@Tropic.Mag.rootMark q5 q6)) _ (@Tropic.Mag.weak q5 q31 q6 q36 q7 _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q2 _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) q493 (@Tropic.Step.cmp_z q5 q6 q7 q8 q475) (@Tropic.Mag.twoMark q5 q6))) (@Tropic.checked q5 q31 _ 33 rfl rfl) :);
     (Tropic.Mag.finish _ _ q494 :) :); have q496 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 28 q2 33 rfl rfl) q495 :); have q497 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q337)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28))) q496 :); have q505 := (fun (q498 : Tropic.Cmp q5 q36 q7 q19) => have q499 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q79 2) _ (@Tropic.Mag.plus q5 q31 q33 _
     (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77 (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2) _ (@Tropic.Mag.weak q5 q31 q33 q36 q7 _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q498 (@Tropic.Step.cmp_z q5 q6 q7 q8 q475) (Tropic.Mag.twoMark q5 q33))) :); have q500 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.times _ _ _ _ q65 2))) _ q499 :); have q501 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) q475 q12 _ q500 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q502 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q501 q164) q182 :); have q503 := (Tropic.Mag.joinOut _ _ _ _ q502 (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _
     (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83) (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q503 q314) :) :); have q506 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q505 :); have q507 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))) q506 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q358 :); have q508 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 38)) q347 _ q507 :); have q510 := (fun (q492 : ¬Tropic.Good q5 true true q7) =>
     Tropic.Lin.finish q5 q31 true q7 true (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot
     (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 36)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 38)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11)))))) (Tropic.Lin.plus _ _ _ _ _ q497 _ q508) 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q492 :); have q512 := (fun (q491 : Tropic.Good q5 true false q7) => have q511 := (Tropic.Step.sign_zero _ _ q491
     (Classical.byContradiction q510) :); (Tropic.Step.cmp_z _ _ _ _ q475 q511 :) :); have q514 := (fun (q476 : ¬Tropic.Cmp q5 q36 q7 q20) => have q488 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q476 :); have q489 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q488 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41))) q323 :);
     have q490 := (Tropic.Lin.plus _ _ _ _ _ q487 _ (Tropic.Lin.plus _ _ _ _ _ q489 _ q332) :); (Tropic.Lin.finish q5 q31 true q7 false (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 41))
     (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 43)) (Tropic.Pack.spot (Nat.pow 33 44)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 45)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 33 44)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 46)) (Tropic.Pack.spot (Nat.pow 33 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 42))))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 41)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 33 43)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 46)))))) q490 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q512 :) :); have q515 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q31 6 q7 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) (Classical.byContradiction q514) (Tropic.Step.cmp_z _ _ _ _ q475) (Tropic.Mag.twoMark q5 q33) :); have q522 := (fun
     (q520 : Tropic.Good q5 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q514) (Tropic.Step.cmp_z _ _ _ _ q475) (Tropic.Step.sign_zero _ _ q520 q357) :); have q524 := (fun (q516 : ¬Tropic.Cmp q5 q36 q20 q19) =>
     have q517 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) q516 :); have q518 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 36)) q369 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 8))) q517 :); have q519 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q31 _ q20 _ (@Tropic.Lin.radd q5 q31 q20 _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) q19 _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) _ _
     (Tropic.spot_intro q5 q31 36 (y f) 33 rfl rfl) (@Tropic.Op.subRow q5 _ q19))) _ q518 :); (Tropic.Lin.finish q5 q31 true q20 false (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 36)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 36)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 8))))) q519 0 (@Tropic.checked q5 q31 _ 33 rfl rfl) q522 :) :); have q525 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q514) (Tropic.Step.cmp_z _ _ _ _ q475) :);
     have q526 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q31 11 q20 33 rfl rfl) _ _ (Tropic.spot_intro q5 q31 8 q19 33 rfl rfl) (Classical.byContradiction q524) q525 (Tropic.Mag.twoMark q5 q33) :);
     have q527 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.times _ _ _ _ q79 2) _ (@Tropic.Mag.times q5 q31 q33 _ (@Tropic.Mag.weak q5 q31 q33 q36 q13 _ (Tropic.spot_intro q5 q31 7 q13 33 rfl rfl) _ _ q66 q77
     (Tropic.Step.cmp_z _ _ _ _ q14) (Tropic.Mag.twoMark q5 q33)) 2)) _ (Tropic.Mag.plus _ _ _ _ q515 _ q526) :); have q528 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _
     (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q32) _ (Tropic.Mag.times _ _ _ _ q65 2))) _ q527 :); have q529 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 33 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 6 _ 33 rfl rfl) q475 q12 _ q528 (@Tropic.checked q5 q31 _ 33 rfl rfl) :); have q530 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q529 q164) q182 :); have q531 := (Tropic.Mag.joinOut _ _ _ _ q530
     (@Tropic.Mag.forceOut q5 q31 q33 q22 q8 _ (Tropic.spot_intro q5 q31 5 q8 33 rfl rfl) q23 _ (Tropic.spot_intro q5 q31 16 q23 33 rfl rfl) q57 q12 _ (@Tropic.Mag.plus q5 q31 q33 _ (Tropic.Mag.ofUnit _ _ q33 _ q165) _ q83)
     (@Tropic.checked q5 q31 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q531 q314) :)
   exact Classical.byContradiction q533)

end Fit

end Advert

end OAI.NumberTheory.EllipticRank.Casting
