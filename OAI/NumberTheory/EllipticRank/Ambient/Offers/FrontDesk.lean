-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Advert
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Almanac

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

namespace Advert
variable {z : Playhouse} [z.OffBook] {f : Advert z}
variable (h : f.Fit)
include h

omit [z.OffBook] in
theorem Fit.nominal :
    (∀ p : (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))), 0 ≤ 
                           (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Scenery.Path (delta% (delta% ρ.1).2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span (delta% (delta% ρ.1).2)
                              (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Path (delta% (delta% ρ.1).2).toScenery) (Transfer.Prog.readType
                              ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) p)
                              (fixed ℝ) (by
                               (set_option backward.isDefEq.respectTransparency false in
                                have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                                  (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q4.run (q7.run i))).toScenery) (q9 : Rep q7.stage p q8) =>
                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                  have q11 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ f q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _
                                  (fun ρ => Scenery.Path ρ.1.2.toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                  (fixed Production) Transfer.Prog.empty z.p)) _ p _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) _ (fixed ℝ) _ q12 (@Transfer.tr_std q7.stage Type ℝ) :);
                                  (Transfer.doneBase q7.stage _ q13 :) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                  (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q15 :); (Transfer.discharge _ _ _ _ _ q16 q14 :) :); (Transfer.discharge _ _
                                  (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
                                exact Transfer.doneClose _ _ q21))) ∧ (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Scenery.Path (delta% (delta% ρ.1).2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Path (delta% (delta% ρ.1).2).toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) p) (fixed ℝ) (by
                                                                          (set_option backward.isDefEq.respectTransparency false in
                                                                           have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1)
                                                                             (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage)
                                                                             (q8 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q4.run (q7.run i))).toScenery) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                             Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :);
                                                                             have q11 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ f q5 q6 q7) :);
                                                                             have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                                             Scenery.Path ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p)) _ p _ q8 q11 q9 :);
                                                                             have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) _ (fixed ℝ) _ q12 (@Transfer.tr_std q7.stage Type ℝ) :);
                                                                             (Transfer.doneBase q7.stage _ q13 :) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i))
                                                                             (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q15 :);
                                                                             (Transfer.discharge _ _ _ _ _ q16 q14 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                             (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
                                                                           exact Transfer.doneClose _ _ q21))) ≤ z.master) := by
  have hz : 0 ≤ z.master := sq_nonneg _
  have x := h.range
  have y := And.intro h.span.1 h.span.2.1
  (suffices q0 : ∀ (P : Production), 0 ≤ P.bar ^ 2 → ∀ {f : Flyer P.toScenery}, (∀ (j : Scenery.Pad P.toScenery), 0 ≤ f.x j ∧ f.x j ≤ P.bar ^ 2) → 0 ≤ f.y ∧ f.y ≤ P.bar ^ 2 → ∀ (p : Scenery.Path P.toScenery), 0 ≤ Flyer.span f p ∧ Flyer.span f p ≤ P.bar ^ 2 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q7 := fixed ℝ
      have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (Playhouse.bar z)
      let q10 := sceneOf z.p
      have q33 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.x._proof_1 z f
      have q50 := @_root_.OAI.NumberTheory.EllipticRank.Casting.Advert.y._proof_1 z f
      let q65 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
      let q66 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q65
      have q108 := Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q4 z.p)
      have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q121 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ 0) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
        (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ q10 _ (fun i => (q2 (q5.run i)).toScenery) (@Transfer.Prog.models_empty q5.stage) q12 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q10) _ q13 :); have q15 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q7 _ (Playhouse.bar z) _ (fun i => (q2 (q5.run i)).bar) (@Transfer.Prog.models_empty q5.stage) q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Playhouse.master z) _ (fun i => (q2
        (q5.run i)).bar ^ 2 :) q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q15) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q120 := (fun (q18 : Reidx q5.stage)
        (q19 : (∀ (i : ShelfModel.Sample), 0 ≤ (q2 (q5.run (q18.run i))).bar ^ 2 :)) => have q118 := (fun (q20 : Reidx q18.stage) (q21 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q18.run (q20.run i)))).toScenery)
        (q22 : Rep q20.stage f q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q18.run (q20.run i)))) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q18) q20) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q23 :); have q45 := (fun (q25 : Obj.El (Playhouse.Pod z)) (q26 : Reidx q20.stage)
        (q27 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q18.run (q20.run (q26.run i))))).toScenery) (q28 : Rep q26.stage q25 q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q26.stage) (@Transfer.tr_std q26.stage ℝ 0) :); have q30 := (@ieval._proof_1 (Playhouse.Pod z) q7 (Advert.x f) q25 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
        (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 (q5.run (q18.run (q20.run (q26.run i))))).toScenery) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q26.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q20) q26))) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) q31
        (@Transfer.tr_std q26.stage Type ℝ) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ q33 _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty q26.stage)
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q20) q26)) (@Rep.reidx _ _ _ f q21 q22 q26)) :); have q35 := (@Transfer.Prog.models_push q26.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr (Playhouse.Pod z) q7) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Playhouse.Pod z)) q7)
        (Advert.x f) (fun i => ⟨⟨PUnit.unit, Scenery.Pad (q2 (q5.run (q18.run (q20.run (q26.run i))))).toScenery⟩, ℝ⟩) (fun i => (q21 (q26.run i)).x) q32 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2)
        (Playhouse.Pod z) _ q25 _ q27 q35 q28 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval (Advert.x f) q25) _ (fun i => (q21 (q26.run i)).x (q27 i)) q29 (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) :);
        have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (ieval (Advert.x f) q25) _ (fun i => (q21 (q26.run i)).x (q27 i))
        (@Transfer.Prog.models_empty q26.stage) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q10 _ (fun i => (q2 (q5.run (q18.run (q20.run
        (q26.run i))))).toScenery) (@Transfer.Prog.models_empty q26.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q26.stage)
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q20) q26))) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q10) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _
        (Playhouse.bar z) _ (fun i => (q2 (q5.run (q18.run (q20.run (q26.run i))))).bar) (@Transfer.Prog.models_empty q26.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Playhouse.master z) _ (fun i => (q2 (q5.run
        (q18.run (q20.run (q26.run i))))).bar ^ 2 :) q39 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q42) :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); (Transfer.tr_and _ _ _ _ q38 q44 :) :);
        have q46 := (@Transfer.tr_all q20.stage (Playhouse.Pod z) (fun i => Scenery.Pad (q2 (q5.run (q18.run (q20.run i)))).toScenery) (fun j => 0 ≤ ieval (Advert.x f) j ∧ ieval (Advert.x f) j ≤ Playhouse.master z) (fun i j =>
        0 ≤ (q21 i).x j ∧ (q21 i).x j ≤ (q2 (q5.run (q18.run (q20.run i)))).bar ^ 2 :) q24 q45 :); have q117 := (fun (q47 : Reidx q20.stage) (q48 : (∀ (i : ShelfModel.Sample) (j : Scenery.Pad (q2 (q5.run (q18.run (q20.run
        (q47.run i))))).toScenery), 0 ≤ (q21 (q47.run i)).x j ∧ (q21 (q47.run i)).x j ≤ (q2 (q5.run (q18.run (q20.run (q47.run i))))).bar ^ 2 :)) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q47.stage) (@Transfer.tr_std q47.stage ℝ 0) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ q50 _ (@Transfer.Prog.models_push _ _ _ _ _ f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
        (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q20) q47)) (@Rep.reidx _ _ _ f q21 q22 q47)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Advert.y f) _
        (fun i => (q21 (q47.run i)).y) q49 q51 :); have q53 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Advert.y f) _ (fun i => (q21 (q47.run i)).y)
        (@Transfer.Prog.models_empty q47.stage) q51 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q10 _ (fun i => (q2 (q5.run (q18.run (q20.run (q47.run i))))).toScenery)
        (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q5) q18) q20) q47))) :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q10) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Playhouse.bar z) _ (fun i => (q2 (q5.run
        (q18.run (q20.run (q47.run i))))).bar) (@Transfer.Prog.models_empty q47.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Playhouse.master z) _ (fun i => (q2 (q5.run (q18.run (q20.run
        (q47.run i))))).bar ^ 2 :) q54 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q57) :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q115 := (fun (q60 : Reidx q47.stage)
        (q61 : (∀ (i : ShelfModel.Sample), 0 ≤ (q21 (q47.run (q60.run i))).y ∧ (q21 (q47.run (q60.run i))).y ≤ (q2 (q5.run (q18.run (q20.run (q47.run (q60.run i)))))).bar ^ 2 :)) => have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q20.run (q47.run (q60.run i)))))) (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q18) q20) q47) q60) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q62 :);
        have q109 : (∀ (q64 : Obj.El q66), ∀ (q67 : Reidx q60.stage), ∀ (q68 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q5.run (q18.run (q20.run (q47.run (q60.run
          (q67.run i))))))).toScenery), (Rep q67.stage q64 q68) → @Transfer.Tr q67.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q7
          (Transfer.Prog.push Unit (fun ρ => ℝ) q7 Transfer.Prog.empty 0) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) × Scenery.Path ρ.fst.snd.toScenery) (fun ρ => ℝ) (fun ρ =>
          Flyer.span ρ.fst.snd ρ.snd) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7 (q108 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) q65 f) q64) q7) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ)
          (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7) (Playhouse.Adverts z) f (fun i => Flyer (y i).toScenery)
          (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q65 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i =>
          PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ =>
          ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7) q66 q64 (fun i => Scenery.Path (y (r.run i)).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q65 (fun i =>
          ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 =>
          Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7)
          (Transfer.Prog.fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7
          (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64 (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production)
          (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i =>
          PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))))) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ =>
          ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q7 (Transfer.Prog.push Unit (fun ρ => ℝ) q7 Transfer.Prog.empty (Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.snd.toScenery) × Scenery.Path ρ.fst.snd.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.fst.snd ρ.snd) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7 (q108
          (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7)
          fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery)
          (Playhouse.Adverts z) q65 f) q64) q7) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7) (Playhouse.Adverts z) f (fun i => Flyer (y i).toScenery)
          (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q65 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i =>
          PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ =>
          ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7) q66 q64 (fun i => Scenery.Path (y (r.run i)).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q65 (fun i =>
          ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 =>
          Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7)
          (Transfer.Prog.fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64) q7
          (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push
          ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64 (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production)
          (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i =>
          PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))))) (Playhouse.master z))) (fun (i : ShelfModel.Sample) => @And
          (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, Flyer.span (q21 (q47.run (q60.run (q67.run i)))) (q68 i)⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), 0⟩, Flyer.span (q21
          (q47.run (q60.run (q67.run i)))) (q68 i)⟩))) (@LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Flyer.span (q21 (q47.run (q60.run (q67.run i)))) (q68 i)⟩, (q2 (q5.run (q18.run (q20.run
          (q47.run (q60.run (q67.run i))))))).bar ^ 2⟩))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (⟨⟨(), Flyer.span (q21 (q47.run (q60.run (q67.run i)))) (q68 i)⟩, (q2 (q5.run (q18.run (q20.run (q47.run (q60.run
          (q67.run i))))))).bar ^ 2⟩)))) :) := (fun (q64 : Obj.El q66) (q67 : Reidx q60.stage) (q68 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q5.run (q18.run (q20.run (q47.run (q60.run (q67.run i))))))).toScenery)
        (q69 : Rep q67.stage q64 q68) => have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q67.stage) (@Transfer.tr_std q67.stage ℝ 0) :); have q91 := (fun (q71 : ShelfModel.Stage) =>
        have q89 := (fun (q72 : ShelfModel.Sample → Production) (q73 : Rep q71 z.p q72) => have q87 := (fun (q74 : Reidx q71) (q75 : (i : ShelfModel.Sample) → Flyer (q72 (q74.run i)).toScenery) (q76 : Rep q74.stage f q75) =>
        have q84 := (fun (q77 : Reidx q74.stage) (q78 : (i : ShelfModel.Sample) → Scenery.Path (q72 (q74.run (q77.run i))).toScenery) (q79 : Rep q77.stage q64 q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
        (fun i => q72 (q74.run (q77.run i))) (@Transfer.Prog.models_empty q77.stage) (Rep.reidx (Rep.reidx q73 q74) q77) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q75
        (q77.run i)) q80 (@Rep.reidx _ _ _ f q75 q76 q77) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 _ q64 _ q78 q81 q79 :); have q83 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        Flyer.span ρ.1.2 ρ.2) _ q7 _ q82 (@Transfer.tr_std q77.stage Type ℝ) :); (Transfer.doneBase q77.stage _ q83 :) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q72 (q74.run i))
        (@Transfer.Prog.models_empty q74.stage) (Rep.reidx q73 q74) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q85 :); (Transfer.discharge _ _ _ _ _ q86 q84 :) :); (Transfer.discharge _ _
        (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q71 _ _ q65 _ (@Transfer.Prog.models_push q71 (PUnit.{1}) _ q4 _ z.p _ q72 (@Transfer.Prog.models_empty q71) q73)) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q71 (Type 2) Production) q89 :) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q20.run (q47.run (q60.run (q67.run i)))))))
        (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q20) q47) q60) q67) :); have q93 := (Transfer.Prog.models_push _
        (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q21 (q47.run (q60.run (q67.run i)))) q92 (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q21 q22 q47) q60) q67) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 _ q64 _ q68 q93 q69 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q91) _ q94 :); let q96 := (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) q64 :);
        have q97 := (Transfer.doneClose _ _ q91 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ)
        (fun ρ => Flyer.span ρ.1.2 ρ.2) q96 q7 q97) _ (fun i => Flyer.span (q21 (q47.run (q60.run (q67.run i)))) (q68 i)) q70 q95 :); have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q98 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q18.run (q20.run (q47.run (q60.run (q67.run i))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q18) q20) q47) q60) q67) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q10 _ (fun i => (q2 (q5.run (q18.run (q20.run (q47.run (q60.run (q67.run i))))))).toScenery) (@Transfer.Prog.models_empty q67.stage) q101 :);
        have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q10) _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Playhouse.bar z) _ (fun i => (q2 (q5.run (q18.run (q20.run (q47.run (q60.run
        (q67.run i))))))).bar) (@Transfer.Prog.models_empty q67.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Transfer.Prog.read
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) q96 q7 q97) _ (fun i => Flyer.span (q21 (q47.run (q60.run (q67.run i)))) (q68 i))
        (@Transfer.Prog.models_empty q67.stage) q95 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ (Playhouse.master z) _ (fun i => (q2 (q5.run (q18.run (q20.run (q47.run (q60.run (q67.run i))))))).bar ^ 2 :) q105
        (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q104) :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q106 :); (Transfer.tr_and _ _ _ _ q99 q107 :) :); have q110 := (@Transfer.tr_all q60.stage q66 (fun i =>
        Scenery.Path (q2 (q5.run (q18.run (q20.run (q47.run (q60.run i)))))).toScenery) (fun p => 0 ≤ Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
        Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery)
        (Playhouse.Adverts z) q65 f) p) q7 (q108 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery)
        (Playhouse.Adverts z) q65 f) p) q7) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) (Playhouse.Adverts z) f (fun i => Flyer (y i).toScenery)
        (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q65 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i =>
        PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ)
        (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) q66 p (fun i => Scenery.Path (y (r.run i)).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q65 (fun i =>
        ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 =>
        Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7)
        (Transfer.Prog.fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7 (fun i =>
        ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit)
        (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) ∧ Transfer.Prog.read
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7 (q108 (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun y h =>
        Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7)
        (Playhouse.Adverts z) f (fun i => Flyer (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q65 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ =>
        Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) q66 p (fun i => Scenery.Path (y (r.run i)).toScenery)
        (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q65 (fun i => ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
        (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7) (Transfer.Prog.fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f) p) q7 (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩)
        (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery)
        (Playhouse.Adverts z) q65 f) p (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q65 f (fun i =>
        ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty
        (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) ≤ Playhouse.master z) (fun i p => 0 ≤ Flyer.span (q21 (q47.run (q60.run i))) p ∧ Flyer.span (q21 (q47.run (q60.run i))) p ≤ (q2 (q5.run (q18.run
        (q20.run (q47.run (q60.run i)))))).bar ^ 2 :) q63 q109 :); have q113 := (fun (q111 : ShelfModel.Sample) => q0 _ (q19 (q20.run (q47.run (q60.run q111)))) (q48 (q60.run q111)) (q61 q111) :); (Transfer.doneBase q60.stage _
        (Transfer.finish _ _ q110 q113) :) :); (Transfer.dischargeProof _ _ _ y _ (Transfer.tr_and _ _ _ _ q53 q59) q115 :) :); (Transfer.dischargeProof _ _ _ x _ q46 q117 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx q3 q5) q18))) q118 :) :);
        (Transfer.dischargeProof _ _ _ hz _ q17 q120 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q123 :)
      exact Transfer.doneClose _ _ q125); clear f h nominal hz x y; intro P hz f x y)
  rintro (i|j)
  · exact x i
  · simp only [Flyer.span,Scenery.format]
    split
    · exact y
    · exact ⟨le_rfl,hz⟩

set_option maxHeartbeats 4000000 in
theorem Fit.widths (a : (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)))) :
    |(Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Scenery.Lane (delta% (delta% ρ.1).2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Lane (delta% (delta% ρ.1).2).toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) a) (fixed ℝ) (by
         (set_option backward.isDefEq.respectTransparency false in
          have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery)
            (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q4.run (q7.run i))).toScenery) (q9 : Rep q7.stage a q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
            Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
            (Playhouse.Adverts z) _ f _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ f q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production)
            (fun ρ => Scenery.Lane ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p)) _ a _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
            Flyer.widths ρ.1.2 ρ.2) _ (fixed ℝ) _ q12 (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q13 :) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
            (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Lane ρ.2.toScenery) _ _ q15 :); (Transfer.discharge _ _ _ _ _ q16 q14 :) :);
            (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
          exact Transfer.doneClose _ _ q21)))| ≤ (z.n : ℝˢ)^2 ∧
      (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Scenery.Lane (delta% (delta% ρ.1).2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths (delta% (delta% ρ.1).2) (delta% ρ.2))
         (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Lane (delta% (delta% ρ.1).2).toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane
         (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
         (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) a) (fixed ℝ) (by
          (set_option backward.isDefEq.respectTransparency false in
           have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery)
             (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q4.run (q7.run i))).toScenery) (q9 : Rep q7.stage a q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
             Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
             (Playhouse.Adverts z) _ f _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ f q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production)
             (fun ρ => Scenery.Lane ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p)) _ a _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
             Flyer.widths ρ.1.2 ρ.2) _ (fixed ℝ) _ q12 (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q13 :) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
             (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Lane ρ.2.toScenery) _ _ q15 :); (Transfer.discharge _ _ _ _ _ q16 q14 :) :);
             (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
           exact Transfer.doneClose _ _ q21))) ≤ z.n * (z.widthTape - z.trim) := by
  obtain ⟨p,e⟩ : ∃ p : (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))), 
                                   (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Scenery.Lane (delta% (delta% ρ.1).2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths (delta% (delta% ρ.1).2)
                                      (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Lane (delta% (delta% ρ.1).2).toScenery) (Transfer.Prog.readType
                                      ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)))
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery) (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                      (fixed Production) Transfer.Prog.empty (delta% z.1)) f) a) (fixed ℝ) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2
                                          (q4.run i)).toScenery) (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q4.run (q7.run i))).toScenery) (q9 : Rep q7.stage a q8) =>
                                          have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx
                                          (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ f q5 q6 q7) :);
                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery)
                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p)) _ a _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                          Flyer.widths ρ.1.2 ρ.2) _ (fixed ℝ) _ q12 (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q13 :) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                          (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                          Scenery.Lane ρ.2.toScenery) _ _ q15 :); (Transfer.discharge _ _ _ _ _ q16 q14 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                          (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
                                        exact Transfer.doneClose _ _ q21))) =
      z.n * ((Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) × Scenery.Path (delta% (delta% ρ.1).2).toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span (delta% (delta% ρ.1).2) (delta% ρ.2))
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Scenery.Path (delta% (delta% ρ.1).2).toScenery) (Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path
        (delta% ρ.2).toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1))) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
        (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f) p) (fixed ℝ) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Flyer (q2 (q4.run i)).toScenery)
                    (q6 : Rep q4.stage f q5) => have q14 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q4.run (q7.run i))).toScenery) (q9 : Rep q7.stage p q8) => have q10 := (Transfer.Prog.models_push _
                    (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                    Flyer ρ.2.toScenery) (Playhouse.Adverts z) _ f _ (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ f q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) (Transfer.Prog.readType
                    ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p)) _ p _ q8 q11 q9 :); have q13 := (Transfer.Prog.fits _
                    (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) _ (fixed ℝ) _ q12 (@Transfer.tr_std q7.stage Type ℝ) :); (Transfer.doneBase q7.stage _ q13 :) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Production)
                    (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q15 :);
                    (Transfer.discharge _ _ _ _ _ q16 q14 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2
                    (@Transfer.Prog.models_empty q1) q3)) q17 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q19 :)
                  exact Transfer.doneClose _ _ q21))) - 2*z.fold) := by
    (suffices q0 : ∀ (P : Production) {f : Flyer P.toScenery} (a : Scenery.Lane P.toScenery), ∃ (p : Scenery.Path P.toScenery), Flyer.widths f a = Nat.cast P.dial.n * (Flyer.span f p - Nat.cast (nat_lit 2) * Scenery.fold P.toScenery) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := fixed Production
        let q10 := Playhouse.Adverts z
        let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
        let q17 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q16
        let q19 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q16
        let q35 := fixed ℝ
        have q44 := fun (q23 : ShelfModel.Stage) => have q42 := (fun (q24 : ShelfModel.Sample → Production) (q25 : Rep q23 z.p q24) => have q40 := (fun (q26 : Reidx q23) (q27 : (i : ShelfModel.Sample) → Flyer (q24 (q26.run i)).toScenery)
          (q28 : Rep q26.stage f q27) => have q37 := (fun (q29 : Reidx q26.stage) (q30 : (i : ShelfModel.Sample) → Scenery.Lane (q24 (q26.run (q29.run i))).toScenery) (q31 : Rep q29.stage a q30) => have q32 := (Transfer.Prog.models_push _
          (fun ρ => Production) q4 _ z.p _ (fun i => q24 (q26.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q25 q26) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Flyer ρ.2.toScenery) q10 _ f _ (fun i => q27 (q29.run i)) q32 (@Rep.reidx _ q10 _ f q27 q28 q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) q17 _ a _ q30 q33 q31 :);
          have q36 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) _ q35 _ q34 (@Transfer.tr_std q29.stage Type ℝ) :); (Transfer.doneBase q29.stage _ q36 :) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
          Production) q4 _ z.p _ (fun i => q24 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q25 q26) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Lane ρ.2.toScenery) _ _ q38 :);
          (Transfer.discharge _ _ _ _ _ q39 q37 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q23 _ _ q16 _ (@Transfer.Prog.models_push q23 (PUnit.{1}) _ q4 _ z.p _ q24
          (@Transfer.Prog.models_empty q23) q25)) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23 (Type 2) Production) q42 :)
        have q74 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q75 := 2 * Playhouse.fold z
        have q78 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z)
        have q84 := @instMulHy._proof_1 ℝ Real.instMul 2 (Playhouse.fold z)
        have q94 := Transfer.doneClose _ _ q44
        have q95 := Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q4 z.p)
        have q96 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast (Playhouse.n z))
        have q98 := Transfer.doneClose _ _ q44
        have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q107 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q105 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run i))).toScenery) (q9 : Rep q7.stage f q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
          (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Lane ρ.2.toScenery) _ _ q11 :); have q104 := (fun (q13 : Reidx q7.stage)
          (q14 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q5.run (q7.run (q13.run i)))).toScenery) (q15 : Rep q13.stage a q14) =>
          have q97 : (∀ (q18 : Obj.El q19), ∀ (q20 : Reidx q13.stage), ∀ (q21 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q5.run (q7.run (q13.run (q20.run i))))).toScenery), (Rep q20.stage q18 q21) → @Transfer.Tr q20.stage
            (Transfer.Prog.read ((ρ : (ρ : (_ : Unit) × Production) × Flyer ρ.snd.toScenery) × Scenery.Lane ρ.fst.snd.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.fst.snd ρ.snd) (Transfer.Prog.push
            ((ρ : (_ : Unit) × Production) × Flyer ρ.snd.toScenery) (fun ρ => Scenery.Lane ρ.fst.snd.toScenery) q17 (Transfer.Prog.push ((_ : Unit) × Production) (fun ρ => Flyer ρ.snd.toScenery) q10 (Transfer.Prog.push Unit (fun ρ =>
            Production) q4 Transfer.Prog.empty z.p) f) a) q35 q94 = Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) q35
            (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) q35 Transfer.Prog.empty (hnatCast (Playhouse.n z))) (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ)
            (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
            Flyer ρ.2.toScenery) q10 q16 f) q18) q35 (q95 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) fun j =>
            Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) q4 z.p Production
            (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ)
            (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
            Flyer ρ.2.toScenery) q10 q16 f) q18) q35) q10 f (fun i => Flyer (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 (fun i => ⟨PUnit.unit, y i⟩)
            (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
            ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
            (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) q19 q18 (fun i => Scenery.Path (y (r.run i)).toScenery)
            (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q16 (fun i => ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
            (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage (Transfer.Prog.Fits
            ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
            (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) (Transfer.Prog.fits
            ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
            (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35 (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩)
            (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18
            (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i =>
            y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1))
            (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) - q75)) q35 (q96 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
            Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
            Flyer ρ.2.toScenery) q10 q16 f) q18) q35 (q95 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) fun j =>
            Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) q4 z.p Production
            (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ)
            (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
            Flyer ρ.2.toScenery) q10 q16 f) q18) q35) q10 f (fun i => Flyer (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 (fun i => ⟨PUnit.unit, y i⟩)
            (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
            ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
            (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) q19 q18 (fun i => Scenery.Path (y (r.run i)).toScenery)
            (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q16 (fun i => ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
            (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage (Transfer.Prog.Fits
            ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
            (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35) (Transfer.Prog.fits
            ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
            (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18) q35 (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩)
            (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18
            (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i =>
            y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1))
            (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) - q75))) (fun (i : ShelfModel.Sample) => @Eq ℝ (@Flyer.widths (@Program.toScenery (@Production.toProgram (@Sigma.snd Unit (fun ρ => Production) (@Sigma.fst
            ((_ : Unit) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst ((ρ : (_ : Unit) × Production) × Flyer ρ.snd.toScenery) (fun ρ => Scenery.Lane ρ.fst.snd.toScenery) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q20.run i))))⟩, q8
            (q13.run (q20.run i))⟩, q14 (q20.run i)⟩)))))) (@Sigma.snd ((_ : Unit) × Production) (fun ρ => Flyer ρ.snd.toScenery) (@Sigma.fst ((ρ : (_ : Unit) × Production) × Flyer ρ.snd.toScenery) (fun ρ =>
            Scenery.Lane ρ.fst.snd.toScenery) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q20.run i))))⟩, q8 (q13.run (q20.run i))⟩, q14 (q20.run i)⟩))) (@Sigma.snd ((ρ : (_ : Unit) × Production) × Flyer ρ.snd.toScenery) (fun ρ =>
            Scenery.Lane ρ.fst.snd.toScenery) (⟨⟨⟨(), q2 (q5.run (q7.run (q13.run (q20.run i))))⟩, q8 (q13.run (q20.run i))⟩, q14 (q20.run i)⟩))) (@HMul.hMul ℝ ℝ ℝ _ ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun
            (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit (@Nat.cast Real Real.instNatCast (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))))).dial.n)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub) (@Flyer.span (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q7
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))))).toScenery (q8 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13 (@Reidx.run
            (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))) (q21 i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
            (Scenery.fold (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))))).toScenery)))).1.2)
            ((@Sigma.mk (@Sigma Unit fun (ρ : Unit) => Real) (fun (ρ : @Sigma Unit fun (ρ : Unit) => Real) => Real) (@Sigma.mk Unit (fun (ρ : Unit) => Real) Unit.unit (@Nat.cast Real Real.instNatCast (q2 (@Reidx.run q1 q5 (@Reidx.run
            (@Reidx.stage q1 q5) q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))))).dial.n)) (@HSub.hSub Real Real Real (@instHSub Real Real.instSub)
            (@Flyer.span (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))))).toScenery (q8
            (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))) (q21 i)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul)
            (@Nat.cast Real Real.instNatCast (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (Scenery.fold (q2 (@Reidx.run q1 q5 (@Reidx.run (@Reidx.stage q1 q5) q7 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q5) q7) q13
            (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q5) q7) q13) q20 i))))).toScenery)))).2)))) := (fun (q18 : Obj.El q19) (q20 : Reidx q13.stage) (q21 : (i : ShelfModel.Sample) → Scenery.Path (q2 (q5.run (q7.run (q13.run
          (q20.run i))))).toScenery) (q22 : Rep q20.stage q18 q21) => have q45 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q13) q20 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
          (q5.run (q7.run (q13.run (q20.run i))))) (@Transfer.Prog.models_empty q20.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q8 (q13.run (q20.run i))) q46 (Rep.reidx
          (@Rep.reidx _ q10 _ f q8 q9 q13) q20) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) q17 _ a _ (fun i => q14 (q20.run i)) q47 (@Rep.reidx _ q17 _ a q14 q15 q20) :);
          have q49 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q44) _ q48 :); let q50 := (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19
          (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) q18 :); have q71 := (fun (q51 : ShelfModel.Stage) => have q69 := (fun (q52 : ShelfModel.Sample → Production) (q53 : Rep q51 z.p q52) =>
          have q67 := (fun (q54 : Reidx q51) (q55 : (i : ShelfModel.Sample) → Flyer (q52 (q54.run i)).toScenery) (q56 : Rep q54.stage f q55) => have q64 := (fun (q57 : Reidx q54.stage) (q58 : (i : ShelfModel.Sample) → Scenery.Path (q52
          (q54.run (q57.run i))).toScenery) (q59 : Rep q57.stage q18 q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q52 (q54.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx
          (Rep.reidx q53 q54) q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q55 (q57.run i)) q60 (@Rep.reidx _ q10 _ f q55 q56 q57) :); have q62 := (Transfer.Prog.models_push _
          (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 _ q18 _ q58 q61 q59 :); have q63 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) _ q35 _ q62 (@Transfer.tr_std q57.stage Type ℝ) :);
          (Transfer.doneBase q57.stage _ q63 :) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q52 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q53 q54) :);
          have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q65 :); (Transfer.discharge _ _ _ _ _ q66 q64 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType q51 _ _ q16 _
          (@Transfer.Prog.models_push q51 (PUnit.{1}) _ q4 _ z.p _ q52 (@Transfer.Prog.models_empty q51) q53)) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 (Type 2) Production) q69 :) :);
          have q72 := (Transfer.doneClose _ _ q71 :); let q73 := (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
          Flyer.span ρ.1.2 ρ.2) q50 q35 q72 :); let q76 := (q73 - q75 :); have q77 := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast (Playhouse.n z)) q76 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q20.stage) q45) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q7.run
          (q13.run (q20.run i))))).toScenery) (@Transfer.Prog.models_empty q20.stage) q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 (sceneOf z.p)) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ (Playhouse.n z) _ (fun i => (q2 (q5.run (q7.run (q13.run (q20.run i))))).dial.n) (@Transfer.Prog.models_empty q20.stage) q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q35 _ (hnatCast (Playhouse.n z)) _
          (fun i => Nat.cast (q2 (q5.run (q7.run (q13.run (q20.run i))))).dial.n) (@Transfer.Prog.models_empty q20.stage) (Transfer.Prog.rep_read _ _ _ _ _ q78 _ q82) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q35 _ 2 _
          (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q20.stage) (@Transfer.tr_std q20.stage ℝ (Nat.cast 2)) :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.fold._proof_1 z) _ q46 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q35 _ (Playhouse.fold z) _ (fun i => Scenery.fold (q2 (q5.run (q7.run (q13.run (q20.run i))))).toScenery) q85 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q19 _ q18 _ q21 q47 q22 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q35 _ q73 _ (fun i => Flyer.span (q8 (q13.run (q20.run i))) (q21 i)) (@Transfer.Prog.models_empty q20.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q88) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q35 _ q75 _ (fun i => Nat.cast 2 * Scenery.fold (q2 (q5.run (q7.run (q13.run (q20.run i))))).toScenery) q89
          (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q87) :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q73 q75) _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q35 _ q76 _ (fun i =>
          Flyer.span (q8 (q13.run (q20.run i))) (q21 i) - Nat.cast 2 * Scenery.fold (q2 (q5.run (q7.run (q13.run (q20.run i))))).toScenery) q83 q91 :); (Transfer.tr_eq _ _ _ _ _ _ q49 (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q92) :) :);
          have q99 := (@Transfer.tr_ex q13.stage q19 (fun i => Scenery.Path (q2 (q5.run (q7.run (q13.run i)))).toScenery) (fun p => Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery)
          (fun ρ => Scenery.Lane ρ.1.2.toScenery) q17 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) a) q35 q98 = hnatCast (Playhouse.n z) * (Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p) q35 (q95 (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p) q35) fun j => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p) q35) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun y h =>
          Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p) q35) q10 f (fun i => Flyer
          (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q16 (fun i => ⟨PUnit.unit, y i⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
          (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery)
          (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
          Flyer ρ.2.toScenery) q10 q16 f) p) q35) q19 p (fun i => Scenery.Path (y (r.run i)).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q16 (fun i => ⟨PUnit.unit, y
          (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 =>
          Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p) q35) (Transfer.Prog.fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
          Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p) q35 (fun i => ⟨⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩)
          (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q19 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f) p
          (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q16 f (fun i => ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1
          (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (Rep.reidx h r) r_1))
          (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) - q75)) (fun i p => Flyer.widths (q8 (q13.run i)) (q14 i) = Nat.cast (q2 (q5.run (q7.run (q13.run i)))).dial.n * (Flyer.span (q8 (q13.run i)) p - Nat.cast 2 * Scenery.fold (q2
          (q5.run (q7.run (q13.run i)))).toScenery)) (@Transfer.Prog.rep_readType _ _ _ q16 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx
          (Rep.reidx q3 q5) q7) q13))) q97 :); have q102 := (fun (q100 : ShelfModel.Sample) => @q0 (q2 (q5.run (q7.run (q13.run q100)))) (q8 (q13.run q100)) (q14 q100) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q99 q102) :) :);
          (Transfer.discharge _ _ _ _ _ q12 q104 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _)
          (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q105 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q109 :)
        exact Transfer.doneClose _ _ q111); clear f h widths a; intro P f a)
    obtain ⟨p,i,rfl⟩ := P.lane a
    exact ⟨p,f.widths_walk p i⟩
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := fixed Production
   let q3 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q2 Transfer.Prog.empty z.p
   let q4 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q3
   let q5 := Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Playhouse.Adverts z) q3 f
   let q6 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q4 q5 a
   have q27 := fun (q7 : ShelfModel.Stage) => have q25 := (fun (q8 : ShelfModel.Sample → Production) (q9 : Rep q7 z.p q8) => have q23 := (fun (q10 : Reidx q7) (q11 : (i : ShelfModel.Sample) → Flyer (q8 (q10.run i)).toScenery)
     (q12 : Rep q10.stage f q11) => have q20 := (fun (q13 : Reidx q10.stage) (q14 : (i : ShelfModel.Sample) → Scenery.Lane (q8 (q10.run (q13.run i))).toScenery) (q15 : Rep q13.stage a q14) => have q16 := (Transfer.Prog.models_push _
     (fun ρ => Production) q2 _ z.p _ (fun i => q8 (q10.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q9 q10) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
     (Playhouse.Adverts z) _ f _ (fun i => q11 (q13.run i)) q16 (@Rep.reidx _ _ _ f q11 q12 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) q4 _ a _ q14 q17 q15 :); have q19 := (Transfer.Prog.fits _
     (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) _ (fixed ℝ) _ q18 (@Transfer.tr_std q13.stage Type ℝ) :); (Transfer.doneBase q13.stage _ q19 :) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Production) q2 _ z.p _ (fun i => q8
     (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q9 q10) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Lane ρ.2.toScenery) _ _ q21 :); (Transfer.discharge _ _ _ _ _ q22 q20 :) :);
     (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q7 _ _ q3 _ (@Transfer.Prog.models_push q7 (PUnit.{1}) _ q2 _ z.p _ q8 (@Transfer.Prog.models_empty q7) q9)) q23 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q7 (Type 2) Production) q25 :)
   have q28 := Transfer.doneClose _ _ q27
   let q29 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) q6 (fixed ℝ) q28
   let q30 := |q29|
   let q31 : (Hy ℝ) := hnatCast (Playhouse.n z)
   let q32 := q31 ^ 2
   let q33 := Playhouse.widthTape z - Playhouse.trim z
   let q34 := q31 * q33
   have q35 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q36 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q37 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q36 }
   let q38 := Tropic.Step.one q37
   have q39 := @Iff.mp _ (¬Tropic.Cmp q37 (Q 300000000) (Q 400000000) q38) (@Iff.refl _) (Q_gap q35)
   let q40 := (Playhouse.high z).toSettings
   let q41 := Scale.v q40.h
   have q42 := Tropic.Step.cmp_link q37 q41 (Q 400000000) q38 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39)
   let q43 := Scale.v q40.sharp
   let q44 : (Hy ℝ) := hnatCast q40.T
   have q45 := @Iff.mp _ (¬Tropic.Cmp q37 q43 q31 (q44 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q40))
   let q46 := Q 1000000000
   let q47 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Path ρ.2.toScenery) q3
   let q48 := Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Path ρ.1.2.toScenery) q47 q5 p
   have q69 := fun (q49 : ShelfModel.Stage) => have q67 := (fun (q50 : ShelfModel.Sample → Production) (q51 : Rep q49 z.p q50) => have q65 := (fun (q52 : Reidx q49) (q53 : (i : ShelfModel.Sample) → Flyer (q50 (q52.run i)).toScenery)
     (q54 : Rep q52.stage f q53) => have q62 := (fun (q55 : Reidx q52.stage) (q56 : (i : ShelfModel.Sample) → Scenery.Path (q50 (q52.run (q55.run i))).toScenery) (q57 : Rep q55.stage p q56) => have q58 := (Transfer.Prog.models_push _
     (fun ρ => Production) q2 _ z.p _ (fun i => q50 (q52.run (q55.run i))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx (Rep.reidx q51 q52) q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery)
     (Playhouse.Adverts z) _ f _ (fun i => q53 (q55.run i)) q58 (@Rep.reidx _ _ _ f q53 q54 q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Path ρ.1.2.toScenery) q47 _ p _ q56 q59 q57 :);
     have q61 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) _ (fixed ℝ) _ q60 (@Transfer.tr_std q55.stage Type ℝ) :); (Transfer.doneBase q55.stage _ q61 :) :); have q63 := (Transfer.Prog.models_push _ (fun ρ =>
     Production) q2 _ z.p _ (fun i => q50 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q51 q52) :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Path ρ.2.toScenery) _ _ q63 :);
     (Transfer.discharge _ _ _ _ _ q64 q62 :) :); (Transfer.discharge _ _ (Playhouse.Adverts z) _ _ (@Transfer.Prog.rep_readType q49 _ _ q3 _ (@Transfer.Prog.models_push q49 (PUnit.{1}) _ q2 _ z.p _ q50
     (@Transfer.Prog.models_empty q49) q51)) q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 2) Production) q67 :)
   have q70 := Transfer.doneClose _ _ q69
   have q71 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q72 := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) q48 (fixed ℝ) q70 - 2 * Playhouse.fold z
   let q73 := q31 * q72
   let q74 := q40.bar
   let q75 := Q 700000000
   let q76 := Tropic.Op.sub q37 q30 q29
   let q77 := Tropic.Op.sub q37 q30 q32
   let q78 := Tropic.Op.neg q37 q29
   let q79 := Tropic.Step.zero q37
   let q80 := (Playhouse.fader z)⁻¹ ^ 10
   let q81 := Q 510000000
   let q82 := Ej 75
   let q83 := Tropic.Op.sub q37 q29 q34
   let q84 : (Hy ℝ) := hnatCast StageSize.rolls
   let q85 := Tropic.Op.sub q37 (q84 / 2) (Playhouse.widthTape z)
   let q86 := Tropic.Op.sub q37 (Playhouse.widthTape z) q84
   let q87 := (Playhouse.fader z)⁻¹ ^ 100
   let q88 := Q 500000000
   let q89 : (Tropic.Basis q37) := { base := 811, env := Tropic.fork q37 26 (Tropic.fork q37 12 (Tropic.fork q37 5 (Tropic.fork q37 2 (Tropic.fork q37 0 (fun h => q38) (Tropic.fork q37 1 (fun h => q46) fun h => q31)) (Tropic.fork q37 3
                                       (fun h => q32) (Tropic.fork q37 4 (fun h => q72) fun h => q73))) (Tropic.fork q37 8 (Tropic.fork q37 6 (fun h => q74) (Tropic.fork q37 7 (fun h => Playhouse.bar z ^ 2) fun h => Tropic.Step.cost q37
                                       (Scale.v StageSize.R))) (Tropic.fork q37 10 (Tropic.fork q37 9 (fun h => Scale.v StageSize.R) fun h => q41) (Tropic.fork q37 11 (fun h => Tropic.Step.cost q37 q41) fun h => q43)))) (Tropic.fork q37 19
                                       (Tropic.fork q37 15 (Tropic.fork q37 13 (fun h => Tropic.Step.cost q37 q43) (Tropic.fork q37 14 (fun h => q44) fun h => Tropic.Step.cost q37 q75)) (Tropic.fork q37 17 (Tropic.fork q37 16 (fun h => q75)
                                       fun h => q76) (Tropic.fork q37 18 (fun h => q29) fun h => q30))) (Tropic.fork q37 22 (Tropic.fork q37 20 (fun h => q77) (Tropic.fork q37 21 (fun h => Tropic.Op.sub q37 q29 q73) fun h => q78))
                                       (Tropic.fork q37 24 (Tropic.fork q37 23 (fun h => q79) fun h => Tropic.Op.sub q37 q30 q78) (Tropic.fork q37 25 (fun h => Playhouse.fader z) fun h => (Playhouse.fader z)⁻¹))))) (Tropic.fork q37 40
     (Tropic.fork q37 33 (Tropic.fork q37 29 (Tropic.fork q37 27 (fun h => q80) (Tropic.fork q37 28 (fun h => q81) fun h => q82)) (Tropic.fork q37 31 (Tropic.fork q37 30 (fun h => Tropic.Op.sub q37 (Playhouse.fader z) q82) fun h =>
     Tropic.Op.sub q37 (Ej 0) q82) (Tropic.fork q37 32 (fun h => Ej 0) fun h => Tropic.Op.sub q37 (Ej 0) q81))) (Tropic.fork q37 36 (Tropic.fork q37 34 (fun h => Tropic.Op.sub q37 q31 q46) (Tropic.fork q37 35 (fun h => 2 * Playhouse.fold z)
     fun h => Playhouse.fold z)) (Tropic.fork q37 38 (Tropic.fork q37 37 (fun h => Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
     Flyer.span ρ.1.2 ρ.2) q48 (fixed ℝ) q70) fun h => Tropic.Op.sub q37 (Playhouse.fold z) q80) (Tropic.fork q37 39 (fun h => q83) fun h => q34)))) (Tropic.fork q37 47 (Tropic.fork q37 43 (Tropic.fork q37 41 (fun h => q33)
     (Tropic.fork q37 42 (fun h => Playhouse.trim z) fun h => Playhouse.widthTape z)) (Tropic.fork q37 45 (Tropic.fork q37 44 (fun h => q84 / 2) fun h => q84) (Tropic.fork q37 46 (fun h => q85) fun h => q86))) (Tropic.fork q37 50
     (Tropic.fork q37 48 (fun h => Tropic.Op.sub q37 (Playhouse.trim z) q87) (Tropic.fork q37 49 (fun h => q87) fun h => q88)) (Tropic.fork q37 52 (Tropic.fork q37 51 (fun h => Tropic.Op.sub q37 q84 q88) fun h => Tropic.Op.sub q37
     (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) q48 (fixed ℝ) q70) (Playhouse.bar z ^ 2)) (Tropic.fork q37 53 (fun h =>
     Tropic.Op.sub q37 q74 (Scale.v StageSize.R)) fun h => Tropic.Op.sub q37 q44 q75))))) }
   have q90 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 3 q32 811 rfl rfl) _ (@Eq.refl (Obj.El (fixed ℝ)) q32) (Tropic.Step.cmp_z _ _ _ _ q45)
   let q91 := Tropic.Mag.join q37 (Tropic.Mag.join q37 (Tropic.Mag.join q37 q75 (Scale.v StageSize.R)) q41) q43
   have q92 := Tropic.Mag.ofUnit _ _ q91 _ (Tropic.Mag.negUnit _ _ _ q90)
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q37 _ _ _ (@Tropic.Mag.ofOne q37 _ _ (@Tropic.spot_intro q37 _ 0 q38 811 rfl rfl))) _ q92
   have q95 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q37 q89 17 q76 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 18 q29 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 19 q30 811 rfl rfl) (Tropic.Op.subRow q37 q30 q29)
   have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q77 _ (@Tropic.spot_intro q37 q89 20 q77 811 rfl rfl) q32 _ (Tropic.spot_intro q37 q89 3 q32 811 rfl rfl) q30 _
     (Tropic.spot_intro q37 q89 19 q30 811 rfl rfl) (@Tropic.Op.subRow q37 q30 q32))) _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 21 _ 811 rfl rfl) q73 _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q29 _
     (Tropic.spot_intro q37 q89 18 q29 811 rfl rfl) (@Tropic.Op.subRow q37 q29 q73))
   have q97 := Tropic.Lin.ofZero _ _ true q32 _ (Tropic.Lin.rzPlus _ _ _ q95 _ q96)
   let q99 := Tropic.Step.two q37
   have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q78 _ (@Tropic.spot_intro q37 q89 22 q78 811 rfl rfl) q29 _ (Tropic.spot_intro q37 q89 18 q29 811 rfl rfl) q79 _
     (@Tropic.spot_intro q37 q89 23 q79 811 rfl rfl) (@Tropic.Op.negRow q37 q29))) _ (@Tropic.Lin.rzNeg q37 q89 _ q95)
   have q102 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 21 _ 811 rfl rfl) q73 _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q29 _
     (Tropic.spot_intro q37 q89 18 q29 811 rfl rfl) (@Tropic.Op.subRow q37 q29 q73))) 2
   have q103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 24 _ 811 rfl rfl) q78 _ (@Tropic.spot_intro q37 q89 22 q78 811 rfl rfl) q30 _ (Tropic.spot_intro q37 q89 19 q30 811 rfl rfl)
     (@Tropic.Op.subRow q37 q30 q78)) _ q102
   have q104 := Tropic.Lin.ofZero _ _ true q76 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q103)
   have q105 := Tropic.Step.of_zero _ _ true (@Eq.refl (Obj.El (fixed ℝ)) q79)
   have q106 := Tropic.Lin.ofGood _ _ _ q76 _ _ _ (Tropic.spot_intro q37 q89 23 q79 811 rfl rfl) q105
   have q107 := Tropic.Lin.plus _ _ _ _ _ q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 23))) q106
   have q110 := fun (q108 : Tropic.Good q37 false false q32) => Tropic.Step.cmp_z _ _ _ _ q45 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q37 q31 q32 1 (@Eq.refl (Obj.El (fixed ℝ)) q32)) q108)
   have q116 := Tropic.spot_intro q37 q89 21 (Tropic.Op.sub q37 q29 q73) 811 rfl rfl
   have q117 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q37 q29 q73) e)
   have q118 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 21)) (Tropic.Lin.ofGood _ _ _ q76 _ _ _ q116 q117) 2
   have q127 := fun (q125 : ¬Tropic.Good q37 true false q31) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q40.n) 0) (¬Tropic.Good q37 true true q31) (Tropic.Op.ltNot q37 q79 q31) (@And.left _ _ (@Settings.on_n q40))
     (Tropic.Step.sign_cover _ _ q125)
   have q129 := Tropic.spot_intro q37 q89 35 (2 * Playhouse.fold z) 811 rfl rfl
   have q130 := Tropic.spot_intro q37 q89 36 (Playhouse.fold z) 811 rfl rfl
   have q131 := Tropic.Op.scaleMul q37 2 (Playhouse.fold z) (2 * Playhouse.fold z) 1 2 rfl (Tropic.Op.castRow q37 2)
   have q132 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q129 _ _ q130 _ _ q131)
   have q133 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q37 q89 q72 _ (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ q129 _ _ (@Tropic.spot_intro q37 q89 37 _ 811 rfl rfl) (@Tropic.Op.subRow q37 _ _)) _ (@Tropic.Lin.rzTimes q37 q89 _
     (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 38 _ 811 rfl rfl) q80 _ (@Tropic.spot_intro q37 q89 27 q80 811 rfl rfl) _ _ q130 (@Tropic.Op.subRow q37 _ q80)) 2)
   have q134 := Tropic.Lin.ofZero _ _ true q72 _ (Tropic.Lin.rzPlus _ _ _ q132 _ q133)
   have q135 := Tropic.Lin.ofGood _ _ true q72 false _ _ (@Tropic.spot_intro q37 q89 37 _ 811 rfl rfl) (@And.left _ _ (@nominal z f h p))
   have q136 := Tropic.Lin.plus _ _ _ _ _ q134 (Tropic.Pack.spot (Nat.pow 811 37)) q135
   have q138 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl)
   have q139 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q138) 11
   have q143 := Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.negUnit _ _ _ q90)
   have q146 := Tropic.spot_intro q37 q89 25 (Playhouse.fader z) 811 rfl rfl
   have q147 := Tropic.spot_intro q37 q89 26 ((Playhouse.fader z)⁻¹) 811 rfl rfl
   have q149 := Tropic.Lin.ofZero _ _ true q82 _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 30 _ 811 rfl rfl) q82 _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) _ _ q146
     (@Tropic.Op.subRow q37 _ q82)))
   have q150 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q37 _ q82) (@And.left _ _ (@Playhouse.weather z qi1)))
   have q151 := Tropic.Lin.ofGood _ _ _ q82 _ _ _ (@Tropic.spot_intro q37 q89 30 _ 811 rfl rfl) q150
   have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 31 _ 811 rfl rfl) q82 _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) _ _ (@Tropic.spot_intro q37 q89 32 _ 811 rfl rfl)
     (@Tropic.Op.subRow q37 _ q82)) _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 33 _ 811 rfl rfl) q81 _ (Tropic.spot_intro q37 q89 28 q81 811 rfl rfl) _ _
     (@Tropic.spot_intro q37 q89 32 _ 811 rfl rfl) (@Tropic.Op.subRow q37 _ q81)))
   have q157 := Tropic.spot_intro q37 q89 31 (Tropic.Op.sub q37 (Ej 0) q82) 811 rfl rfl
   have q158 := @Iff.mp _ (Tropic.Good q37 true true (Tropic.Op.sub q37 (Ej 0) q82)) (Tropic.Op.leSub q37 (Ej 0) q82) (@And.left _ _ (@Ej_trigger _))
   have q159 := @Iff.mp _ (Tropic.Good q37 false false (Tropic.Op.sub q37 (Ej 0) q81)) (Tropic.Op.eqSub q37 (Ej 0) q81) (And.left (And.right (Ej_trigger 50)))
   have q160 := Tropic.Lin.ofGood _ _ _ q81 _ _ _ (@Tropic.spot_intro q37 q89 33 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ false q159)
   have q161 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 31))) (Tropic.Lin.ofGood _ _ _ q81 _ _ _ q157 q158) (Tropic.Pack.spot (Nat.pow 811 33)) q160
   have q163 := fun (q153 : ¬Tropic.Promo q37 true q81 q82) => have q155 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q153 :); have q156 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q81 _ q154) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 29))) q155 :);
     (Tropic.Lin.finish q37 q89 true q81 true (Tropic.Pack.spot (Nat.pow 811 28)) (Tropic.spot_intro q37 q89 28 q81 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 811 31)) (Tropic.Pack.spot (Nat.pow 811 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 32)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 33)) (Tropic.Pack.spot
        (Nat.pow 811 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 32)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 31))) (Tropic.Pack.spot
        (Nat.pow 811 33)))) (Tropic.Lin.plus _ _ _ _ _ q156 _ q161) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q37 q79 q81) (@And.left _ _ (@Q_large _))) :)
   have q164 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q163)
   have q166 := fun (q148 : ¬Tropic.Promo q37 true q82 (Playhouse.fader z)) => have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 25))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q146 q148) (Tropic.Pack.spot
     (Nat.pow 811 30)) q151 :); (Tropic.Lin.finish q37 q89 true q82 true (Tropic.Pack.spot (Nat.pow 811 29)) (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 811 30)) (Tropic.Pack.spot (Nat.pow 811 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 25)))
                                   (Tropic.Pack.spot (Nat.pow 811 30)))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q152) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) q164 :)
   have q167 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q166)
   have q168 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
   have q169 := @Iff.mp _ (¬Tropic.Cmp q37 (Ej 55) q82 q38) (@Iff.refl _) q168
   have q170 := Tropic.Step.cmp_link _ q99 _ _ q167 (Tropic.Step.cmp_z _ _ _ _ q169)
   have q171 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q146 _ _ q147 rfl q170)
   have q172 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q75 _ q171) 10
   have q175 := fun (q173 : Tropic.Good q37 false false (Playhouse.fader z)⁻¹) => Tropic.Step.cmp_link _ q99 _ _ q167 (Tropic.Step.cmp_z _ _ _ _ q169) (@Iff.mp _ _ (@Tropic.Step.inv_good q37 _ _ rfl _ _) q173)
   have q176 := Tropic.Mag.ofPow _ _ _ _ q147 _ _ (Tropic.spot_intro q37 q89 27 q80 811 rfl rfl) _ rfl q175
   have q177 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 510000000 rfl
   have q178 := @Iff.mp _ (¬Tropic.Cmp q37 q88 q81 q38) (@Iff.refl _) (Q_gap q177)
   have q179 := Tropic.Mag.strong _ _ q75 _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 28 q81 811 rfl rfl) q178 q42
   have q180 := Tropic.Mag.ofUnit _ _ q75 _ q176
   have q181 := Tropic.Mag.times _ _ _ _ q179 10
   have q182 := Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.plus _ _ _ _ q180 _ q181)
   have q189 := Tropic.Lin.ofZero _ _ true q46 _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 34 _ 811 rfl rfl) q46 _ (Tropic.spot_intro q37 q89 1 q46 811 rfl rfl) q31 _
     (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) (@Tropic.Op.subRow q37 q31 q46)))
   have q191 := @Iff.mp _ (Tropic.Good q37 false false (Tropic.Op.sub q37 q31 q46)) (Tropic.Op.eqSub q37 q31 q46) (@And.left _ _ (@And.right _ _ (@Playhouse.facts z)))
   have q192 := Tropic.Lin.ofGood _ _ _ q46 _ _ _ (@Tropic.spot_intro q37 q89 34 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ false q191)
   have q195 := fun (q188 : ¬Tropic.Cmp q37 q99 q46 q31) => have q190 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) q188 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 2))) q190 (Tropic.Pack.spot (Nat.pow 811 34)) q192 :); (Tropic.Lin.finish q37 q89 true q46 true (Tropic.Pack.spot (Nat.pow 811 1)) (Tropic.spot_intro q37 q89 1 q46 811 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 34)) (Tropic.Pack.spot (Nat.pow 811 1))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 811 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 2))) (Tropic.Pack.spot
                                                                                              (Nat.pow 811 34)))) (Tropic.Lin.plus _ _ _ _ _ q189 _ q193) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q37 q79 q46)
     (@And.left _ _ (@Q_large _))) :)
   have q196 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
   have q197 := @Iff.mp _ (¬Tropic.Cmp q37 q75 q46 q38) (@Iff.refl _) (Q_gap q196)
   have q198 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 1 q46 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) (Classical.byContradiction q195) (Tropic.Step.cmp_z _ _ _ _ q197) (Tropic.Mag.twoMark q37 q75)
   have q199 := Tropic.Mag.plus _ _ _ _ q198 _ (@Tropic.Mag.times q37 q89 q75 _ (@Tropic.Mag.weak q37 q89 q75 q99 q82 _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) _ _ q146 q167 (Tropic.Step.cmp_z _ _ _ _ q169)
     (Tropic.Mag.twoMark q37 q75)) 10)
   have q202 := Tropic.checked q37 q89 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 811 0)) 11) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 2)) (Tropic.Pack.spot (Nat.pow 811 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 811 25)) (Tropic.Pack.spot (Nat.pow 811 26)))) 10) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 26)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 27))))
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 0)))) 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 28)))) 10) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 3)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 811 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 4))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 25)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 29)))) 10)))))) 811 rfl rfl
   have q207 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather z qi1)))
   have q208 := @Iff.mp _ (Tropic.Good q37 false false (Tropic.Op.sub q37 (Playhouse.fold z) q80)) (Tropic.Op.eqSub q37 (Playhouse.fold z) q80) q207
   have q209 := Tropic.Lin.ofGood _ _ _ q72 _ _ _ (@Tropic.spot_intro q37 q89 38 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ true q208)
   have q210 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 38))) q209 2
   have q216 := fun (q98 : Tropic.Cmp q37 q99 q32 q76) => have q111 := (Tropic.Op.maxComp q37 q29 q78 (Tropic.Step.cmp_link _ _ _ _ q98 q110) :); have q112 := (Tropic.Step.of_zero _ (Tropic.Op.sub q37 q30 q78) true q111 :);
     have q113 := (Tropic.Lin.ofGood _ _ _ q76 _ _ _ (@Tropic.spot_intro q37 q89 24 _ 811 rfl rfl) q112 :); have q122 := (fun (q120 : Tropic.Good q37 true true q76) => have q121 := (Tropic.Step.sign_zero _ q76
     (Tropic.Op.maxX q37 q29 q78) q120 :); (Tropic.Step.cmp_link _ _ _ _ q98 q110 q121 :) :); have q124 := (fun (q100 : ¬Tropic.Promo q37 false q76 q73) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q100 :); have q115 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 5)) q114 2 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 24))) q113 _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q118) :); (Tropic.Lin.finish q37 q89 true q76 true (Tropic.Pack.spot (Nat.pow 811 17)) (Tropic.spot_intro q37 q89 17 q76 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 22)) (Tropic.Pack.spot (Nat.pow 811 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 23)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 17)) (Tropic.Pack.spot (Nat.pow 811 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 24)) (Tropic.Pack.spot (Nat.pow 811 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 19)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 811 21)) (Tropic.Pack.spot (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 18))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 23)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 5)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 21)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q107 _ q119) 0
     (@Tropic.checked q37 q89 _ 811 rfl rfl) q122 :) :); have q140 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124) :); have q141 := (Tropic.Step.cmp_link _ q99 _ _ q140 (Tropic.Step.cmp_link _ _ _ _ q98 q110) :);
     have q142 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) rfl q141 :);
     have q144 := (Tropic.Mag.ofUnit _ _ q75 _ q142 :); have q145 := (Tropic.Mag.plus _ _ _ _ q139 _ (Tropic.Mag.plus _ _ _ _ q143 _ q144) :); have q183 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q37 q89 q75 _
     (@Tropic.Mag.weak q37 q89 q75 q99 q81 _ (Tropic.spot_intro q37 q89 28 q81 811 rfl rfl) q82 _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) (@Tropic.Step.promo_cmp q37 q81 q82 _ (Classical.byContradiction q163))
     (@Tropic.Step.cmp_z q37 q88 q81 q38 q178) (@Tropic.Mag.twoMark q37 q75)) 10) _ (@Tropic.Mag.plus q37 q89 q75 _ (@Tropic.Mag.weak q37 q89 q75 q99 q32 _ (Tropic.spot_intro q37 q89 3 q32 811 rfl rfl) q76 _
     (Tropic.spot_intro q37 q89 17 q76 811 rfl rfl) q98 q110 (@Tropic.Mag.twoMark q37 q75)) _ (@Tropic.Mag.weak q37 q89 q75 q99 q76 _ (Tropic.spot_intro q37 q89 17 q76 811 rfl rfl) q73 _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q140
     (Tropic.Step.cmp_link _ _ _ _ q98 q110) (@Tropic.Mag.twoMark q37 q75))) :); have q186 := (fun (q184 : Tropic.Good q37 false false q72) => Tropic.Step.cmp_link _ q99 _ _ q140 (Tropic.Step.cmp_link _ _ _ _ q98 q110)
     (Tropic.Step.prod_right q37 q31 q72 q73 rfl q184) :); have q204 := (fun (q137 : Tropic.Cmp q37 q99 q72 q80) => have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _
     (Tropic.spot_intro q37 q89 27 q80 811 rfl rfl) q137 q186 (Tropic.Mag.twoMark q37 q75) :); have q200 := (Tropic.Mag.plus _ _ _ _ q183 _ (Tropic.Mag.plus _ _ _ _ q187 _ q199) :); have q201 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q145 _ q182) _ q200 :); have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 1 q46 811 rfl rfl) q197 q42 _ q201 q202 :);
     (Tropic.Mag.finish _ _ q203 :) :); have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 27 q80 811 rfl rfl) q204 :); have q206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 27))) q205 2 :); have q211 := (Tropic.Lin.plus _ _ _ _ _ q136 _ (Tropic.Lin.plus _ _ _ _ _ q206 _ q210) :); have q213 := (fun (q128 : ¬Tropic.Good q37 true false q72) => Tropic.Lin.finish q37 q89 true q72 false
     (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 35)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 36)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.Pack.spot (Nat.pow 811 35))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 37)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 38)) (Tropic.Pack.spot (Nat.pow 811 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 36)))) 2)))
     (Tropic.Pack.spot (Nat.pow 811 37))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 27))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 38))) 2))) q211 0
     (@Tropic.checked q37 q89 _ 811 rfl rfl) q128 :); have q214 := (Tropic.Step.prod_sign q37 q31 q72 q73 rfl false false (Classical.byContradiction q127) (Classical.byContradiction q213) :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q124) q214 :)
   have q217 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 17 q76 811 rfl rfl) q216
   have q218 := Tropic.Lin.plus _ _ _ _ _ q97 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 17))) q217
   have q222 := Tropic.Mag.ofPow _ _ _ _ q147 _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) _ rfl q175
   have q223 := Tropic.Mag.strong _ _ (Ej 55) _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42
   have q224 := Tropic.Mag.ofUnit _ _ (Ej 55) _ q222
   have q225 := Tropic.Mag.times _ _ _ _ q223 99
   have q226 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q37 q89 _ _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.ofUnit q37 q89 _ _ q138) 101) _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.ofUnit q37 q89 _ _ q171) 100)) _
     (Tropic.Mag.plus _ _ _ _ q224 _ q225)
   have q227 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
   have q228 := @Iff.mp _ (¬Tropic.Cmp q37 (Q 400000000) q88 q38) (@Iff.refl _) (Q_gap q227)
   have q229 := Tropic.Mag.strong _ _ (Ej 55) _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) q228 q42
   have q230 := Tropic.Mag.plus _ _ _ _ q229 _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.weak q37 q89 _ q99 q82 _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) _ _ q146 q167 (Tropic.Step.cmp_z _ _ _ _ q169)
     (@Tropic.Mag.twoMark q37 _)) 100)
   have q232 := Tropic.Lin.ofZero _ _ true q88 _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 51 _ 811 rfl rfl) q88 _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) q84 _
     (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) (@Tropic.Op.subRow q37 q84 q88)))
   have q234 := Tropic.spot_intro q37 q89 51 (Tropic.Op.sub q37 q84 q88) 811 rfl rfl
   have q235 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q37 q84 q88) (@QN_cast _))
   have q238 := fun (q231 : ¬Tropic.Cmp q37 q99 q88 q84) => have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) q231 :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 45))) q233 (Tropic.Pack.spot (Nat.pow 811 51)) (Tropic.Lin.ofGood _ _ _ q88 _ _ _ q234 q235) :);
     (Tropic.Lin.finish q37 q89 true q88 true (Tropic.Pack.spot (Nat.pow 811 50)) (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 51))
        (Tropic.Pack.spot (Nat.pow 811 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 45))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.spot (Nat.pow 811 51))))
        (Tropic.Lin.plus _ _ _ _ _ q232 _ q236) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q37 q79 q88) (@And.left _ _ (@Q_large _))) :)
   have q239 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) (Classical.byContradiction q238) (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Mag.twoMark q37 (Ej 55))
   have q241 := Tropic.spot_intro q37 q89 42 (Playhouse.trim z) 811 rfl rfl
   have q242 := Tropic.spot_intro q37 q89 43 (Playhouse.widthTape z) 811 rfl rfl
   have q243 := Tropic.Op.subRow q37 (Playhouse.widthTape z) (Playhouse.trim z)
   have q244 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) _ _ q241 _ _ q242 q243
   have q245 := Tropic.spot_intro q37 q89 44 (q84 / 2) 811 rfl rfl
   have q246 := Tropic.Op.flipMul q37 q84 (Tropic.Op.inv q37 2) (q84 / 2) (Tropic.Op.divRow q37 q84 2)
   have q247 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q37 2)
   have q248 := Tropic.Lin.rscale _ _ _ _ q245 _ _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q246 q247)
   have q249 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q37 q89 _ (@Tropic.Lin.radd q37 q89 q85 _ (@Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) _ _ q242 _ _ q245 (@Tropic.Op.subRow q37 _ _)) 2) _ (@Tropic.Lin.rzPlus q37 q89 _
     (@Tropic.Lin.radd q37 q89 q86 _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q84 _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _ q242 (@Tropic.Op.subRow q37 _ q84)) _ (@Tropic.Lin.radd q37 q89 _ _
     (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl) q87 _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) _ _ q241 (@Tropic.Op.subRow q37 _ q87)))
   have q250 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q244 _ q248) _ q249
   have q253 := Tropic.Op.leSub q37 (q84 / 2) (Playhouse.widthTape z)
   have q254 := @Iff.mp _ (Tropic.Good q37 true true q85) q253 (@And.left _ _ (@Playhouse.tape z qi1))
   have q255 := Tropic.Lin.ofGood _ _ _ q86 _ _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) q254
   have q256 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 46))) q255 2
   have q259 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q85 _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) _ _ q242 _ _ q245 (@Tropic.Op.subRow q37 _ _))) 2
   have q260 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ q248) _ q259
   have q261 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q86 _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q84 _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _ q242
     (@Tropic.Op.subRow q37 _ q84))) 2
   have q262 := Tropic.Lin.rzPlus _ _ _ q261 _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ q234 q88 _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) q84 _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl)
     (@Tropic.Op.subRow q37 q84 q88)))
   have q263 := Tropic.Lin.ofZero _ _ true q88 _ (Tropic.Lin.rzPlus _ _ _ q260 _ q262)
   have q265 := Tropic.Mag.strong _ _ (Ej 55) _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q42
   have q266 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q37 q89 _ _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.ofUnit q37 q89 _ _ q138) 101) _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.ofUnit q37 q89 _ _ q171) 100)) _
     (Tropic.Mag.plus _ _ _ _ q224 _ q265)
   have q269 := @Iff.mp _ (Tropic.Good q37 true true q86) (Tropic.Op.leSub q37 (Playhouse.widthTape z) q84) (@And.right _ _ (@Playhouse.tape z qi1))
   have q270 := Tropic.Lin.ofGood _ _ _ q85 _ _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q269
   have q272 := And.right (@And.right _ _ (@And.right _ _ (@Playhouse.weather z qi1)))
   have q273 := @Iff.mp _ (Tropic.Good q37 false false (Tropic.Op.sub q37 (Playhouse.trim z) q87)) (Tropic.Op.eqSub q37 (Playhouse.trim z) q87) (And.left q272)
   have q274 := Tropic.Lin.ofGood _ _ _ q85 _ _ _ (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ true q273)
   have q312 := fun (q252 : Tropic.Good q37 false false q33) => have q277 := (Tropic.Lin.ofGood _ _ _ q85 _ _ _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) (Tropic.Step.of_zero q37 q33 true q252) :);
     have q278 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q37 q89 _ q85 _ q250) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))) q277 :); have q288 := (fun (q264 : Tropic.Cmp q37 q99 q88 q85) =>
     have q267 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) q264 (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Mag.twoMark q37 (Ej 55)) :); have q281 := (fun
     (q279 : Tropic.Good q37 true false q85) => Tropic.Step.cmp_link _ _ _ _ q264 (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Step.sign_zero _ _ q279 q254) :); have q283 := (fun (q268 : ¬Tropic.Cmp q37 q99 q85 q87) =>
     have q271 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q268 :); have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) q271 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 48))) q274 :); have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 47))) q270 _ q275 :); (Tropic.Lin.finish q37 q89 true q85 false (Tropic.Pack.spot (Nat.pow 811 46))
     (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 41)) (Tropic.Pack.spot (Nat.pow 811 42)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 46)) (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 44)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 48))
     (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 42))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 47)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48)))))) (Tropic.Lin.plus _ _ _ _ _ q278 _ q276) 1 (@Tropic.checked q37 q89 _ 811 rfl rfl) q281 :) :);
     have q284 := (Tropic.Step.cmp_link _ _ _ _ q264 (Tropic.Step.cmp_z _ _ _ _ q228) :); have q285 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl)
     (Classical.byContradiction q283) q284 (Tropic.Mag.twoMark q37 (Ej 55)) :); have q286 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q37 q89 _ _ q225 _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.weak q37 q89 _ q99 q82 _
     (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) _ _ q146 q167 (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.twoMark q37 (Ej 55))) 100)) _ (Tropic.Mag.plus _ _ _ _ q267 _ q285) :); have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42 _ (Tropic.Mag.plus _ _ _ _ q266 _ q286) (@Tropic.checked q37 q89 _ 811 rfl rfl) :); (Tropic.Mag.finish _ _ q287 :) :);
     have q289 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) q288 :); have q290 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 46)) q289 2 :); have q296 := (fun
     (q258 : ¬Tropic.Cmp q37 q99 q88 q86) => have q291 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q258 :); have q292 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 47)) q291 2 :);
     have q293 := (Tropic.Lin.plus _ _ _ _ _ q292 (Tropic.Pack.spot (Nat.pow 811 51)) (Tropic.Lin.ofGood _ _ _ q88 _ _ _ q234 q235) :); have q294 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q263 _ q290) _ q293 :);
     (Tropic.Lin.finish q37 q89 true q88 true (Tropic.Pack.spot (Nat.pow 811 50)) (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 46)) (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 44))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 51)) (Tropic.Pack.spot
     (Nat.pow 811 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 45))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 46)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 47)) 2) (Tropic.Pack.spot
     (Nat.pow 811 51)))) q294 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q37 q79 q88) (@And.left _ _ (@Q_large _))) :) :); have q297 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Classical.byContradiction q296) (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Mag.twoMark q37 (Ej 55)) :);
     have q298 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q296) (Tropic.Step.cmp_z _ _ _ _ q228) :); have q302 := (fun (q257 : Tropic.Cmp q37 q99 q86 q87) => have q299 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q257 q298 (Tropic.Mag.twoMark q37 (Ej 55)) :); have q300 := (Tropic.Mag.plus _ _ _ _ q230 _ (Tropic.Mag.plus _ _ _ _ q297 _ q299) :);
     have q301 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42 _ (Tropic.Mag.plus _ _ _ _ q226 _ q300) (@Tropic.checked q37 q89 _ 811 rfl rfl) :);
     (Tropic.Mag.finish _ _ q301 :) :); have q303 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q302 :); have q304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 49))) q303 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48))) (@Tropic.Lin.ofGood q37 q89 _ q86 _ _ _ (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ true q273)) :);
     have q305 := (Tropic.Lin.ofGood _ _ _ q86 _ _ _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) (Tropic.Step.of_zero q37 q33 true q252) :); have q306 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q86 _ q250)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))) q305 :); have q307 := (Tropic.Lin.plus _ _ _ _ _ q306 _ (Tropic.Lin.plus _ _ _ _ _ q256 _ q304) :); have q310 := (fun (q308 : Tropic.Good q37 true false q86) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q296) (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Step.sign_zero _ _ q308 q269) :);
     (Tropic.Lin.finish q37 q89 true q86 false (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 811 41)) (Tropic.Pack.spot (Nat.pow 811 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 46)) (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 811 44)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 48)) (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 42))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 46))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48)))))) q307 0
        (@Tropic.checked q37 q89 _ 811 rfl rfl) q310 :)
   have q313 := Tropic.Step.prod_nz q37 q31 q33 q34 rfl (Tropic.Step.cmp_z _ _ _ _ q45) q312
   have q314 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 40 q34 811 rfl rfl) rfl q313
   let q315 := Tropic.Mag.join q37 (Q 400000000) (Scale.v StageSize.R)
   have q316 := Tropic.Mag.ofUnit _ _ q315 _ (Tropic.Mag.negUnit _ _ _ q314)
   have q318 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q83 _ (@Tropic.spot_intro q37 q89 39 q83 811 rfl rfl) q34 _ (Tropic.spot_intro q37 q89 40 q34 811 rfl rfl) q29 _
     (Tropic.spot_intro q37 q89 18 q29 811 rfl rfl) (@Tropic.Op.subRow q37 q29 q34))) _ (@Tropic.Lin.radd q37 q89 _ _ q116 q73 _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q29 _ (Tropic.spot_intro q37 q89 18 q29 811 rfl rfl)
     (@Tropic.Op.subRow q37 q29 q73))
   have q324 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q37 q29 q73) e)
   have q371 := fun (q327 : ¬Tropic.Good q37 true false q33) => have q333 := (Tropic.Lin.ofGood _ _ true q85 true _ _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) (Tropic.Step.sign_cover _ _ q327) :);
     have q334 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q37 q89 _ q85 _ q250) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))) q333 :); have q347 := (fun (q330 : Tropic.Cmp q37 q99 q88 q85) =>
     have q331 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) q330 (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Mag.twoMark q37 (Ej 55)) :); have q340 := (fun
     (q338 : Tropic.Good q37 true false q85) => Tropic.Step.cmp_link _ _ _ _ q330 (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Step.sign_zero _ _ q338 q254) :); have q342 := (fun (q332 : ¬Tropic.Cmp q37 q99 q85 q87) =>
     have q335 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q332 :); have q336 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) q335 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 48))) q274 :); have q337 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 47))) q270 _ q336 :); (Tropic.Lin.finish q37 q89 true q85 false (Tropic.Pack.spot (Nat.pow 811 46))
     (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 41)) (Tropic.Pack.spot (Nat.pow 811 42)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 46)) (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 44)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 48))
     (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 42))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 47)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48)))))) (Tropic.Lin.plus _ _ _ _ _ q334 _ q337) 1 (@Tropic.checked q37 q89 _ 811 rfl rfl) q340 :) :);
     have q343 := (Tropic.Step.cmp_link _ _ _ _ q330 (Tropic.Step.cmp_z _ _ _ _ q228) :); have q344 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl)
     (Classical.byContradiction q342) q343 (Tropic.Mag.twoMark q37 (Ej 55)) :); have q345 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q37 q89 _ _ q225 _ (@Tropic.Mag.times q37 q89 _ _ (@Tropic.Mag.weak q37 q89 _ q99 q82 _
     (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) _ _ q146 q167 (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.twoMark q37 (Ej 55))) 100)) _ (Tropic.Mag.plus _ _ _ _ q331 _ q344) :); have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42 _ (Tropic.Mag.plus _ _ _ _ q266 _ q345) (@Tropic.checked q37 q89 _ 811 rfl rfl) :); (Tropic.Mag.finish _ _ q346 :) :);
     have q348 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q37 q89 46 q85 811 rfl rfl) q347 :); have q349 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 46)) q348 2 :); have q355 := (fun
     (q329 : ¬Tropic.Cmp q37 q99 q88 q86) => have q350 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q329 :); have q351 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 47)) q350 2 :);
     have q352 := (Tropic.Lin.plus _ _ _ _ _ q351 (Tropic.Pack.spot (Nat.pow 811 51)) (Tropic.Lin.ofGood _ _ _ q88 _ _ _ q234 q235) :); have q353 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q263 _ q349) _ q352 :);
     (Tropic.Lin.finish q37 q89 true q88 true (Tropic.Pack.spot (Nat.pow 811 50)) (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 46)) (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 44))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 51)) (Tropic.Pack.spot
     (Nat.pow 811 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 45))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 46)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 47)) 2) (Tropic.Pack.spot
     (Nat.pow 811 51)))) q353 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q37 q79 q88) (@And.left _ _ (@Q_large _))) :) :); have q356 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Classical.byContradiction q355) (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Mag.twoMark q37 (Ej 55)) :);
     have q357 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q355) (Tropic.Step.cmp_z _ _ _ _ q228) :); have q361 := (fun (q328 : Tropic.Cmp q37 q99 q86 q87) => have q358 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q328 q357 (Tropic.Mag.twoMark q37 (Ej 55)) :); have q359 := (Tropic.Mag.plus _ _ _ _ q230 _ (Tropic.Mag.plus _ _ _ _ q356 _ q358) :);
     have q360 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42 _ (Tropic.Mag.plus _ _ _ _ q226 _ q359) (@Tropic.checked q37 q89 _ 811 rfl rfl) :);
     (Tropic.Mag.finish _ _ q360 :) :); have q362 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q361 :); have q363 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 49))) q362 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48))) (@Tropic.Lin.ofGood q37 q89 _ q86 _ _ _ (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ true q273)) :);
     have q364 := (Tropic.Lin.ofGood _ _ true q86 true _ _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) (Tropic.Step.sign_cover _ _ q327) :); have q365 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q86 _ q250)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))) q364 :); have q366 := (Tropic.Lin.plus _ _ _ _ _ q365 _ (Tropic.Lin.plus _ _ _ _ _ q256 _ q363) :); have q369 := (fun (q367 : Tropic.Good q37 true false q86) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q355) (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Step.sign_zero _ _ q367 q269) :);
     (Tropic.Lin.finish q37 q89 true q86 false (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 811 41)) (Tropic.Pack.spot (Nat.pow 811 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 46)) (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 811 44)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 48)) (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 42))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))))
        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 46))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48)))))) q366 0
        (@Tropic.checked q37 q89 _ 811 rfl rfl) q369 :)
   have q372 := Tropic.Step.prod_sign q37 q31 q33 q34 rfl false false (Classical.byContradiction q127) (Classical.byContradiction q371)
   have q374 := fun (q326 : Tropic.Good q37 true true q34) => Tropic.Step.prod_nz q37 q31 q33 q34 rfl (Tropic.Step.cmp_z _ _ _ _ q45) q312 (Tropic.Step.sign_zero _ _ q372 q326)
   have q381 := Tropic.spot_intro q37 q89 7 (Playhouse.bar z ^ 2 :) 811 rfl rfl
   have q382 := @Iff.mp _ (¬Tropic.Cmp q37 (Scale.v q40.u) q74 q38) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q40))
   have q383 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q37 q89 6 q74 811 rfl rfl) _ _ q381 _ rfl (Tropic.Step.cmp_z _ _ _ _ q382)
   have q384 := Tropic.spot_intro q37 q89 8 (Tropic.Step.cost q37 (Scale.v StageSize.R)) 811 rfl rfl
   have q385 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q37 q315)
   have q386 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q384 q385) 2
   have q387 := Tropic.spot_intro q37 q89 9 (Scale.v StageSize.R) 811 rfl rfl
   have q389 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q37 q74 _) (@And.left _ _ (@Playhouse.facts z)))
   have q390 := Tropic.Lin.ofGood _ _ _ q74 _ _ _ (@Tropic.spot_intro q37 q89 53 _ 811 rfl rfl) q389
   have q393 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q40)))
   have q394 := @Iff.mp (0 < q74) (¬Tropic.Good q37 true true q74) (Tropic.Op.ltNot q37 q79 q74) q393
   have q396 := fun (q388 : ¬Tropic.Promo q37 true q74 (Scale.v StageSize.R)) => have q391 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q387 q388) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 53))) q390 :); have q392 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q37 q89 _ q74 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 53 _ 811 rfl rfl) _ _ q387 q74 _
     (Tropic.spot_intro q37 q89 6 q74 811 rfl rfl) (@Tropic.Op.subRow q37 q74 _))) _ q391 :); (Tropic.Lin.finish q37 q89 true q74 true (Tropic.Pack.spot (Nat.pow 811 6)) (Tropic.spot_intro q37 q89 6 q74 811 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 53)) (Tropic.Pack.spot (Nat.pow 811 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 811 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 811 53))))) q392 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) q394 :)
   have q397 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q396)
   have q398 := Tropic.Step.cmp_link _ q99 _ _ q397 (Tropic.Step.cmp_z _ _ _ _ q382)
   have q399 := Tropic.Mag.weak _ _ _ q99 _ _ q387 _ _ q384 (Tropic.Step.cost_lb q37 (Scale.v StageSize.R)) q398 (Tropic.Mag.twoMark q37 q315)
   have q400 := Tropic.Mag.plus _ _ _ _ q386 _ (Tropic.Mag.times _ _ _ _ q399 2)
   have q401 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q315 _ q383) _ q400
   have q403 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q86 _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q84 _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _ q242
     (@Tropic.Op.subRow q37 _ q84))) _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl) q87 _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) _ _ q241 (@Tropic.Op.subRow q37 _ q87))
   have q404 := Tropic.Lin.ofZero _ _ true q84 _ (Tropic.Lin.rzPlus _ _ _ q244 _ q403)
   have q407 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) (Classical.byContradiction q238) (Tropic.Step.cmp_z _ _ _ _ q228) (Tropic.Mag.twoMark q37 q315)
   have q408 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238) (Tropic.Step.cmp_z _ _ _ _ q228)
   have q411 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q129 _ _ q130 _ _ q131) _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 q72 _ (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ q129 _ _
     (@Tropic.spot_intro q37 q89 37 _ 811 rfl rfl) (@Tropic.Op.subRow q37 _ _)))
   have q412 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q37 q89 _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 38 _ 811 rfl rfl) q80 _ (Tropic.spot_intro q37 q89 27 q80 811 rfl rfl) _ _ q130
     (@Tropic.Op.subRow q37 _ q80))) 2
   have q413 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 52 _ 811 rfl rfl) _ _ q381 _ _ (@Tropic.spot_intro q37 q89 37 _ 811 rfl rfl) (@Tropic.Op.subRow q37 _ _)) _ q412
   have q414 := Tropic.Lin.ofZero _ _ true q72 _ (Tropic.Lin.rzPlus _ _ _ q411 _ q413)
   have q416 := Tropic.spot_intro q37 q89 52 (Tropic.Op.sub q37 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) q48
     (fixed ℝ) q70) (Playhouse.bar z ^ 2) :) 811 rfl rfl
   have q417 := @Iff.mp (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) q48 (fixed ℝ) q70 ≤ Playhouse.master z)
     (Tropic.Good q37 true true (Tropic.Op.sub q37 (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Path ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.span ρ.1.2 ρ.2) q48 (fixed ℝ) q70)
     (Playhouse.bar z ^ 2)) :) (@Tropic.Op.leSub q37 _ _) (@And.right _ _ (@nominal z f h p))
   have q418 := Tropic.Step.pow_even q37 ((Playhouse.fader z)⁻¹) q80 5 rfl
   have q419 := Tropic.Lin.ofGood _ _ true q72 false _ _ (Tropic.spot_intro q37 q89 27 q80 811 rfl rfl) q418
   have q420 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 27)) q419 2
   have q421 := Tropic.spot_intro q37 q89 38 (Tropic.Op.sub q37 (Playhouse.fold z) q80) 811 rfl rfl
   have q422 := Tropic.Lin.ofGood _ _ _ q72 _ _ _ q421 (Tropic.Step.of_zero _ _ false q208)
   have q423 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 38)) q422 2
   have q424 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 52))) (Tropic.Lin.ofGood _ _ _ q72 _ _ _ q416 q417) _ (Tropic.Lin.plus _ _ _ _ _ q420 _ q423)
   have q428 := fun (q427 : Tropic.Promo q37 false q83 q34) => Tropic.Step.promo_sign _ _ _ _ q427 q372
   have q429 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q37 q89 40 q34 811 rfl rfl) q428
   have q430 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q37 q89 _ q83 _ q318) (Tropic.Pack.spot (Nat.pow 811 40)) q429
   have q447 := @Iff.mp _ (¬Tropic.Cmp q37 (Scale.v StageSize.R) q41 q38) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q40))
   have q448 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q37 q315)
   have q449 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 10 q41 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q447) q448
   have q450 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 10 q41 811 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q40))) q42 _ q449
     (@Tropic.checked q37 q89 _ 811 rfl rfl)
   have q459 := fun (q456 : Tropic.Cmp q37 q99 q84 q87) => have q457 := (Tropic.Mag.plus _ _ _ _ q226 _ (@Tropic.Mag.plus q37 q89 _ _ q230 _ (@Tropic.Mag.plus q37 q89 _ _ q239 _ (@Tropic.Mag.weak q37 q89 _ q99 q84 _
     (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) q87 _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q456 q408 (Tropic.Mag.twoMark q37 (Ej 55))))) :); have q458 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42 _ q457 (@Tropic.checked q37 q89 _ 811 rfl rfl) :); (Tropic.Mag.finish _ _ q458 :)
   have q460 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q459
   have q461 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) q460 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48))) (@Tropic.Lin.ofGood q37 q89 _ q84 _ _ _ (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl)
     (Tropic.Step.of_zero _ _ true q273))
   have q466 := fun (q463 : Tropic.Good q37 true true q84) => have q464 := (Tropic.Step.sign_zero q37 q84 (trop_hnatCast (QN 500000000)) q463 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238) (Tropic.Step.cmp_z _ _ _ _ q228) q464 :)
   have q492 := fun (q221 : ¬Tropic.Good q37 true true q83) => have q320 := (fun (q319 : ¬Tropic.Good q37 true false q83) => q221 (Tropic.Step.sign_cover _ _ q319) :); have q321 := (Tropic.Lin.ofGood _ _ _ q34 _ _ _
     (Tropic.spot_intro q37 q89 39 q83 811 rfl rfl) (Classical.byContradiction q320) :); have q322 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q318) (Tropic.Pack.spot (Nat.pow 811 39)) q321 :); have q376 := (fun
     (q317 : ¬Tropic.Cmp q37 q99 q34 q73) => have q323 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q317 :); have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 5))) q323 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 21))) (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q116 q324) :); (Tropic.Lin.finish q37 q89 true q34 true (Tropic.Pack.spot (Nat.pow 811 40))
     (Tropic.spot_intro q37 q89 40 q34 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 39)) (Tropic.Pack.spot (Nat.pow 811 40)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 21)) (Tropic.Pack.spot (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 18)))))
     (Tropic.Pack.spot (Nat.pow 811 39))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 21))))) (Tropic.Lin.plus _ _ _ _ _ q322 _ q325) 0
     (@Tropic.checked q37 q89 _ 811 rfl rfl) q374 :) :); have q377 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q376) q313 :); have q378 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) _ _
     (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) rfl q377 :); have q379 := (Tropic.Mag.plus _ _ _ _ q316 _ (Tropic.Mag.ofUnit _ _ q315 _ q378) :); have q380 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q37 q89 _ _ q138) _ q379 :); have q406 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q399 2) _ (@Tropic.Mag.plus q37 q89 q315 _ (@Tropic.Mag.times q37 q89 q315 _ (@Tropic.Mag.weak q37 q89 q315 q99 q74 _
     (Tropic.spot_intro q37 q89 6 q74 811 rfl rfl) _ _ q387 q397 (Tropic.Step.cmp_z _ _ _ _ q382) (Tropic.Mag.twoMark q37 q315)) 2) _ (@Tropic.Mag.weak q37 q89 q315 q99 q34 _ (Tropic.spot_intro q37 q89 40 q34 811 rfl rfl) q73 _
     (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) (Classical.byContradiction q376) q313 (Tropic.Mag.twoMark q37 q315))) :); have q434 := (fun (q426 : ¬Tropic.Promo q37 true q83 q73) => have q431 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q426 :); have q432 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 5))) q431 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 21)))
     (@Tropic.Lin.ofGood q37 q89 _ q83 _ _ _ q116 q324) :); (Tropic.Lin.finish q37 q89 true q83 true (Tropic.Pack.spot (Nat.pow 811 39)) (Tropic.spot_intro q37 q89 39 q83 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 39)) (Tropic.Pack.spot (Nat.pow 811 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 811 21)) (Tropic.Pack.spot (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 18))))) (Tropic.Pack.spot (Nat.pow 811 40))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 21))))) (Tropic.Lin.plus _ _ _ _ _ q430 _ q432) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) q221 :) :); have q437 := (fun (q425 : Tropic.Good q37 true true q72) =>
     have q435 := (Tropic.Step.prod_sign q37 q31 q72 q73 rfl false true (Classical.byContradiction q127) q425 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q434) q435 :) :); have q439 := (fun
     (q410 : (¬Tropic.Cmp q37 q99 q72 (Playhouse.bar z ^ 2) :)) => have q415 := (Tropic.Lin.plus _ _ _ _ _ q414 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 7))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q381 q410) :);
     (Tropic.Lin.finish q37 q89 true q72 true (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 811 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 36)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.Pack.spot
     (Nat.pow 811 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 37)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 52)) (Tropic.Pack.spot (Nat.pow 811 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 37)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 38)) (Tropic.Pack.spot (Nat.pow 811 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 36))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 52))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 27)) 2)
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 38)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q415 _ q424) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) q437 :) :); have q442 := (fun (q440 : Tropic.Good q37 false false q72) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q376) q313 (Tropic.Step.prod_right q37 q31 q72 q73 rfl q440) :); have q443 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ q381
     (Classical.byContradiction q439) q442 (Tropic.Mag.twoMark q37 q315) :); have q452 := (fun (q405 : Tropic.Cmp q37 q99 q84 q33) => have q409 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _
     (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) q405 q408 (Tropic.Mag.twoMark q37 q315) :); have q444 := (Tropic.Mag.plus _ _ _ _ q407 _ (Tropic.Mag.plus _ _ _ _ q409 _ q443) :); have q445 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q37 q89 q315 _ (@Tropic.Mag.plus q37 q89 q315 _ (@Tropic.Mag.ofUnit q37 q89 q315 _ q138) _ q316) _ (@Tropic.Mag.plus q37 q89 q315 _ (Tropic.Mag.ofUnit _ _ q315 _ q378) _ (@Tropic.Mag.plus q37 q89 q315 _
     (Tropic.Mag.ofUnit _ _ q315 _ q383) _ q386))) _ (Tropic.Mag.plus _ _ _ _ q406 _ q444) :); have q446 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _
     (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) q228 q42 _ q445 (@Tropic.checked q37 q89 _ 811 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q446 q450) :) :); have q453 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) q452 :); have q454 := (Tropic.Lin.plus _ _ _ _ _ q404 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))) q453 :); have q468 := (fun (q402 : ¬Tropic.Cmp q37 q99 q84 q86) =>
     have q455 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q402 :); have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 47)) q455 _ q461 :);
     (Tropic.Lin.finish q37 q89 true q84 true (Tropic.Pack.spot (Nat.pow 811 45)) (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 41)) (Tropic.Pack.spot (Nat.pow 811 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47))
     (Tropic.Pack.spot (Nat.pow 811 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 48)) (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 42)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48)))))) (Tropic.Lin.plus _ _ _ _ _ q454 _ q462) 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) q466 :) :); have q469 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Classical.byContradiction q468) q408 (Tropic.Mag.twoMark q37 q315) :); have q475 := (fun (q251 : Tropic.Cmp q37 q99 q86 q33) =>
     have q470 := (Tropic.Mag.plus _ _ _ _ q469 _ (@Tropic.Mag.plus q37 q89 q315 _ q443 _ (@Tropic.Mag.weak q37 q89 q315 q99 q86 _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) q33 _ (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) q251
     (@Tropic.Step.cmp_link q37 q99 q84 q86 (Classical.byContradiction q468) q408) (Tropic.Mag.twoMark q37 q315))) :); have q471 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q37 q89 q315 _ (@Tropic.Mag.times q37 q89 q315 _
     (@Tropic.Mag.weak q37 q89 q315 q99 q74 _ (Tropic.spot_intro q37 q89 6 q74 811 rfl rfl) _ _ q387 q397 (Tropic.Step.cmp_z _ _ _ _ q382) (Tropic.Mag.twoMark q37 q315)) 2) _ (@Tropic.Mag.plus q37 q89 q315 _
     (@Tropic.Mag.weak q37 q89 q315 q99 q34 _ (Tropic.spot_intro q37 q89 40 q34 811 rfl rfl) q73 _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) (Classical.byContradiction q376) q313 (Tropic.Mag.twoMark q37 q315)) _
     (@Tropic.Mag.weak q37 q89 q315 q99 q88 _ (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) q84 _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) (Classical.byContradiction q238) (Tropic.Step.cmp_z _ _ _ _ q228)
     (Tropic.Mag.twoMark q37 q315)))) _ q470 :); have q472 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q380 _ q401) _ q471 :); have q473 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _
     (Tropic.spot_intro q37 q89 50 q88 811 rfl rfl) q228 q42 _ q472 (@Tropic.checked q37 q89 _ 811 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q473 q450) :) :); have q476 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q37 q89 41 q33 811 rfl rfl) q475 :); have q477 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q86 _ q250) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41))) q476 :); have q483 := (fun
     (q481 : Tropic.Good q37 true false q86) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q468) q408 (Tropic.Step.sign_zero _ _ q481 q269) :); have q485 := (fun (q240 : ¬Tropic.Cmp q37 q99 q86 q87) =>
     have q478 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) q240 :); have q479 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49))) q478 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 48))) (@Tropic.Lin.ofGood q37 q89 _ q86 _ _ _ (@Tropic.spot_intro q37 q89 48 _ 811 rfl rfl) (Tropic.Step.of_zero _ _ true q273)) :); have q480 := (Tropic.Lin.plus _ _ _ _ _ q477 _
     (Tropic.Lin.plus _ _ _ _ _ q256 _ q479) :); (Tropic.Lin.finish q37 q89 true q86 false (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 41)) (Tropic.Pack.spot (Nat.pow 811 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 811 44)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 45)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 46))
     (Tropic.Pack.spot (Nat.pow 811 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 44)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 47)) (Tropic.Pack.spot (Nat.pow 811 45)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 43)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 48)) (Tropic.Pack.spot (Nat.pow 811 49))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 42)))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 41)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 46))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 49)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 48)))))) q480 0 (@Tropic.checked q37 q89 _ 811 rfl rfl) q483 :) :); have q486 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q468) q408 :);
     have q487 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 49 q87 811 rfl rfl) (Classical.byContradiction q485) q486 (Tropic.Mag.twoMark q37 (Ej 55)) :);
     have q488 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 45 q84 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 47 q86 811 rfl rfl) (Classical.byContradiction q468) q408 (Tropic.Mag.twoMark q37 (Ej 55)) :);
     have q489 := (Tropic.Mag.plus _ _ _ _ q239 _ (Tropic.Mag.plus _ _ _ _ q487 _ q488) :); have q490 := (Tropic.Mag.plus _ _ _ _ q226 _ (Tropic.Mag.plus _ _ _ _ q230 _ q489) :); have q491 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 29 q82 811 rfl rfl) q169 q42 _ q490 (@Tropic.checked q37 q89 _ 811 rfl rfl) :); (Tropic.Mag.finish _ _ q491 :)
   have q493 := @Iff.mpr _ (Tropic.Good q37 true true q83) (Tropic.Op.leSub q37 q29 q34) (Classical.byContradiction q492)
   have q504 := fun (q502 : Tropic.Good q37 true true q32) => Tropic.Step.cmp_z _ _ _ _ q45 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q37 q31 q32 1 (@Eq.refl (Obj.El (fixed ℝ)) q32)) (@Tropic.Step.sign_zero q37 q32
     (@Tropic.Step.pow_even q37 q31 q32 1 (@Eq.refl (Obj.El (fixed ℝ)) q32)) q502))
   have q509 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q37 q91 _ q41 (@Tropic.Mag.leftMark q37 q91 _ q43 (@Tropic.Mag.rootMark q37 q91)))
   have q510 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q384 q509) 2
   have q511 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q37 q89 q91 _ q383) _ q510
   have q513 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q37 q89 q91 _ (@Tropic.Mag.weak q37 q89 q91 q99 _ _ q387 _ _ q384 (Tropic.Step.cost_lb q37 (Scale.v StageSize.R)) q398 (@Tropic.Mag.twoMark q37 q91)) 2) _
     (@Tropic.Mag.times q37 q89 q91 _ (@Tropic.Mag.weak q37 q89 q91 q99 q74 _ (Tropic.spot_intro q37 q89 6 q74 811 rfl rfl) _ _ q387 q397 (Tropic.Step.cmp_z _ _ _ _ q382) (@Tropic.Mag.twoMark q37 q91)) 2)
   have q515 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 1 q46 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) (Classical.byContradiction q195) (Tropic.Step.cmp_z _ _ _ _ q197) (Tropic.Mag.twoMark q37 q91)
   have q522 := Tropic.checked q37 q89 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 35)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 36)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.Pack.spot (Nat.pow 811 35))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 37)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 52)) (Tropic.Pack.spot (Nat.pow 811 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 37)))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 38)) (Tropic.Pack.spot (Nat.pow 811 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 36))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 52))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 27)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 38)) 2))))
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 4))) 1))) 811 rfl rfl
   have q531 := Tropic.checked q37 q89 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 811 2)) (Tropic.Pack.spot (Nat.pow 811 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 6)) 2)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 7)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 8))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 9)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 6)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 4))))))))) 811 rfl rfl
   have q533 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q37 q89 11 _ 811 rfl rfl) (@Tropic.Mag.rightMark q37 q91 _ q41 (@Tropic.Mag.leftMark q37 q91 _ q43 (@Tropic.Mag.rootMark q37 q91)))
   have q534 := Tropic.Mag.plus _ _ _ _ q533 _ (@Tropic.Mag.weak q37 q89 q91 q99 q41 _ (Tropic.spot_intro q37 q89 10 q41 811 rfl rfl) _ _ (@Tropic.spot_intro q37 q89 11 _ 811 rfl rfl) (@Tropic.Step.cost_lb q37 q41)
     (Tropic.Step.cmp_z _ _ _ _ q447) (Tropic.Mag.twoMark q37 q91))
   have q535 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q138) _ q534
   have q536 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 10 q41 811 rfl rfl) q447 q42 _ q535 (@Tropic.checked q37 q89 _ 811 rfl rfl)
   have q537 := @Iff.mp _ (¬Tropic.Cmp q37 q41 q43 q38) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q40)))
   have q538 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q37 q89 13 _ 811 rfl rfl) (@Tropic.Mag.rightMark q37 q91 _ q43 (@Tropic.Mag.rootMark q37 q91))
   have q539 := @Iff.mp _ (¬Tropic.Cmp q37 q99 q43 q38) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q40))
   have q540 := Tropic.Mag.weak _ _ _ q99 _ _ (Tropic.spot_intro q37 q89 12 q43 811 rfl rfl) _ _ (@Tropic.spot_intro q37 q89 13 _ 811 rfl rfl) (Tropic.Step.cost_lb q37 q43) (Tropic.Step.cmp_z _ _ _ _ q539) (Tropic.Mag.twoMark q37 q91)
   have q541 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q138) _ (Tropic.Mag.plus _ _ _ _ q538 _ q540)
   have q542 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 12 q43 811 rfl rfl) q537 q42 _ q541 (@Tropic.checked q37 q89 _ 811 rfl rfl)
   have q544 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q37 q91 _ q41 (@Tropic.Mag.leftMark q37 q91 _ q43 (@Tropic.Mag.rootMark q37 q91)))
   have q545 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q37 q89 15 _ 811 rfl rfl) q544
   have q546 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q138) _ q545
   have q547 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q548 := @Iff.mp _ (¬Tropic.Cmp q37 (Q 510000001) q75 q38) (@Iff.refl _) (Q_gap q547)
   have q549 := Tropic.Mag.weak _ _ _ q99 _ _ (Tropic.spot_intro q37 q89 16 q75 811 rfl rfl) _ _ (@Tropic.spot_intro q37 q89 15 _ 811 rfl rfl) (Tropic.Step.cost_lb q37 q75) (Tropic.Step.cmp_z _ _ _ _ q548) (Tropic.Mag.twoMark q37 q91)
   have q552 := Tropic.spot_intro q37 q89 54 (Tropic.Op.sub q37 q44 q75) 811 rfl rfl
   have q553 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q37 q44 q75) (@QN_cast _))
   have q558 := @Iff.mp _ (¬Tropic.Cmp q37 q43 q44 q38) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q40))
   have q559 := fun (q556 : Tropic.Good q37 true true q44) => have q557 := (Tropic.Step.sign_zero q37 q44 (trop_hnatCast (QN 700000000)) q556 :); (Tropic.Step.cmp_z _ _ _ _ q558 q557 :)
   have q561 := fun (q550 : ¬Tropic.Cmp q37 q99 q44 q75) => have q551 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q37 q89 16 q75 811 rfl rfl) q550 :); have q554 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 16))) q551 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 54))) (Tropic.Lin.ofGood _ _ _ q44 _ _ _ q552 q553) :); have q555 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q37 q89 _ q44 _
     (@Tropic.Lin.radd q37 q89 _ _ (@Tropic.spot_intro q37 q89 54 _ 811 rfl rfl) q75 _ (Tropic.spot_intro q37 q89 16 q75 811 rfl rfl) q44 _ (Tropic.spot_intro q37 q89 14 q44 811 rfl rfl) (@Tropic.Op.subRow q37 q44 q75))) _ q554 :);
     (Tropic.Lin.finish q37 q89 true q44 true (Tropic.Pack.spot (Nat.pow 811 14)) (Tropic.spot_intro q37 q89 14 q44 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 54)) (Tropic.Pack.spot
        (Nat.pow 811 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 54))))) q555 0
        (@Tropic.checked q37 q89 _ 811 rfl rfl) q559 :)
   have q562 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 14 q44 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 16 q75 811 rfl rfl) (Classical.byContradiction q561) (Tropic.Step.cmp_z _ _ _ _ q558) (Tropic.Mag.twoMark q37 q91)
   have q563 := Tropic.Mag.plus _ _ _ _ q546 _ (Tropic.Mag.plus _ _ _ _ q549 _ q562)
   have q564 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 14 q44 811 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.bounds q40))) q42 _ q563
     (@Tropic.checked q37 q89 _ 811 rfl rfl)
   have q566 := fun (q1 : ¬(q30 ≤ q32 ∧ q29 ≤ q34)) => have q495 := (fun (q220 : ¬Tropic.Good q37 true false q77) => have q494 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q37 q30 q32) (@Tropic.Step.sign_cover q37 q77 q220)) q493 :);
     (q1 q494 :) :); have q497 := (fun (q219 : Tropic.Promo q37 false q32 q77) => Tropic.Step.promo_sign _ _ _ _ q219 (Classical.byContradiction q495) :); have q498 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q37 q89 20 q77 811 rfl rfl) q497 :); have q506 := (fun (q94 : ¬Tropic.Promo q37 true q32 q73) => have q499 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q94 :);
     have q500 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 5))) q499 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 21))) (@Tropic.Lin.ofGood q37 q89 _ q32 _ _ _ q116 q324) :);
     have q501 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 811 20)) q498 _ q500 :); (Tropic.Lin.finish q37 q89 true q32 true (Tropic.Pack.spot (Nat.pow 811 3)) (Tropic.spot_intro q37 q89 3 q32 811 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 17)) (Tropic.Pack.spot (Nat.pow 811 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 19)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 20)) (Tropic.Pack.spot (Nat.pow 811 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 19))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 811 21)) (Tropic.Pack.spot (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 17)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 811 20)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 21)))))) (Tropic.Lin.plus _ _ _ _ _ q218 _ q501) 0
     (@Tropic.checked q37 q89 _ 811 rfl rfl) q504 :) :); have q507 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q506) :); have q508 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q37 q89 2 q31 811 rfl rfl) _ _
     (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) rfl (Tropic.Step.cmp_link _ q99 _ _ q507 q110) :); have q512 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q91 _ q508) _ q511 :);
     have q514 := (Tropic.Mag.weak _ _ _ q99 _ _ (Tropic.spot_intro q37 q89 3 q32 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 5 q73 811 rfl rfl) q507 q110 (Tropic.Mag.twoMark q37 q91) :); have q520 := (fun
     (q517 : Tropic.Good q37 true true q72) => have q518 := (Tropic.Step.prod_sign q37 q31 q72 q73 rfl false true (Classical.byContradiction q127) q517 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q506) q518 :) :);
     have q524 := (fun (q516 : (¬Tropic.Cmp q37 q99 q72 (Playhouse.bar z ^ 2) :)) => have q521 := (Tropic.Lin.plus _ _ _ _ _ q414 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 7))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q381 q516) :);
     (Tropic.Lin.finish q37 q89 true q72 true (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 811 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 36)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 4)) (Tropic.Pack.spot
     (Nat.pow 811 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 37)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 52)) (Tropic.Pack.spot (Nat.pow 811 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 811 37)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 811 38)) (Tropic.Pack.spot (Nat.pow 811 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 811 36))))) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 811 52))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 27)) 2)
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 811 38)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q521 _ q424) 0 q522 q520 :) :); have q527 := (fun (q525 : Tropic.Good q37 false false q72) => Tropic.Step.cmp_link _ q99 _ _ q507 q110
     (Tropic.Step.prod_right q37 q31 q72 q73 rfl q525) :); have q528 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q37 q89 4 q72 811 rfl rfl) _ _ q381 (Classical.byContradiction q524) q527 (Tropic.Mag.twoMark q37 q91) :);
     have q529 := (Tropic.Mag.plus _ _ _ _ q514 _ (Tropic.Mag.plus _ _ _ _ q515 _ q528) :); have q530 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q93 _ q512) _ (Tropic.Mag.plus _ _ _ _ q513 _ q529) :);
     have q532 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q37 q89 0 q38 811 rfl rfl) _ _ (Tropic.spot_intro q37 q89 1 q46 811 rfl rfl) q197 q42 _ q530 q531 :); have q543 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q532 q536) q542 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q543 q564) :)
   exact Classical.byContradiction q566)

omit [z.OffBook] in
theorem Fit.logs :
    |hlog f.s.a| ≤ (z.n : ℝˢ)^2 ∧ |hlog f.s.b| ≤ (z.n : ℝˢ)^2 := by
  have a := f.s.a_pos
  have b := f.s.b_pos
  have facts : f.s.b ≤ (z.n : ℝˢ)^2 ∧ f.s.a⁻¹ ≤ (z.n : ℝˢ)^2 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Playhouse.n z)
     let q3 := q2 ^ 2
     let q4 := (Slot.a (s f))⁻¹
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Slot.I (s f)
     let q8 := HB.a q7
     let q9 := Playhouse.bar z ^ 2
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q11 := Tropic.Op.sub q6 (HB.b q7) (2 * Slot.a (s f))
     let q12 := Tropic.Step.one q6
     let q13 := Q 1000000000
     let q14 := (Playhouse.high z).toSettings
     let q15 := q14.bar
     let q16 := Scale.v q14.h
     let q17 := Scale.v q14.sharp
     let q18 : (Hy ℝ) := hnatCast q14.T
     let q19 := Tropic.Op.sub q6 q4 q3
     let q20 : (Tropic.Basis q6) := { base := 57, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 (HB.b q7) q9) (Tropic.fork q6 1 (fun h => q9) fun h => HB.b q7)) (Tropic.fork q6 4
                                        (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 (HB.b q7) q8) fun h => q8) (Tropic.fork q6 5 (fun h => 2 * Slot.a (s f)) fun h => q11))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12)
                                        (Tropic.fork q6 8 (fun h => q13) fun h => q2)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q3) fun h => q15) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 (Scale.v StageSize.R)) fun h =>
                                        Scale.v StageSize.R)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h => q16) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q16) fun h => q17)) (Tropic.fork q6 18
       (Tropic.fork q6 17 (fun h => Tropic.Step.cost q6 q17) fun h => q18) (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6 (Q 700000000)) fun h => Q 700000000))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h =>
       Tropic.Op.sub q6 q15 (Scale.v StageSize.R)) fun h => Tropic.Op.sub q6 q2 q13) (Tropic.fork q6 23 (fun h => Tropic.Op.sub q6 (HB.b q7) q3) fun h => q19)) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => q4) fun h =>
       Tropic.Op.sub q6 q4 q9) (Tropic.fork q6 27 (fun h => q18 ^ 4) fun h => Tropic.Op.sub q6 q18 (Q 700000000))))) }
     have q21 := Tropic.spot_intro q6 q20 3 (Tropic.Op.sub q6 (HB.b q7) q8) 57 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 (HB.b q7) 57 rfl rfl) (Tropic.Op.subRow q6 (HB.b q7) q8)
     have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
     have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q20 0 _ 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2 (HB.b q7) 57 rfl rfl) (Tropic.Op.subRow q6 (HB.b q7) q9)
     have q25 := Tropic.spot_intro q6 q20 5 (2 * Slot.a (s f)) 57 rfl rfl
     have q26 := Tropic.Op.scaleMul q6 2 q8 (2 * Slot.a (s f)) 1 2 rfl (Tropic.Op.castRow q6 2)
     have q27 := Tropic.Lin.rscale _ _ _ _ q25 _ _ (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) _ _ q26
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q20 6 q11 57 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q6 q20 2 (HB.b q7) 57 rfl rfl) (Tropic.Op.subRow q6 (HB.b q7) (2 * Slot.a (s f)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q28
     have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q23) _ q29
     let q32 := Tropic.Step.two q6
     have q33 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q34 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q12) (@Iff.refl _) (Q_gap q33)
     have q35 := Tropic.Step.cmp_link q6 q16 (Q 400000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q34)
     have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q2 (q18 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q14))
     have q37 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q20 9 q2 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q36)
     let q38 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 700000000) (Scale.v StageSize.R)) q16) q17
     have q39 := Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q37)
     have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl))) 2) _ q39
     have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q14.u) q15 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q14))
     have q42 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q20 11 q15 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q41)
     have q43 := Tropic.spot_intro q6 q20 12 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 57 rfl rfl
     have q44 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q38 _ q16 (@Tropic.Mag.leftMark q6 q38 _ q17 (@Tropic.Mag.rootMark q6 q38)))
     have q45 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q43 q44) 2
     have q46 := Tropic.spot_intro q6 q20 13 (Scale.v StageSize.R) 57 rfl rfl
     have q48 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 _) (@And.left _ _ (@Playhouse.facts z)))
     have q49 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q20 21 _ 57 rfl rfl) q48
     let q52 := Tropic.Step.zero q6
     have q53 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q14)))
     have q54 := @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 q52 q15) q53
     have q56 := fun (q47 : ¬Tropic.Promo q6 true q15 (Scale.v StageSize.R)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q47) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 57 21))) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q15 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 21 _ 57 rfl rfl) _ _ q46 q15 _
       (Tropic.spot_intro q6 q20 11 q15 57 rfl rfl) (@Tropic.Op.subRow q6 q15 _))) _ q50 :); (Tropic.Lin.finish q6 q20 true q15 true (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.spot_intro q6 q20 11 q15 57 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 21)) (Tropic.Pack.spot (Nat.pow 57 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 57 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 57 21))))) q51 0 (@Tropic.checked q6 q20 _ 57 rfl rfl) q54 :)
     have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
     have q58 := Tropic.Step.cmp_link _ q32 _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q41)
     have q59 := Tropic.Mag.weak _ _ _ q32 _ _ q46 _ _ q43 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q58 (Tropic.Mag.twoMark q6 q38)
     have q60 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.times _ _ _ _ q59 2)
     have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q42) _ q60
     have q62 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
     have q63 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 700000000) q13 q12) (@Iff.refl _) (Q_gap q62)
     have q64 := Tropic.Mag.strong _ _ q38 _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 q13 57 rfl rfl) q63 q35
     have q66 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 22 _ 57 rfl rfl) q13 _ (Tropic.spot_intro q6 q20 8 q13 57 rfl rfl) q2 _
       (Tropic.spot_intro q6 q20 9 q2 57 rfl rfl) (@Tropic.Op.subRow q6 q2 q13)))
     have q68 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q2 q13)) (Tropic.Op.eqSub q6 q2 q13) (@And.left _ _ (@And.right _ _ (@Playhouse.facts z)))
     have q69 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q20 22 _ 57 rfl rfl) (Tropic.Step.of_zero _ _ false q68)
     have q72 := fun (q65 : ¬Tropic.Cmp q6 q32 q13 q2) => have q67 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 9 q2 57 rfl rfl) q65 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 57 9))) q67 (Tropic.Pack.spot (Nat.pow 57 22)) q69 :); (Tropic.Lin.finish q6 q20 true q13 true (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.spot_intro q6 q20 8 q13 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 22)) (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.spot (Nat.pow 57 22)))) (Tropic.Lin.plus _ _ _ _ _ q66 _ q70) 0
                                                                          (@Tropic.checked q6 q20 _ 57 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 q52 q13) (@And.left _ _ (@Q_large _))) :)
     have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 8 q13 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 9 q2 57 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.twoMark q6 q38)
     have q74 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 q38 _ (@Tropic.Mag.weak q6 q20 q38 q32 q15 _ (Tropic.spot_intro q6 q20 11 q15 57 rfl rfl) _ _ q46 q57 (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q6 q38)) 2) _
       (Tropic.Mag.times _ _ _ _ q73 2)
     have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 23 _ 57 rfl rfl) q3 _ (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 2
       (HB.b q7) 57 rfl rfl) (@Tropic.Op.subRow q6 _ q3))) _ q29
     have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q20 _ (@Tropic.Lin.radd q6 q20 q19 _ (@Tropic.spot_intro q6 q20 24 q19 57 rfl rfl) q3 _ (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) q4 _
       (@Tropic.spot_intro q6 q20 25 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 q3))) _ (@Tropic.Lin.radd q6 q20 _ _ (@Tropic.spot_intro q6 q20 26 _ 57 rfl rfl) q9 _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q4 _
       (@Tropic.spot_intro q6 q20 25 q4 57 rfl rfl) (@Tropic.Op.subRow q6 q4 q9))
     have q83 := Tropic.spot_intro q6 q20 15 (Tropic.Step.cost q6 q16) 57 rfl rfl
     let q84 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v StageSize.R) q16) q17
     have q85 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q84)
     have q86 := Tropic.Mag.marked _ _ _ _ _ q83 (Tropic.Mag.rightMark _ _ _ _ q85)
     have q87 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) q16 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q14))
     have q88 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q6 q20 14 q16 57 rfl rfl) _ _ q83 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q6 q84)
     have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 _ _ (@Tropic.Mag.ofOne q6 q20 _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q86 _ q88)
     have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 14 q16 57 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q14))) q35 _ q89
       (@Tropic.checked q6 q20 _ 57 rfl rfl)
     have q91 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q17 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q14)))
     have q92 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl)
     have q93 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 17 _ 57 rfl rfl) (@Tropic.Mag.rightMark q6 q84 _ q17 (Tropic.Mag.rootMark q6 q84))
     have q94 := @Iff.mp _ (¬Tropic.Cmp q6 q32 q17 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q14))
     have q95 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q6 q20 16 q17 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 17 _ 57 rfl rfl) (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q6 q84)
     have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q84 _ q92) _ (Tropic.Mag.plus _ _ _ _ q93 _ q95)
     have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 16 q17 57 rfl rfl) q91 q35 _ q96 (@Tropic.checked q6 q20 _ 57 rfl rfl)
     have q99 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q18 q12) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q14))
     have q101 := fun (q98 : (Tropic.Good q6 false false (q18 ^ 4) :)) => have q100 := (@Iff.mp (Tropic.Good q6 false false (q18 ^ 4) :) (Tropic.Good q6 false false q18) (@Tropic.Step.pow_zero_link q6 q18 _ 3 rfl) q98 :);
       (Tropic.Step.cmp_z _ _ _ _ q99 q100 :)
     have q102 := Tropic.Mag.ofUnit _ _ q84 _ (@Tropic.Mag.negUnit q6 q20 _ (@Tropic.Mag.ofPow q6 q20 q18 _ (@Tropic.spot_intro q6 q20 18 q18 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 27 _ 57 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q6 q17 q18 q12 q99)))
     have q103 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q102 2) _ (@Tropic.Mag.strong q6 q20 q84 q17 _ _ (@Tropic.spot_intro q6 q20 27 _ 57 rfl rfl) q2 _ (Tropic.spot_intro q6 q20 9 q2 57 rfl rfl) q36 q101)
     have q104 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q20 q84 _ q42) _ q103
     have q105 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 q84 _ (@Tropic.Mag.times q6 q20 q84 _ (Tropic.Mag.ofUnit _ _ q84 _ q92) 8) _ (@Tropic.Mag.ofUnit q6 q20 q84 _ (Tropic.Mag.negUnit _ _ _ q37))) _ q104
     have q106 := Tropic.Mag.marked _ _ _ _ _ q43 (Tropic.Mag.leftMark _ _ _ _ q85)
     have q107 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q106 2) _ (@Tropic.Mag.times q6 q20 q84 _ (@Tropic.Mag.weak q6 q20 q84 q32 _ _ q46 _ _ q43 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q58
       (Tropic.Mag.twoMark q6 q84)) 2)
     have q110 := fun (q108 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_z _ _ _ _ q36 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 1 rfl) q108)
     have q117 := fun (q82 : Tropic.Cmp q6 q32 q3 q9) => have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q82 q110 (Tropic.Mag.twoMark q6 q84) :);
       have q112 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 q84 _ (@Tropic.Mag.weak q6 q20 q84 q32 q15 _ (Tropic.spot_intro q6 q20 11 q15 57 rfl rfl) _ _ q46 q57 (Tropic.Step.cmp_z _ _ _ _ q41)
       (Tropic.Mag.twoMark q6 q84)) 2) _ q111 :); have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q20 q84 _ (@Tropic.Mag.strong q6 q20 q84 q17 q12 _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) q18 _
       (@Tropic.spot_intro q6 q20 18 q18 57 rfl rfl) q99 q35) 8) _ q112 :); have q114 := (Tropic.Mag.plus _ _ _ _ q105 _ (Tropic.Mag.plus _ _ _ _ q107 _ q113) :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q6 q20 27 _ 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 9 q2 57 rfl rfl) q36 q101 _ q114 (@Tropic.checked q6 q20 _ 57 rfl rfl) :); have q116 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q90 q97) q115 :); (Tropic.Mag.finish _ _ q116 :)
     have q118 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q117
     have q119 := And.right (@And.right _ _ (@And.right _ _ (@span z f h)))
     have q120 := @Iff.mp (q4 ≤ Playhouse.master z) (Tropic.Good q6 true true (Tropic.Op.sub q6 q4 q9)) (Tropic.Op.leSub q6 q4 q9) (And.right q119)
     have q121 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q20 26 _ 57 rfl rfl) q120
     have q122 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 26))) q121
     have q125 := fun (q123 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z _ _ _ _ q36 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 q2 q3 1 rfl) (@Tropic.Step.sign_zero q6 q3 (@Tropic.Step.pow_even q6 q2 q3 1 rfl) q123))
     have q127 := fun (q78 : Tropic.Good q6 true false q19) => have q80 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q20 24 q19 57 rfl rfl) q78 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q79)
       (Tropic.Pack.spot (Nat.pow 57 24)) q80 :); (Tropic.Lin.finish q6 q20 true q3 true (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 24)) (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 26)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Pack.spot (Nat.pow 57 24)))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 26))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q122) 0
                                                     (@Tropic.checked q6 q20 _ 57 rfl rfl) q125 :)
     have q128 := @Iff.mpr _ (Tropic.Good q6 true true q19) (Tropic.Op.leSub q6 q4 q3) (Tropic.Step.sign_cover _ _ q127)
     have q135 := @Iff.mp _ (Tropic.Good q6 true true q11) (Tropic.Op.leSub q6 (HB.b q7) (2 * Slot.a (s f))) (Params.b_le (s f))
     have q136 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q20 6 q11 57 rfl rfl) q135
     have q142 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q20 _ q24 _ (@Tropic.Lin.rzPlus q6 q20 _ q27 _ (@Tropic.Lin.rzNeg q6 q20 _ q28)))
     have q148 := fun (q144 : Tropic.Good q6 false false q8) => have q145 := (Iff.mpr (Tropic.Step.inv_good q6 q8 q4 rfl false false) q144 :); have q146 := (Iff.mp (Tropic.Step.inv_good q6 q8 q4 rfl true true)
       (Tropic.Step.of_zero q6 q4 true q145) :); (@Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q52 q8) (HB.a_pos q7) q146 :)
     have q154 := Tropic.Mag.marked _ _ _ _ _ q83 (@Tropic.Mag.rightMark q6 q38 _ q16 (@Tropic.Mag.leftMark q6 q38 _ q17 (@Tropic.Mag.rootMark q6 q38)))
     have q155 := Tropic.Mag.plus _ _ _ _ q154 _ (@Tropic.Mag.weak q6 q20 q38 q32 q16 _ (Tropic.spot_intro q6 q20 14 q16 57 rfl rfl) _ _ q83 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q6 q38))
     have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q92) _ q155
     have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 14 q16 57 rfl rfl) q87 q35 _ q156 (@Tropic.checked q6 q20 _ 57 rfl rfl)
     have q158 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 17 _ 57 rfl rfl) (@Tropic.Mag.rightMark q6 q38 _ q17 (@Tropic.Mag.rootMark q6 q38))
     have q159 := Tropic.Mag.plus _ _ _ _ q158 _ (@Tropic.Mag.weak q6 q20 q38 q32 q17 _ (Tropic.spot_intro q6 q20 16 q17 57 rfl rfl) _ _ (@Tropic.spot_intro q6 q20 17 _ 57 rfl rfl) (Tropic.Step.cost_lb q6 q17)
       (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q6 q38))
     have q160 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q92) _ q159
     have q161 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 16 q17 57 rfl rfl) q91 q35 _ q160 (@Tropic.checked q6 q20 _ 57 rfl rfl)
     have q163 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q38 _ q16 (@Tropic.Mag.leftMark q6 q38 _ q17 (@Tropic.Mag.rootMark q6 q38)))
     have q164 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q20 19 _ 57 rfl rfl) q163
     have q165 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q92) _ q164
     have q166 := Tropic.spot_intro q6 q20 20 (Q 700000000) 57 rfl rfl
     have q167 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q168 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 510000001) (Q 700000000) q12) (@Iff.refl _) (Q_gap q167)
     have q169 := Tropic.Mag.weak _ _ _ q32 _ _ q166 _ _ (@Tropic.spot_intro q6 q20 19 _ 57 rfl rfl) (Tropic.Step.cost_lb q6 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q168) (Tropic.Mag.twoMark q6 q38)
     have q171 := Tropic.spot_intro q6 q20 28 (Tropic.Op.sub q6 q18 (Q 700000000)) 57 rfl rfl
     have q172 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q18 _) (@QN_cast _))
     have q177 := fun (q175 : Tropic.Good q6 true true q18) => have q176 := (Tropic.Step.sign_zero q6 q18 (trop_hnatCast (QN 700000000)) q175 :); (Tropic.Step.cmp_z _ _ _ _ q99 q176 :)
     have q179 := fun (q170 : ¬Tropic.Cmp q6 q32 q18 (Q 700000000)) => have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q166 q170) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 57 28))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q171 q172) :); have q174 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q20 _ q18 _ (@Tropic.Lin.radd q6 q20 _ _
       (@Tropic.spot_intro q6 q20 28 _ 57 rfl rfl) _ _ q166 q18 _ (Tropic.spot_intro q6 q20 18 q18 57 rfl rfl) (@Tropic.Op.subRow q6 q18 _))) _ q173 :);
       (Tropic.Lin.finish q6 q20 true q18 true (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.spot_intro q6 q20 18 q18 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 28)) (Tropic.Pack.spot
          (Nat.pow 57 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 28))))) q174 0
          (@Tropic.checked q6 q20 _ 57 rfl rfl) q177 :)
     have q180 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 18 q18 57 rfl rfl) _ _ q166 (Classical.byContradiction q179) (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q6 q38)
     have q181 := Tropic.Mag.plus _ _ _ _ q165 _ (Tropic.Mag.plus _ _ _ _ q169 _ q180)
     have q182 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 18 q18 57 rfl rfl) q99 q35 _ q181 (@Tropic.checked q6 q20 _ 57 rfl rfl)
     have q188 := Tropic.spot_intro q6 q20 0 (Tropic.Op.sub q6 (HB.b q7) q9) 57 rfl rfl
     have q189 := @Iff.mp (Slot.b (s f) ≤ Playhouse.master z) (Tropic.Good q6 true true (Tropic.Op.sub q6 (HB.b q7) q9)) (Tropic.Op.leSub q6 (HB.b q7) q9) (And.left q119)
     have q199 := Tropic.checked q6 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 57 7)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 9)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 12))) 2) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 57 7)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 11)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 57 6))))))))) 57 rfl rfl
     have q208 := fun (q206 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b q7) q8)) => Iff.mp (Tropic.Op.ltNot q6 q8 (HB.b q7)) (HB.lt q7) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q8) (@Tropic.Step.sign_cover q6 _ q206))
     have q209 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 (Classical.byContradiction q208)
     have q210 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 3)) q209 2
     have q211 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0))) (@Tropic.Lin.ofGood q6 q20 _ q11 _ _ _ q188 q189) _ q210
     have q216 := fun (q1 : ¬(Slot.b (s f) ≤ q3 ∧ q4 ≤ q3)) => have q130 := (fun (q77 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b q7) q3)) => have q129 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q3)
       (@Tropic.Step.sign_cover q6 _ q77)) q128 :); (q1 q129 :) :); have q131 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q20 23 _ 57 rfl rfl) (Classical.byContradiction q130) :); have q132 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q3 _ q76) (Tropic.Pack.spot (Nat.pow 57 23)) q131 :); have q139 := (fun (q75 : ¬Tropic.Cmp q6 q32 q3 q8) => have q133 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) q75 :); have q134 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4))) q133 2 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ q134 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 57 6))) q136 :); (Tropic.Lin.finish q6 q20 true q3 true (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot
       (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))))) (Tropic.Pack.spot (Nat.pow 57 23))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4))) 2) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 57 6))))) (Tropic.Lin.plus _ _ _ _ _ q132 _ q137) 0 (@Tropic.checked q6 q20 _ 57 rfl rfl) q125 :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 10 q3 57 rfl rfl) _ _
       (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) (Classical.byContradiction q139) q110 (Tropic.Mag.twoMark q6 q38) :); have q184 := (fun (q143 : Tropic.Cmp q6 q32 q8 q9) => have q149 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q143 q148 (Tropic.Mag.twoMark q6 q38) :); have q150 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q73 2) _
       (Tropic.Mag.plus _ _ _ _ q140 _ q149) :); have q151 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q20 q38 _ q64 _ (@Tropic.Mag.times q6 q20 q38 _ (@Tropic.Mag.weak q6 q20 q38 q32 q15 _
       (Tropic.spot_intro q6 q20 11 q15 57 rfl rfl) _ _ q46 q57 (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q6 q38)) 2)) _ q150 :); have q152 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q61) _ q151 :);
       have q153 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 8 q13 57 rfl rfl) q63 q35 _ q152 (@Tropic.checked q6 q20 _ 57 rfl rfl) :);
       have q162 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q153 q157) q161 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q162 q182) :) :); have q185 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q184 :); have q186 := (Tropic.Lin.plus _ _ _ _ _ q142 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1))) q185 :); have q192 := (fun (q141 : ¬Tropic.Cmp q6 q32 q8 q11) =>
       have q187 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q20 6 q11 57 rfl rfl) q141 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))
       (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q188 q189) (Tropic.Pack.spot (Nat.pow 57 6)) q187 :); (Tropic.Lin.finish q6 q20 true q8 true (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 4)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6))
       (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0)))
       (Tropic.Pack.spot (Nat.pow 57 6)))) (Tropic.Lin.plus _ _ _ _ _ q186 _ q190) 1 (@Tropic.checked q6 q20 _ 57 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q52 q8) (HB.a_pos q7)) :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q20 4 q8 57 rfl rfl) _ _ (Tropic.spot_intro q6 q20 6 q11 57 rfl rfl) (Classical.byContradiction q192) q148 (Tropic.Mag.twoMark q6 q38) :); have q194 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q192) q148 :); have q203 := (fun (q31 : Tropic.Cmp q6 q32 q11 q9) => have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q20 6 q11 57 rfl rfl) _ _
       (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q31 q194 (Tropic.Mag.twoMark q6 q38) :); have q196 := (Tropic.Mag.plus _ _ _ _ q140 _ (Tropic.Mag.plus _ _ _ _ q193 _ q195) :); have q197 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q64 _ q74) _ q196 :); have q198 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q61) _ q197 :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q20 7 q12 57 rfl rfl) _ _
       (Tropic.spot_intro q6 q20 8 q13 57 rfl rfl) q63 q35 _ q198 q199 :); have q201 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q157) q161 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q182) :) :);
       have q204 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q20 1 q9 57 rfl rfl) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q30) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 57 1))) q204 :); have q214 := (fun (q212 : Tropic.Good q6 true false q11) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q192) q148 (Tropic.Step.sign_zero _ _ q212 q135) :);
       (Tropic.Lin.finish q6 q20 true q11 false (Tropic.Pack.spot (Nat.pow 57 6)) (@Tropic.spot_intro _ _ 6 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3))
          (Tropic.Pack.spot (Nat.pow 57 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 5)) 1) (Tropic.Pack.swap
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2))))))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 0))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 3)) 2))) (Tropic.Lin.plus _ _ _ _ _ q205 _ q211) 0
          (@Tropic.checked q6 q20 _ 57 rfl rfl) q214 :)
     exact Classical.byContradiction q216)
  have l := f.s.lt
  constructor <;> rw [abs_le] <;> constructor <;>
    (first
     | (set_option backward.isDefEq.respectTransparency false in
        let q2 := fixed ℝ
        let q3 := Slot.a (s f)
        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
        have q6 := Cash.Proof.preB (hnatCast (Playhouse.n z)) _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
        have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
        have q8 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q7
        let q9 := q3⁻¹
        have q10 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q9 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q11 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q9) q10
        have q12 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps))
        have q13 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q11 q12) (And.right facts)
        have q14 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨100000000, 0, 69314718⟩) rfl
        have q15 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        have q16 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q17 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
        have q18 := Cash.L.log2Upper _ _ q15 (Cash.Proof.left1 _ _ _ _ _ q16 q17)
        have q19 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q20 := @Cash.Proof.epsR (Obj.El q2) q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
        have q21 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q20 rfl
        have q22 := Cash.Proof.mulL _ _ _ _ _ _ q19 q21 (@Cash.Proof.aj _ _ _ _)
        have q23 := Cash.L.posScaleD _ _ _ 1 q14 q22 (Cash.L.packD _ _ q18)
        have q24 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q23
        have q25 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨69314719, 0, 0⟩) rfl
        have q26 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q27 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) q20 rfl
        have q28 := Cash.Proof.mulL _ _ _ _ _ _ q26 q27 (@Cash.Proof.aj _ _ _ _)
        have q29 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q30 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q31 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q3)) q30
        have q32 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps))
        have q33 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q8 q29) q31 q32
        have q35 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q36 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q38 := Cash.Proof.both _ _ _ _ _ _ _ q29 q30 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q42 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q9)) q42
        have q44 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps))
        have q45 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q31 q43 q44) (And.right (And.right (Cash.L.HRules.inv q3)))
        have q46 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q47 := Cash.Proof.both _ _ _ _ _ _ _ q46 q36 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        let q48 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps)
        have q49 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q48 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q47 (Cash.L.packD _ _ q45))
        have q51 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨50000000, 0, 34657358⟩) rfl
        have q52 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
        have q53 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        have q54 := Cash.L.log2Lower _ _ q15 (Cash.Proof.left0 _ _ _ _ _ q52 q53)
        have q55 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q56 := Cash.Proof.both _ _ _ _ _ _ _ q52 q55 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q57 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q58 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q20 rfl
        have q59 := Cash.Proof.mulL _ _ _ _ _ _ q57 q58 (@Cash.Proof.aj _ _ _ _)
        have q60 := Cash.L.posScaleD _ _ _ 2 q51 q59 (Cash.L.negD _ _ 1 q56 (Cash.L.packD _ _ q54))
        have q61 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q62 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
        have q63 := Cash.Proof.both _ _ _ _ _ _ _ q61 q62 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q64 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q63 q60)
        have q65 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨69314718, 0, 0⟩) rfl
        have q66 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q67 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) q20 rfl
        have q68 := Cash.Proof.mulL _ _ _ _ _ _ q66 q67 (@Cash.Proof.aj _ _ _ _)
        let q71 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps)
        have q72 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 q3)
        have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q75 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther _ _ q3 q3 _ q71 (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom (Obj.El q2) q5 q9)) q74 (@Cash.Proof.azr (Obj.El q2) q5 q71)
        have q80 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q81 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q80
        have q82 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
        have q83 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q81 q82
        have q85 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q3 _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl
          (Obj.El q2) q5 Cash.Proof.z)) (@Cash.Proof.azr _ _ _)) a
        have q87 := fun (q79 : q3 ≤ 0) => have q84 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q83 q79 :); have q86 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q84) (Cash.L.negD _ _ 1 q80 (Cash.L.packD _ _ q85)) :);
          (Cash.L.botD _ q86 :)
        have q88 := fun (q70 : Cash.L.D q71 6) => have q78 := (fun (q73 : 0 < q3⁻¹) => have q76 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q75 q73 :); have q77 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q76) q70 :);
          (Cash.L.botD _ q77 :) :); (Or.elim (And.left (And.right q72)) q78 q87 :)
        have q90 := fun (q69 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q48) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre q9 1 Cash.Proof.eps))) 1) => Cash.L.tangentWeak _ _ _ _
          (@Cash.L.linkGiven _ _ _ q9 _ q48 (@Cash.Proof.normAtom (Obj.El q2) q5 q9) (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q9))) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))
          (@Cash.Proof.left0 _ _ _ _ q48 _ _ (@Cash.Proof.left1 _ _ _ _ q48 _ _ q46 (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) (Cash.L.refute _ _ q88) (@Cash.L.negD _ _ _ _ 1 (@Cash.Proof.both _ _ _ _ _ q71 _ _ _
          (@Cash.Proof.both _ _ _ q48 _ _ _ _ _ q61 q42 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) q69)
        have q91 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q9 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q92 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ q48 _ _ _ _ _ q61 q42 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) q91 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q93 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps))) q71) Cash.Proof.Kind.ge
          (Cash.L.negD _ _ _ q92 (Cash.L.refute _ _ q90))
        have q94 := @Cash.Proof.aLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
        have q95 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps))
        have q96 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q71
        have q97 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
          ⟨100000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q71)
        have q98 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q94 q95) q96 q97
        have q99 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q64 q65 q68) q93 q98
        have q100 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 69314719, 0⟩) rfl
        have q101 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps))
        have q102 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps))
        have q103 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ q100 q101) q42 q102
        have q104 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
        have q105 := Cash.Proof.right0 _ _ _ _ _ q104 (@Cash.Proof.azl (Obj.El q2) q5 q71)
        have q106 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps)) q71
        have q109 := fun (q1 : (¬-hnatCast (Playhouse.n z) ^ 2 ≤ hlog q3 :)) => have q34 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q33 (Cash.Proof.negLE _ _ _ q1) :); have q39 := (Cash.L.negD _ _ 2 q38 (Cash.L.negD _ _ 1 q37
          (Cash.L.packD _ _ q34)) :); have q40 := (@Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
          (hlog q3) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q39 :); have q41 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q24 q25 q28) q40 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _)
          (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)) :); have q50 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q41 q49 (@Cash.Proof.both _ _ _ _ q48 _ _ _ _ (@Cash.Proof.aj _ _ _ q48) (@Cash.Proof.left1 _ _ _ _ _ _ _ q36
          (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :); have q107 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q50 q99 (Cash.Proof.both _ _ _ _ _ _ _ q103 q105 q106) :);
          have q108 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q13)) q107 (@Cash.Proof.both _ _ _ _ _ q71 _ _ _ q29 q91 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q108 :)
        exact Classical.byContradiction q109)
     | (set_option backward.isDefEq.respectTransparency false in
        let q2 := fixed ℝ
        let q3 := hlog (Slot.a (s f))
        have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q6 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q5 }
        let q7 := Cash.Proof.pre (Slot.a (s f)) 1 Cash.Proof.eps
        have q8 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) a
        have q9 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q10 := @Cash.Proof.cLeaf (Obj.El q2) q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q11 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q12 := Cash.Proof.both _ _ _ _ _ _ _ q10 q11 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
        have q13 := Cash.Proof.both _ _ _ _ _ _ _ q12 q9 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
        have q15 := fun (q4 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))) 1) =>
          Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ _ (@Cash.Proof.normAtom _ _ _) (@Cash.Proof.normAtom _ _ q3)) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _))
          (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (Cash.L.packD _ _ q8) (Cash.L.negD _ _ _ q13 q4)
        have q16 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q7)) (Cash.Proof.leaf ⟨0, 1, 0⟩
          (Cash.Proof.pre q3 1 Cash.Proof.eps))) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q13 (Cash.L.refute _ _ q15))
        have q17 := @Cash.Proof.hpos (Obj.El q2) q6 (⟨100000000, 0, 69314718⟩) rfl
        have q18 := @Cash.L.linkAtom (Obj.El q2) q6 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        have q19 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q20 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
        have q21 := Cash.L.log2Upper _ _ q18 (Cash.Proof.left1 _ _ _ _ _ q19 q20)
        have q22 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps) rfl
        have q23 := @Cash.Proof.epsR (Obj.El q2) q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
        have q24 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q23 rfl
        have q25 := Cash.Proof.mulL _ _ _ _ _ _ q22 q24 (@Cash.Proof.aj _ _ _ _)
        have q26 := Cash.L.posScaleD _ _ _ 1 q17 q25 (Cash.L.packD _ _ q21)
        have q27 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q26
        have q28 := @Cash.Proof.hpos (Obj.El q2) q6 (⟨69314719, 0, 0⟩) rfl
        have q29 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps) rfl
        have q30 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) q23 rfl
        have q31 := Cash.Proof.mulL _ _ _ _ _ _ q29 q30 (@Cash.Proof.aj _ _ _ _)
        have q32 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q33 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble _ _ _ 1 _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.mLeaf _ _ _ _ _ _ _ _ (@Cash.Proof.preB _ _ _ _ _ _ 1 1 (@Cash.Proof.epsL
          (Obj.El q2) q6 Cash.Proof.eps)) rfl)) q32
        have q34 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q6 q3) q33 (@Cash.Proof.aj _ _ _ _)
        have q36 := Cash.Proof.preB (hnatCast (Playhouse.n z)) _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps)
        have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
        have q38 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q37
        have q39 := @Cash.Proof.normAtom (Obj.El q2) q6 (Slot.b (s f))
        have q40 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (Slot.b (s f)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q41 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Slot.b (s f)) 1 Cash.Proof.eps))
        have q42 := Cash.Proof.normSub _ _ _ _ _ q38 (Cash.Proof.normNeg _ _ _ q39 q40) q41
        have q43 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q42 (And.left facts)
        have q46 := @Cash.Proof.hpos (Obj.El q2) q6 (⟨50000000, 0, 34657358⟩) rfl
        have q47 := @Cash.Proof.cLeaf (Obj.El q2) q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
        have q48 := @Cash.Proof.azl (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
        have q49 := Cash.L.log2Lower _ _ q18 (Cash.Proof.left0 _ _ _ _ _ q47 q48)
        have q50 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q51 := Cash.Proof.both _ _ _ _ _ _ _ q47 q50 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
        have q52 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps) rfl
        have q53 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q23 rfl
        have q54 := Cash.Proof.mulL _ _ _ _ _ _ q52 q53 (@Cash.Proof.aj _ _ _ _)
        have q55 := Cash.L.posScaleD _ _ _ 2 q46 q54 (Cash.L.negD _ _ 1 q51 (Cash.L.packD _ _ q49))
        have q56 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
        have q57 := Cash.Proof.both _ _ _ _ _ _ _ q10 q56 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
        have q58 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q57 q55)
        have q59 := @Cash.Proof.hpos (Obj.El q2) q6 (⟨69314718, 0, 0⟩) rfl
        have q60 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q6 Cash.Proof.eps) rfl
        have q61 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) q23 rfl
        have q62 := Cash.Proof.mulL _ _ _ _ _ _ q60 q61 (@Cash.Proof.aj _ _ _ _)
        have q63 := @Cash.Proof.normAtom (Obj.El q2) q6 (Slot.a (s f))
        have q64 := @Cash.Proof.cLeaf (Obj.El q2) q6 q7 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q65 := @Cash.Proof.ajs (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Slot.b (s f)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
        have q66 := Cash.Proof.normSub _ _ _ _ _ q39 (Cash.Proof.normNeg _ _ _ q63 q64) q65
        have q67 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q66 l
        have q68 := Cash.L.negD _ _ 1 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ q11 q40 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) (Cash.L.packD _ _ q67)
        have q69 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (Slot.b (s f)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q70 := Cash.Proof.both _ _ _ _ _ _ _ q64 q69 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
        have q71 := @Cash.L.unpackD (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q7) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Slot.b (s f)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ 2 q70 q68)
        have q72 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q58 q59 q62) q71 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _))
        have q73 := @Cash.Proof.aLeaf (Obj.El q2) q6 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 69314718, 0⟩) (⟨1, 0, 0⟩) rfl
        have q74 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)
        have q75 := @Cash.Proof.aj (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps))
        have q76 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q73 q74) q75
        have q77 := @Cash.Proof.cLeaf (Obj.El q2) q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
        have q78 := Cash.Proof.both _ _ _ _ _ _ _ q77 q69 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)
        have q79 := @Cash.Proof.azr (Obj.El q2) q6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q7)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)))
        have q82 := fun (q1 : (¬q3 ≤ hnatCast (Playhouse.n z) ^ 2 :)) => have q35 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q34 (Cash.Proof.negLE _ _ _ q1) :); have q44 := (Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _
          (Cash.L.packD _ _ q35)) (Cash.L.unpackD _ _ (Cash.L.packD _ _ q43)) (@Cash.Proof.right0 _ _ _ _ _ _ _ (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) :);
          have q45 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q27 q28 q31) q44 (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.aj _ _ _ _) (@Cash.Proof.aj _ _ _ _)
          (@Cash.Proof.aj _ _ _ _)) :); have q80 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q45 q72 (Cash.Proof.both _ _ _ _ _ _ _ q76 q78 q79) :); have q81 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q16 q80
          (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.both _ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) q64 (@Cash.Proof.azl (Obj.El q2) q6 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl
          (Obj.El q2) q6 Cash.Proof.z)) :); (Cash.Proof.hfalse q81 :)
        exact Classical.byContradiction q82)
     | (set_option backward.isDefEq.respectTransparency false in
        let q2 := fixed ℝ
        let q3 := Slot.b (s f)
        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q5 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q4 }
        have q6 := Cash.Proof.preB (hnatCast (Playhouse.n z)) _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps)
        have q7 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q6 rfl
        have q8 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q7
        let q9 := Slot.a (s f)
        let q10 := q9⁻¹
        let q11 := Cash.Proof.pre q10 1 Cash.Proof.eps
        have q12 := @Cash.Proof.cLeaf (Obj.El q2) q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q13 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q10) q12
        let q14 : (Obj.El q2) := Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps
        let q15 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
        have q16 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q14) q15
        have q17 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (Cash.Proof.normSub _ _ _ _ _ q8 q13 q16) (And.right facts)
        have q18 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨100000000, 0, 69314718⟩) rfl
        have q19 := @Cash.L.linkAtom (Obj.El q2) q5 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        let q20 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
        have q21 := @Cash.Proof.cLeaf (Obj.El q2) q5 q20 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q22 := @Cash.Proof.azr (Obj.El q2) q5 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
        have q23 := Cash.L.log2Upper _ _ q19 (Cash.Proof.left1 _ _ _ _ _ q21 q22)
        have q24 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q25 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q20) rfl
        have q26 := Cash.Proof.mulL _ _ _ _ _ _ q24 q25 (@Cash.Proof.aj _ _ _ _)
        have q27 := Cash.L.posScaleD _ _ _ 1 q18 q26 (Cash.L.packD _ _ q23)
        have q28 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q20)) Cash.Proof.Kind.gt q27
        have q29 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨69314719, 0, 0⟩) rfl
        have q30 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q31 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q20) rfl
        have q32 := Cash.Proof.mulL _ _ _ _ _ _ q30 q31 (@Cash.Proof.aj _ _ _ _)
        let q33 := Cash.Proof.pre (hlog q9) 1 Cash.Proof.eps
        have q34 := @Cash.Proof.cLeaf (Obj.El q2) q5 q33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q35 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q9)) q34
        let q36 := Cash.Proof.pre (hlog q10) 1 Cash.Proof.eps
        have q37 := @Cash.Proof.cLeaf (Obj.El q2) q5 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q38 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q10)) q37
        let q39 := Cash.Proof.leaf ⟨0, 1, 0⟩ q33
        let q40 := Cash.Proof.leaf ⟨0, 1, 0⟩ q36
        have q41 := Cash.Proof.normSub _ _ _ _ _ q35 q38 (@Cash.Proof.ajs (Obj.El q2) q5 q39 q40)
        have q42 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q41 (And.right (And.right (Cash.L.HRules.inv q9)))
        have q43 := @Cash.Proof.cLeaf (Obj.El q2) q5 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q44 := @Cash.Proof.cLeaf (Obj.El q2) q5 q33 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q45 := Cash.Proof.both _ _ _ _ _ _ _ q43 q44 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        let q46 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
        let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ q33
        have q48 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q46 q47) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q45 (Cash.L.packD _ _ q42))
        have q49 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q28 q29 q32) q48 (@Cash.Proof.both _ _ _ _ q46 q47 _ _ _ (@Cash.Proof.aj _ _ _ q46) (@Cash.Proof.aj _ _ _ q47) (@Cash.Proof.aj _ _ _ _))
        have q50 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨50000000, 0, 34657358⟩) rfl
        have q51 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
        have q52 := @Cash.Proof.azl (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ q20)
        have q53 := Cash.L.log2Lower _ _ q19 (Cash.Proof.left0 _ _ _ _ _ q51 q52)
        have q54 := @Cash.Proof.cLeaf (Obj.El q2) q5 q20 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q55 := Cash.Proof.both _ _ _ _ _ _ _ q51 q54 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q56 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q57 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q20) rfl
        have q58 := Cash.Proof.mulL _ _ _ _ _ _ q56 q57 (@Cash.Proof.aj _ _ _ _)
        have q59 := Cash.L.posScaleD _ _ _ 2 q50 q58 (Cash.L.negD _ _ 1 q55 (Cash.L.packD _ _ q53))
        have q60 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q61 := @Cash.Proof.cLeaf (Obj.El q2) q5 q20 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
        have q62 := Cash.Proof.both _ _ _ _ _ _ _ q60 q61 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q63 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q20)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q62 q59)
        have q64 := @Cash.Proof.hpos (Obj.El q2) q5 (⟨69314718, 0, 0⟩) rfl
        have q65 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q5 Cash.Proof.eps) rfl
        have q66 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q5 q20) rfl
        have q67 := Cash.Proof.mulL _ _ _ _ _ _ q65 q66 (@Cash.Proof.aj _ _ _ _)
        let q69 := Cash.Proof.pre (hlog q3) 1 Cash.Proof.eps
        let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q69
        have q71 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ q9 _ _ _ _ (@Cash.Proof.normAtom _ _ q9) (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z))
          (@Cash.Proof.azr _ _ _)) a
        let q72 := Cash.Proof.pre q9 1 Cash.Proof.eps
        have q73 := @Cash.Proof.cLeaf (Obj.El q2) q5 q72 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q74 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q9) q73
        have q75 := @Cash.Proof.ajs (Obj.El q2) q5 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q72)
        have q76 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 q3) q74 q75
        have q77 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q76 l
        have q78 := @Cash.Proof.cLeaf (Obj.El q2) q5 q72 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q79 := @Cash.Proof.cLeaf (Obj.El q2) q5 (Cash.Proof.pre q3 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q80 := Cash.Proof.both _ _ _ _ _ _ _ q78 q79 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q82 := fun (q68 : Cash.L.D (Cash.Proof.node q47 q70) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkGiven _ _ _ q9 _ q47 (@Cash.Proof.normAtom _ _ q9) (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q9)))
          (@Cash.L.linkGiven _ _ _ q3 _ _ (@Cash.Proof.normAtom _ _ q3) (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.left1 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azr _ _ _)) (@Cash.Proof.left1 _ _ q47 q70 _ _ q47
          (@Cash.Proof.cLeaf _ _ q69 _ _ rfl) (@Cash.Proof.azr _ _ q47)) 1 _ 2 _ (Cash.L.packD _ _ q71) (@Cash.L.topD _ _ _) (Cash.L.negD _ _ 1 q80 (Cash.L.packD _ _ q77)) q68 rfl
        have q83 := @Cash.Proof.cLeaf (Obj.El q2) q5 q69 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q84 := Cash.Proof.both _ _ _ _ _ _ _ q34 q83 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q85 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q39 (Cash.Proof.leaf ⟨1, 0, 0⟩ q69)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q84 (Cash.L.refute _ _ q82))
        have q86 := @Cash.Proof.cLeaf (Obj.El q2) q5 q14 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q87 := @Cash.Proof.cLeaf (Obj.El q2) q5 q69 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q88 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q3)) q87
        let q89 := Cash.Proof.leaf ⟨0, 1, 0⟩ q14
        have q90 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.normNeg _ _ _ q8 q86) q88 (@Cash.Proof.aj (Obj.El q2) q5 q89 q70)
        have q92 := @Cash.Proof.cLeaf (Obj.El q2) q5 q14 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q93 := Cash.Proof.both _ _ _ _ _ _ _ q92 q83 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q94 := Cash.Proof.both _ _ _ _ _ _ _ q86 q87 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        let q99 := Cash.Proof.leaf ⟨1, 0, 0⟩ q11
        have q100 := And.right (@Cash.Rules.inv_rule (Obj.El q2) q5 q9)
        have q102 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q103 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther _ _ q9 q9 _ q99 (@Cash.Proof.normAtom (Obj.El q2) q5 q9) (@Cash.Proof.normAtom (Obj.El q2) q5 q9) (@Cash.Proof.normAtom (Obj.El q2) q5 q10)) q102 (@Cash.Proof.azr
          (Obj.El q2) q5 q99)
        have q110 := fun (q107 : q9 ≤ 0) => have q108 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub _ _ _ q9 _ _ _ (@Cash.Proof.normZero (Obj.El q2) q5) q74 (@Cash.Proof.azl _ _ _)) q107 :);
          have q109 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q108) (@Cash.L.negD _ _ _ _ 1 q73 (Cash.L.packD _ _ q71)) :); (Cash.L.botD _ q109 :)
        have q111 := fun (q98 : Cash.L.D q99 6) => have q106 := (fun (q101 : 0 < q9⁻¹) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q103 q101 :); have q105 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q104) q98 :);
          (Cash.L.botD _ q105 :) :); (Or.elim (And.left (And.right q100)) q106 q110 :)
        have q113 := fun (q97 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q46) q15) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkGiven _ _ _ q10 _ q46 (@Cash.Proof.normAtom (Obj.El q2) q5 q10)
          (@Cash.Proof.normAtom (Obj.El q2) q5 (hlog q10))) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.left0 _ _ _ _ q46 _ _ (@Cash.Proof.left1 _ _ _ q40 q46 _ _ q43
          (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) (Cash.L.refute _ _ q111) (@Cash.L.negD _ _ _ _ 1 (@Cash.Proof.both _ _ _ q15 _ q99 _ _ _ (@Cash.Proof.both _ _ _ q46 _ q40 _ _ _ q60 q37 (@Cash.Proof.azl
          (Obj.El q2) q5 Cash.Proof.z)) (@Cash.Proof.cLeaf _ _ q11 _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) q97)
        have q114 := Cash.Proof.both _ _ _ _ _ _ _ q60 q37 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q115 := @Cash.Proof.cLeaf (Obj.El q2) q5 q11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q116 := Cash.Proof.both _ _ _ _ _ _ _ q114 q115 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)
        have q117 := @Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q40) q99) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q116 (Cash.L.refute _ _ q113))
        have q119 := Cash.Proof.right0 _ _ _ _ _ q87 (@Cash.Proof.azl (Obj.El q2) q5 q99)
        have q120 := Cash.Proof.left1 _ _ _ _ _ q119 (@Cash.Proof.aj (Obj.El q2) q5 q39 q99)
        let q121 := Cash.Proof.node q39 q99
        have q122 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q89) q40) q121
        have q124 := @Cash.Proof.aLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨0, 69314718, 0⟩) (⟨0, 1, 0⟩) (⟨0, 69314719, 0⟩) rfl
        have q125 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) q89
        let q126 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) q89
        have q127 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q89 (Cash.Proof.leaf ⟨0, 69314718, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) q126 q124 q125
        have q128 := Cash.Proof.right0 _ _ _ _ _ q127 (@Cash.Proof.aj (Obj.El q2) q5 q126 q40)
        let q129 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q20
        have q130 := @Cash.Proof.aj (Obj.El q2) q5 (Cash.Proof.node q126 q40) (Cash.Proof.node q129 q121)
        have q131 := Cash.Proof.both _ _ _ _ _ _ _ q128 (@Cash.Proof.aj (Obj.El q2) q5 q129 q121) q130
        have q133 := @Cash.Proof.cLeaf (Obj.El q2) q5 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 69314719, 0⟩) rfl
        have q134 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 69314719, 0⟩ Cash.Proof.eps) q89 (Cash.Proof.leaf ⟨69314719, 0, 0⟩ Cash.Proof.eps) Cash.Proof.z q89 q133 (@Cash.Proof.azl (Obj.El q2) q5 q89)
        have q135 := @Cash.Proof.both (Obj.El q2) _ (Cash.Proof.leaf ⟨69314719, 0, 0⟩ Cash.Proof.eps) q46 q126 q40 q89 Cash.Proof.z q89 q134 q37 (@Cash.Proof.azr (Obj.El q2) q5 q89)
        have q136 := @Cash.Proof.cLeaf (Obj.El q2) q5 q20 (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
        have q137 := Cash.Proof.right0 _ _ _ _ _ q34 (@Cash.Proof.azl (Obj.El q2) q5 q99)
        have q138 := Cash.Proof.both _ _ _ _ _ _ _ q136 q137 (@Cash.Proof.azl (Obj.El q2) q5 q99)
        have q139 := Cash.Proof.both _ _ _ _ _ _ _ q135 q138 (@Cash.Proof.aj (Obj.El q2) q5 q89 q99)
        have q142 := fun (q1 : (¬-hnatCast (Playhouse.n z) ^ 2 ≤ hlog q3 :)) => have q91 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q90 (Cash.Proof.negLE _ _ _ q1) :); have q95 := (Cash.L.negD _ _ 2 q94 (Cash.L.negD _ _ 1 q93
          (Cash.L.packD _ _ q91)) :); have q96 := (@Cash.L.unpackD (Obj.El q2) q5 (Cash.Proof.node q89 q70) Cash.Proof.Kind.gt q95 :); have q118 := (Cash.Proof.hadd _ _ _ _ _ q96 q117 (@Cash.Proof.both _ _ q89 q70 _ q99 _ _ _
          (@Cash.Proof.right0 _ _ _ q40 q89 _ _ (@Cash.Proof.ajs _ _ q89 _) (@Cash.Proof.aj _ _ _ q40)) (@Cash.Proof.aj _ _ q70 q99) (@Cash.Proof.aj _ _ _ _)) :); have q123 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q85 q118
          (Cash.Proof.right1 _ _ _ _ _ q120 q122) :); have q132 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ (Cash.Proof.hmul _ _ _ _ _ q63 q64 q67) q123 q131 :);
          have q140 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q49 q132 q139 :); have q141 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q17)) q140
          (@Cash.Proof.both _ _ _ q15 q89 q99 _ _ _ q86 q115 (@Cash.Proof.azl (Obj.El q2) q5 Cash.Proof.z)) :); (Cash.Proof.hfalse q141 :)
        exact Classical.byContradiction q142)
     | (set_option backward.isDefEq.respectTransparency false in
        let q2 := fixed ℝ
        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
        let q4 : (Cash.Proof.Setup (Obj.El q2)) := { f := instFieldHy, o := instLinearOrderHy, h := q3 }
        have q5 := Cash.Proof.preB (hnatCast (Playhouse.n z)) _ _ _ 1 1 (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps)
        have q6 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
        have q7 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Cash.Proof.normAtom _ _ _)) q6
        have q8 := @Cash.Proof.normAtom (Obj.El q2) q4 (Slot.b (s f))
        let q9 := Cash.Proof.pre (Slot.b (s f)) 1 Cash.Proof.eps
        have q10 := @Cash.Proof.cLeaf (Obj.El q2) q4 q9 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q11 : (Obj.El q2) := Cash.Proof.pre (hnatCast (Playhouse.n z)) 2 Cash.Proof.eps
        have q12 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q11) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)
        have q13 := Cash.Proof.normSub _ _ _ _ _ q7 (Cash.Proof.normNeg _ _ _ q8 q10) q12
        have q14 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q13 (And.left facts)
        have q15 := @Cash.Proof.hpos (Obj.El q2) q4 (⟨100000000, 0, 69314718⟩) rfl
        have q16 := @Cash.L.linkAtom (Obj.El q2) q4 Cash.L.HRules.hyperLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
        let q17 : (Obj.El q2) := Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps
        have q18 := @Cash.Proof.cLeaf (Obj.El q2) q4 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q19 := @Cash.Proof.azr (Obj.El q2) q4 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
        have q20 := Cash.L.log2Upper _ _ q16 (Cash.Proof.left1 _ _ _ _ _ q18 q19)
        have q21 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
        have q22 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q17) rfl
        have q23 := Cash.Proof.mulL _ _ _ _ _ _ q21 q22 (@Cash.Proof.aj _ _ _ _)
        have q24 := Cash.L.posScaleD _ _ _ 1 q15 q23 (Cash.L.packD _ _ q20)
        have q25 := @Cash.L.unpackD (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ q17)) Cash.Proof.Kind.gt q24
        have q26 := @Cash.Proof.hpos (Obj.El q2) q4 (⟨69314719, 0, 0⟩) rfl
        have q27 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨69314719, 0, 0⟩) (⟨69314719, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
        have q28 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨69314719, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q17) rfl
        have q29 := Cash.Proof.mulL _ _ _ _ _ _ q27 q28 (@Cash.Proof.aj _ _ _ _)
        let q31 := Cash.Proof.pre (hlog (Slot.b (s f))) 1 Cash.Proof.eps
        let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
        have q33 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub _ _ _ _ _ _ _ q8 (@Cash.Proof.normNeg _ _ _ _ _ (@Cash.Proof.normZero _ _) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.azr _ _ _)) b
        have q34 := @Cash.Proof.cLeaf (Obj.El q2) q4 q9 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q35 := @Cash.Proof.cLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q36 := @Cash.Proof.cLeaf (Obj.El q2) q4 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q37 := Cash.Proof.both _ _ _ _ _ _ _ q35 q36 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
        have q38 := Cash.Proof.both _ _ _ _ _ _ _ q37 q34 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
        have q40 := fun (q30 : Cash.L.D (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) q32) (Cash.Proof.leaf ⟨0, 1, 0⟩ q9)) 1) => Cash.L.tangentWeak _ _ _ _ (@Cash.L.linkGiven _ _ _ _ _ q32 q8
          (@Cash.Proof.normAtom _ _ _)) (@Cash.Proof.left0 _ _ _ _ _ _ _ (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl _ _ _)) (@Cash.Proof.left0 _ _ _ _ q32 _ _ (@Cash.Proof.left1 _ _ _ _ q32 _ _ (@Cash.Proof.cLeaf _ _ q31 _ _ rfl)
          (@Cash.Proof.azr _ _ _)) (@Cash.Proof.aj _ _ _ _)) (Cash.L.packD _ _ q33) (Cash.L.negD _ _ _ q38 q30)
        let q41 := Cash.Proof.leaf ⟨0, 1, 0⟩ q31
        let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q9
        have q43 := @Cash.L.unpackD (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41) q42) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q38 (Cash.L.refute _ _ q40))
        have q44 := @Cash.Proof.aLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨69314719, 0, 0⟩) (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) rfl
        let q45 : (Obj.El q2) := Cash.Proof.leaf ⟨69314718, 0, 0⟩ Cash.Proof.eps
        have q46 := @Cash.Proof.right0 (Obj.El q2) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q41 (Cash.Proof.leaf ⟨69314719, 0, 0⟩ Cash.Proof.eps) q45 (Cash.Proof.node q45 q41) q44 (@Cash.Proof.aj (Obj.El q2) q4 q45 q41)
        let q47 := Cash.Proof.leaf ⟨0, 100000000, 0⟩ q17
        let q48 := Cash.Proof.node q47 q42
        have q49 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q45 q41) q48
        have q50 := Cash.Proof.both _ _ _ _ _ _ _ q46 (@Cash.Proof.aj (Obj.El q2) q4 q47 q42) q49
        have q51 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q25 q26 q29) q43 q50
        have q52 := @Cash.Proof.normAtom (Obj.El q2) q4 (hlog (Slot.b (s f)))
        have q53 := @Cash.Proof.cLeaf (Obj.El q2) q4 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        let q54 := Cash.Proof.leaf ⟨0, 1, 0⟩ q11
        have q55 := Cash.Proof.normSub _ _ _ _ _ q52 (Cash.Proof.normNeg _ _ _ q7 q53) (@Cash.Proof.aj (Obj.El q2) q4 q32 q54)
        have q57 := @Cash.Proof.cLeaf (Obj.El q2) q4 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
        have q58 := @Cash.Proof.right0 (Obj.El q2) _ q32 q54 q41 Cash.Proof.z q54 q57 (@Cash.Proof.azl (Obj.El q2) q4 q54)
        have q59 := @Cash.Proof.left1 (Obj.El q2) _ q45 q41 (Cash.Proof.node q32 q54) q54 (Cash.Proof.node q45 q54) q58 (@Cash.Proof.aj (Obj.El q2) q4 q45 q54)
        have q60 := @Cash.Proof.aj (Obj.El q2) q4 (Cash.Proof.node q45 q54) q48
        have q62 := @Cash.Proof.hpos (Obj.El q2) q4 (⟨50000000, 0, 34657358⟩) rfl
        have q63 := @Cash.Proof.cLeaf (Obj.El q2) q4 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
        have q64 := @Cash.Proof.azl (Obj.El q2) q4 (Cash.Proof.leaf ⟨1, 0, 0⟩ q17)
        have q65 := Cash.L.log2Lower _ _ q16 (Cash.Proof.left0 _ _ _ _ _ q63 q64)
        have q66 := @Cash.Proof.cLeaf (Obj.El q2) q4 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
        have q67 := Cash.Proof.both _ _ _ _ _ _ _ q63 q66 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
        have q68 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
        have q69 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q17) rfl
        have q70 := Cash.Proof.mulL _ _ _ _ _ _ q68 q69 (@Cash.Proof.aj _ _ _ _)
        have q71 := Cash.L.posScaleD _ _ _ 2 q62 q70 (Cash.L.negD _ _ 1 q67 (Cash.L.packD _ _ q65))
        have q72 := @Cash.Proof.cLeaf (Obj.El q2) q4 q17 (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
        have q73 := Cash.Proof.both _ _ _ _ _ _ _ q35 q72 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)
        have q74 := @Cash.L.unpackD (Obj.El q2) q4 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ q17)) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q73 q71)
        have q75 := @Cash.Proof.hpos (Obj.El q2) q4 (⟨69314718, 0, 0⟩) rfl
        have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨69314718, 0, 0⟩) (⟨0, 69314718, 0⟩) (@Cash.Proof.epsL (Obj.El q2) q4 Cash.Proof.eps) rfl
        have q77 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨69314718, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR (Obj.El q2) q4 q17) rfl
        have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj _ _ _ _)
        have q81 := fun (q1 : (¬hlog (Slot.b (s f)) ≤ hnatCast (Playhouse.n z) ^ 2 :)) => have q56 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q55 (Cash.Proof.negLE _ _ _ q1) :);
          have q61 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q51 (Cash.L.unpackD _ _ (Cash.L.packD _ _ q56)) (Cash.Proof.left0 _ _ _ _ _ q59 q60) :); have q79 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q61
          (Cash.Proof.hmul _ _ _ _ _ q74 q75 q78) (@Cash.Proof.both _ _ _ q48 _ _ q54 q42 _ (@Cash.Proof.left0 _ _ q45 q54 _ _ q54 (@Cash.Proof.cLeaf _ _ _ _ _ rfl) (@Cash.Proof.azl (Obj.El q2) q4 q54))
          (@Cash.Proof.left0 _ _ q47 q42 _ _ q42 (@Cash.Proof.cLeaf _ _ q17 _ _ rfl) (@Cash.Proof.azl _ _ q42)) (@Cash.Proof.aj _ _ q54 q42)) :); have q80 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.L.unpackD _ _
          (Cash.L.packD _ _ q14)) q79 (@Cash.Proof.both _ _ _ _ q54 q42 _ _ _ q53 q34 (@Cash.Proof.azl (Obj.El q2) q4 Cash.Proof.z)) :); (Cash.Proof.hfalse q80 :)
        exact Classical.byContradiction q81))

theorem Fit.box : (Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Production) × Flyer (delta% ρ.2).toScenery) (fun ρ => Flyer.Box (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer (delta% ρ.2).toScenery)
  (Playhouse.Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) f)) := by
  have g := h.logs
  have u := h.widths
  have m : (f.s.m z.n : ℝˢ) ≤ (z.n : ℝˢ)^2 := by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (Slot.m (s f) (Playhouse.n z))
     let q3 : (Hy ℝ) := hnatCast (Playhouse.n z) ^ 2
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := Slot.t (s f)
     let q9 := Playhouse.bar z ^ 2
     have q10 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     let q11 := Tropic.Step.one q6
     have q12 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q11) (@Iff.refl _) (Q_gap q10)
     let q13 := (Playhouse.high z).toSettings
     let q14 := Scale.v q13.h
     have q15 := Tropic.Step.cmp_link q6 q14 (Q 400000000) q11 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
     let q16 := Scale.v q13.sharp
     let q17 := q13.bar
     let q18 := hnatCast (Playhouse.n z) * q8
     let q19 : (Tropic.Basis q6) := { base := 43, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q9) fun h => q9) (Tropic.fork q6 2 (fun h => q8) (Tropic.fork q6 3 (fun h => q11)
                                        fun h => q14))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q14) fun h => q16) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q16) (Tropic.fork q6 8 (fun h =>
                                        hnatCast q13.T ^ 4) fun h => hnatCast (Playhouse.n z))))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => q3) fun h => q17) (Tropic.fork q6 12 (fun h => q18) (Tropic.fork q6 13
       (fun h => hnatCast q13.T) fun h => Tropic.Step.cost q6 (Scale.v StageSize.R)))) (Tropic.fork q6 17 (Tropic.fork q6 15 (fun h => Scale.v StageSize.R) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 q17 (Scale.v StageSize.R)) fun h =>
       Tropic.Op.sub q6 q2 q3)) (Tropic.fork q6 18 (fun h => q2) (Tropic.fork q6 19 (fun h => q18 + 1) fun h => Tropic.Op.sub q6 (q18 + 1) q2)))) }
     have q20 := Tropic.spot_intro q6 q19 5 (Tropic.Step.cost q6 q14) 43 rfl rfl
     let q21 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v StageSize.R) q14) q16
     have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q21)
     have q23 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q22)
     have q24 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) q14 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q13))
     have q25 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q19 4 q14 43 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q6 q21)
     have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 3 q11 43 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q23 _ q25)
     have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 _ 43 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q15 _ q26
       (@Tropic.checked q6 q19 _ 43 rfl rfl)
     have q28 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q16 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q13)))
     have q29 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl)
     have q30 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q19 7 _ 43 rfl rfl) (@Tropic.Mag.rightMark q6 q21 _ q16 (Tropic.Mag.rootMark q6 q21))
     have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q13))
     have q32 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q19 6 q16 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 7 _ 43 rfl rfl) (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q31) (Tropic.Mag.twoMark q6 q21)
     have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q29) _ (Tropic.Mag.plus _ _ _ _ q30 _ q32)
     have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl) _ _ (Tropic.spot_intro q6 q19 6 q16 43 rfl rfl) q28 q15 _ q33 (@Tropic.checked q6 q19 _ 43 rfl rfl)
     have q35 := Tropic.spot_intro q6 q19 9 (hnatCast (Playhouse.n z)) 43 rfl rfl
     have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q16 (hnatCast q13.T) q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q13))
     have q39 := fun (q36 : (Tropic.Good q6 false false (hnatCast q13.T ^ 4) :)) => have q38 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q13.T ^ 4) :) (Tropic.Good q6 false false (hnatCast q13.T))
       (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q36 :); (Tropic.Step.cmp_z _ _ _ _ q37 q38 :)
     have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q29) 4
     have q41 := @Iff.mp _ (¬Tropic.Cmp q6 q16 (hnatCast (Playhouse.n z)) (hnatCast q13.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q13))
     have q42 := Tropic.Mag.ofPow _ _ _ _ q35 _ _ (Tropic.spot_intro q6 q19 10 q3 43 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q41)
     have q43 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q42)
     have q44 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q13.u) q17 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q13))
     have q45 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q19 11 q17 43 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q9 43 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q44)
     let q47 := Tropic.Step.zero q6
     have q49 := fun (q46 : Tropic.Good q6 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q47 q8) (Slot.t_pos (s f)) (Tropic.Step.of_zero q6 q8 true q46)
     have q50 := Tropic.Step.prod_nz q6 (hnatCast (Playhouse.n z)) q8 q18 rfl (Tropic.Step.cmp_z _ _ _ _ q41) q49
     have q51 := Tropic.Mag.ofMul _ _ _ _ q35 _ _ (Tropic.spot_intro q6 q19 2 q8 43 rfl rfl) _ _ (Tropic.spot_intro q6 q19 12 q18 43 rfl rfl) rfl q50
     have q52 := Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofPow q6 q19 _ _ (@Tropic.spot_intro q6 q19 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 8 _ 43 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q6 q16 _ q11 q37)))
     have q53 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q51) _ q52
     have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q45) _ q53
     have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q43) _ q54
     have q56 := Tropic.spot_intro q6 q19 14 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 43 rfl rfl
     have q57 := Tropic.Mag.marked _ _ _ _ _ q56 (Tropic.Mag.leftMark _ _ _ _ q22)
     have q58 := Tropic.spot_intro q6 q19 15 (Scale.v StageSize.R) 43 rfl rfl
     have q60 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q17 _) (@And.left _ _ (@Playhouse.facts z)))
     have q61 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q19 16 _ 43 rfl rfl) q60
     have q64 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q13)))
     have q65 := @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q47 q17) q64
     have q67 := fun (q59 : ¬Tropic.Promo q6 true q17 (Scale.v StageSize.R)) => have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q58 q59) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 43 16))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q19 _ q17 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 16 _ 43 rfl rfl) _ _ q58 q17 _
       (Tropic.spot_intro q6 q19 11 q17 43 rfl rfl) (@Tropic.Op.subRow q6 q17 _))) _ q62 :); (Tropic.Lin.finish q6 q19 true q17 true (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro q6 q19 11 q17 43 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 43 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 43 16))))) q63 0 (@Tropic.checked q6 q19 _ 43 rfl rfl) q65 :)
     have q68 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67)
     have q69 := Tropic.Step.cmp_link _ q7 _ _ q68 (Tropic.Step.cmp_z _ _ _ _ q44)
     have q70 := Tropic.Mag.weak _ _ _ q7 _ _ q58 _ _ q56 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q69 (Tropic.Mag.twoMark q6 q21)
     have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q70 2) _ (@Tropic.Mag.times q6 q19 q21 _ (@Tropic.Mag.strong q6 q19 q21 q16 q11 _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl) _ _
       (@Tropic.spot_intro q6 q19 13 _ 43 rfl rfl) q37 q15) 4)
     have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q57 2) _ q71
     have q74 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q19 q18 _ (Tropic.spot_intro q6 q19 12 q18 43 rfl rfl) q11 _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 19 _ 43 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 20 _ 43 rfl rfl) q2 _ (@Tropic.spot_intro q6 q19 18 q2 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 19 _ 43 rfl rfl) (@Tropic.Op.subRow q6 _ q2)))
     have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q19 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 17 _ 43 rfl rfl) q3 _ (Tropic.spot_intro q6 q19 10 q3 43 rfl rfl) q2 _ (@Tropic.spot_intro q6 q19 18 q2 43 rfl rfl)
       (@Tropic.Op.subRow q6 q2 q3))) _ q74
     have q77 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q29) 7
     have q78 := Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q6 q19 _ (@Tropic.Mag.ofPow q6 q19 _ _ (@Tropic.spot_intro q6 q19 13 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 8 _ 43 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q6 q16 _ q11 q37)))
     have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q19 q16 _ (Tropic.Mag.negUnit _ _ _ q42)) _ (Tropic.Mag.times _ _ _ _ q78 2)
     have q82 := fun (q80 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_z _ _ _ _ q41 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 1 rfl) q80)
     have q88 := fun (q76 : Tropic.Cmp q6 q7 q3 q11) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 10 q3 43 rfl rfl) _ _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl) q76 q82 (Tropic.Mag.twoMark q6 q16) :);
       have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q19 q16 _ (@Tropic.Mag.strong q6 q19 q16 q16 q11 _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl) _ _ (@Tropic.spot_intro q6 q19 13 _ 43 rfl rfl) q37 q15) 8) _ q83 :);
       have q85 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 q19 q16 q16 _ _ (@Tropic.spot_intro q6 q19 8 _ 43 rfl rfl) _ _ q35 q41 q39) _ q84 :); have q86 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q79) _ q85 :);
       have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q19 8 _ 43 rfl rfl) _ _ q35 q41 q39 _ q86 (@Tropic.checked q6 q19 _ 43 rfl rfl) :); (Tropic.Mag.finish _ _ q87 :)
     have q89 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 3 q11 43 rfl rfl) q88
     have q90 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q89
     have q98 := fun (q96 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (q18 + 1) q2)) => Iff.mp (@Tropic.Op.ltNot q6 q2 _) (@And.right _ _ (@Slot.m_bounds _ _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q2) (@Tropic.Step.sign_cover q6 _ q96))
     have q99 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q19 20 _ 43 rfl rfl) (Classical.byContradiction q98)
     have q104 := fun (q102 : Tropic.Good q6 true true q3) => Tropic.Step.cmp_z _ _ _ _ q41 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q6 _ q3 1 rfl) (@Tropic.Step.sign_zero q6 q3 (@Tropic.Step.pow_even q6 _ q3 1 rfl) q102))
     have q115 := And.left (@And.right _ _ (@And.right _ _ (@span z f h)))
     have q116 := @Iff.mp (q8 ≤ Playhouse.master z) (Tropic.Good q6 true true (Tropic.Op.sub q6 q8 q9)) (Tropic.Op.leSub q6 q8 q9) q115
     have q117 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q6 q19 0 _ 43 rfl rfl) q116
     have q119 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.radd q6 q19 _ _ (@Tropic.spot_intro q6 q19 0 _ 43 rfl rfl) q9 _ (Tropic.spot_intro q6 q19 1 q9 43 rfl rfl) q8 _ (Tropic.spot_intro q6 q19 2 q8 43 rfl rfl)
       (@Tropic.Op.subRow q6 q8 q9))
     have q121 := fun (q1 : ¬q2 ≤ q3) => have q93 := (fun (q91 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q2 q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q2 q3) (@Tropic.Step.sign_cover q6 _ q91)) :);
       have q94 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q19 17 _ 43 rfl rfl) (Classical.byContradiction q93) :); have q106 := (fun (q73 : ¬Tropic.Cmp q6 q7 q3 q18) => have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q6 q19 12 q18 43 rfl rfl) q73 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) q95 (Tropic.Pack.spot (Nat.pow 43 20)) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 43 17)) q94 _ q100 :); (Tropic.Lin.finish q6 q19 true q3 true (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro q6 q19 10 q3 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 18))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 12)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 20))
       (Tropic.Pack.spot (Nat.pow 43 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 19))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.spot (Nat.pow 43 20))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q101) 0 (@Tropic.checked q6 q19 _ 43 rfl rfl) q104 :) :); have q107 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q19 10 q3 43 rfl rfl) _ _ (Tropic.spot_intro q6 q19 12 q18 43 rfl rfl) (Classical.byContradiction q106) q82 (Tropic.Mag.twoMark q6 q21) :); have q113 := (fun (q4 : Tropic.Cmp q6 q7 q8 q9) =>
       have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q19 2 q8 43 rfl rfl) _ _ (Tropic.spot_intro q6 q19 1 q9 43 rfl rfl) q4 q49 (Tropic.Mag.twoMark q6 q21) :); have q109 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.times q6 q19 q21 _ (@Tropic.Mag.weak q6 q19 q21 q7 q17 _ (Tropic.spot_intro q6 q19 11 q17 43 rfl rfl) _ _ q58 q68 (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q6 q21)) 2) _
       (Tropic.Mag.plus _ _ _ _ q107 _ q108) :); have q110 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q72 _ q109) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q19 8 _ 43 rfl rfl) _ _ q35
       (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q13))) q39 _ q110 (@Tropic.checked q6 q19 _ 43 rfl rfl) :); have q112 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q34) q111 :);
       (Tropic.Mag.finish _ _ q112 :) :); have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q19 1 q9 43 rfl rfl) q113 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 43 1))) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))) q117 :); (Tropic.Lin.finish q6 q19 true q8 true (Tropic.Pack.spot (Nat.pow 43 2)) (@Tropic.spot_intro _ _ 2 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))
                                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q119 _ q118) 0 (@Tropic.checked q6 q19 _ 43 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q47 q8) (Slot.t_pos (s f))) :)
     exact Classical.byContradiction q121)
  have p (j) : NF.total (f.A j) < (z.n : ℝˢ)^2 := by
    have l := h.price j
    unfold Params.priceB at l
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (Playhouse.high z).toSettings
     let q3 := NF.total (ieval (A f) j)
     let q4 : (Hy ℝ) := hnatCast (Playhouse.n z)
     let q5 := q4 ^ 2
     have q6 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) (Q 400000000) q9) (@Iff.refl _) (Q_gap q6)
     let q11 := Scale.v q2.h
     have q12 := Tropic.Step.cmp_link q8 q11 (Q 400000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q13 := Scale.v q2.sharp
     let q14 := Tropic.Op.inv q8 q4
     let q15 := q3 / hnatCast q2.n
     let q16 := q2.bar
     let q17 : (Tropic.Basis q8) := { base := 45, env := Tropic.fork q8 8 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q11) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 q11) fun h => q13))
                                        (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Tropic.Step.cost q8 q13) fun h => hnatCast q2.T ^ 4) (Tropic.fork q8 6 (fun h => q4) (Tropic.fork q8 7 (fun h => q5) fun h => q14)))) (Tropic.fork q8 13
       (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q3) fun h => q15) (Tropic.fork q8 11 (fun h => q16) (Tropic.fork q8 12 (fun h => Playhouse.bar z ^ 2) fun h => hnatCast q2.T))) (Tropic.fork q8 15 (Tropic.fork q8 14 (fun h =>
       Tropic.Step.cost q8 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q8 16 (fun h => Tropic.Op.sub q8 q5 q3) (Tropic.fork q8 17 (fun h => Tropic.Op.sub q8 q16 (Scale.v StageSize.R)) fun h => Tropic.Op.sub q8 q15
       (Playhouse.bar z ^ 2))))) }
     have q18 := Tropic.spot_intro q8 q17 2 (Tropic.Step.cost q8 q11) 45 rfl rfl
     let q19 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v StageSize.R) q11) q13
     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q19)
     have q21 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q20)
     have q22 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v StageSize.R) q11 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
     let q23 := Tropic.Step.two q8
     have q24 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q17 1 q11 45 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q8 q11) (Tropic.Step.cmp_z _ _ _ _ q22) (Tropic.Mag.twoMark q8 q19)
     have q25 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 45 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q24)
     have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q12 _ q25
       (@Tropic.checked q8 q17 _ 45 rfl rfl)
     have q27 := @Iff.mp _ (¬Tropic.Cmp q8 q11 q13 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q2)))
     have q28 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q17 0 q9 45 rfl rfl)
     have q29 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q17 4 _ 45 rfl rfl) (@Tropic.Mag.rightMark q8 q19 _ q13 (Tropic.Mag.rootMark q8 q19))
     have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q13 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
     have q31 := Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q17 3 q13 45 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 4 _ 45 rfl rfl) (Tropic.Step.cost_lb q8 q13) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q8 q19)
     have q32 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q28) _ (Tropic.Mag.plus _ _ _ _ q29 _ q31)
     have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q17 0 q9 45 rfl rfl) _ _ (Tropic.spot_intro q8 q17 3 q13 45 rfl rfl) q27 q12 _ q32 (@Tropic.checked q8 q17 _ 45 rfl rfl)
     have q35 := @Iff.mp _ (¬Tropic.Cmp q8 q13 (hnatCast q2.T) q9) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
     have q37 := fun (q34 : (Tropic.Good q8 false false (hnatCast q2.T ^ 4) :)) => have q36 := (@Iff.mp (Tropic.Good q8 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q8 false false (hnatCast q2.T))
       (@Tropic.Step.pow_zero_link q8 _ _ 3 rfl) q34 :); (Tropic.Step.cmp_z _ _ _ _ q35 q36 :)
     have q38 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q28) 4
     have q39 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q4 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
     have q40 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q17 6 q4 45 rfl rfl) _ _ (Tropic.spot_intro q8 q17 7 q5 45 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q39)
     have q41 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q40)
     have q42 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q17 6 q4 45 rfl rfl) _ _ (Tropic.spot_intro q8 q17 8 q14 45 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q39)
     have q43 := Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.ofUnit _ _ q19 _ q42)
     have q55 := fun (q53 : Tropic.Good q8 true true q5) => Tropic.Step.cmp_z _ _ _ _ q39 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q4 q5 1 rfl) (@Tropic.Step.sign_zero q8 q5 (@Tropic.Step.pow_even q8 q4 q5 1 rfl) q53))
     have q61 := fun (q59 : Tropic.Good q8 false false q5) => Tropic.Step.cmp_z _ _ _ _ q39 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q4 q5 1 rfl) q59)
     have q64 := fun (q62 : Tropic.Good q8 false false q14) => Tropic.Step.cmp_z _ _ _ _ q39 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q4 q14 rfl _ _) q62)
     have q68 := Tropic.spot_intro q8 q17 12 (Playhouse.bar z ^ 2 :) 45 rfl rfl
     have q69 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q16 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
     have q70 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q17 11 q16 45 rfl rfl) _ _ q68 _ rfl (Tropic.Step.cmp_z _ _ _ _ q69)
     have q71 := Tropic.Mag.ofUnit _ _ q19 _ (@Tropic.Mag.negUnit q8 q17 _ (@Tropic.Mag.ofPow q8 q17 _ _ (@Tropic.spot_intro q8 q17 13 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 5 _ 45 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q8 q13 _ q9 q35)))
     have q72 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q70) _ q71
     have q74 := Tropic.spot_intro q8 q17 14 (Tropic.Step.cost q8 (Scale.v StageSize.R)) 45 rfl rfl
     have q75 := Tropic.Mag.marked _ _ _ _ _ q74 (Tropic.Mag.leftMark _ _ _ _ q20)
     have q76 := Tropic.spot_intro q8 q17 15 (Scale.v StageSize.R) 45 rfl rfl
     have q78 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q16 _) (@And.left _ _ (@Playhouse.facts z)))
     have q79 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q8 q17 17 _ 45 rfl rfl) q78
     let q82 := Tropic.Step.zero q8
     have q83 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q84 := @Iff.mp (0 < q16) (¬Tropic.Good q8 true true q16) (Tropic.Op.ltNot q8 q82 q16) q83
     have q86 := fun (q77 : ¬Tropic.Promo q8 true q16 (Scale.v StageSize.R)) => have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q76 q77) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 45 17))) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q17 _ q16 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 17 _ 45 rfl rfl) _ _ q76 q16 _
       (Tropic.spot_intro q8 q17 11 q16 45 rfl rfl) (@Tropic.Op.subRow q8 q16 _))) _ q80 :); (Tropic.Lin.finish q8 q17 true q16 true (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.spot_intro q8 q17 11 q16 45 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 17)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 45 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 45 17))))) q81 0 (@Tropic.checked q8 q17 _ 45 rfl rfl) q84 :)
     have q87 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
     have q88 := Tropic.Step.cmp_link _ q23 _ _ q87 (Tropic.Step.cmp_z _ _ _ _ q69)
     have q89 := Tropic.Mag.weak _ _ _ q23 _ _ q76 _ _ q74 (Tropic.Step.cost_lb q8 (Scale.v StageSize.R)) q88 (Tropic.Mag.twoMark q8 q19)
     have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q89 2) _ (@Tropic.Mag.times q8 q17 q19 _ (@Tropic.Mag.strong q8 q17 q19 q13 q9 _ (Tropic.spot_intro q8 q17 0 q9 45 rfl rfl) _ _
       (@Tropic.spot_intro q8 q17 13 _ 45 rfl rfl) q35 q12) 4)
     have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q75 2) _ q90
     have q94 := Tropic.spot_intro q8 q17 18 (Tropic.Op.sub q8 q15 (Playhouse.bar z ^ 2) :) 45 rfl rfl
     have q95 := @Iff.mp (q15 ≤ Playhouse.master z) (Tropic.Good q8 true true (Tropic.Op.sub q8 q15 (Playhouse.bar z ^ 2)) :) (Tropic.Op.leSub q8 q15 (Playhouse.bar z ^ 2 :)) l
     have q104 := fun (q102 : ¬Tropic.Good q8 true false q14) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q2.n) 0) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q82 q4) (@And.left _ _ (@Settings.on_n q2)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q8 q4 q14 rfl _ _) (@Tropic.Step.sign_cover q8 q14 q102))
     have q115 := fun (q1 : ¬q3 < q5) => have q48 := (fun (q46 : ¬Tropic.Op.le q8 q5 q3) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q8 q3 q5) q46) :); have q49 := (@Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q5 q3))
       (Tropic.Op.leSub q8 q5 q3) (Classical.byContradiction q48) :); have q50 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q8 q17 16 _ 45 rfl rfl) q49 :); have q57 := (fun (q44 : ¬Tropic.Promo q8 true q5 q3) =>
       have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q17 9 q3 45 rfl rfl) q44 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) q45 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 45 16))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q17 _ q5 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 16 _ 45 rfl rfl) q3 _ (Tropic.spot_intro q8 q17 9 q3 45 rfl rfl) q5 _
       (Tropic.spot_intro q8 q17 7 q5 45 rfl rfl) (@Tropic.Op.subRow q8 q5 q3))) _ q51 :); (Tropic.Lin.finish q8 q17 true q5 true (Tropic.Pack.spot (Nat.pow 45 7)) (Tropic.spot_intro q8 q17 7 q5 45 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 16)) (Tropic.Pack.spot (Nat.pow 45 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 16))))) q52 0 (@Tropic.checked q8 q17 _ 45 rfl rfl) q55 :) :); have q58 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57) :);
       have q65 := (Tropic.Step.prod_nz q8 q3 q14 q15 (Tropic.Op.divRow q8 q3 q4) (Tropic.Step.cmp_link _ q23 _ _ q58 q61) q64 :); have q66 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q17 9 q3 45 rfl rfl) _ _
       (Tropic.spot_intro q8 q17 8 q14 45 rfl rfl) _ _ (Tropic.spot_intro q8 q17 10 q15 45 rfl rfl) (Tropic.Op.divRow q8 q3 q4) q65 :); have q67 := (Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q66) :);
       have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q38 _ q43) _ (Tropic.Mag.plus _ _ _ _ q67 _ q72) :); have q92 := (Tropic.Mag.weak _ _ _ q23 _ _ (Tropic.spot_intro q8 q17 7 q5 45 rfl rfl) _ _
       (Tropic.spot_intro q8 q17 9 q3 45 rfl rfl) q58 q61 (Tropic.Mag.twoMark q8 q19) :); have q101 := (fun (q99 : ¬Tropic.Good q8 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57)
       (Tropic.Step.sign_cover _ _ q99) :); have q105 := (Tropic.Step.prod_sign q8 q3 q14 q15 (Tropic.Op.divRow q8 q3 q4) false false (Classical.byContradiction q101) (Classical.byContradiction q104) :); have q107 := (fun
       (q98 : Tropic.Good q8 true true q15) => Tropic.Step.prod_nz q8 q3 q14 q15 (Tropic.Op.divRow q8 q3 q4) (Tropic.Step.cmp_link _ q23 _ _ q58 q61) q64 (Tropic.Step.sign_zero _ _ q105 q98) :); have q109 := (fun
       (q93 : (¬Tropic.Cmp q8 q23 q15 (Playhouse.bar z ^ 2) :)) => have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q68 q93) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 45 18))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q94 q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q17 _ q15 _ (@Tropic.Lin.radd q8 q17 _ _
       (@Tropic.spot_intro q8 q17 18 _ 45 rfl rfl) _ _ q68 q15 _ (Tropic.spot_intro q8 q17 10 q15 45 rfl rfl) (@Tropic.Op.subRow q8 q15 _))) _ q96 :); (Tropic.Lin.finish q8 q17 true q15 true (Tropic.Pack.spot (Nat.pow 45 10))
       (Tropic.spot_intro q8 q17 10 q15 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 18)) (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 18))))) q97 0 (@Tropic.checked q8 q17 _ 45 rfl rfl) q107 :) :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q8 q17 10 q15 45 rfl rfl) _ _ q68 (Classical.byContradiction q109) q65 (Tropic.Mag.twoMark q8 q19) :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q17 q19 _ (@Tropic.Mag.weak q8 q17 q19 q23 q16 _
       (Tropic.spot_intro q8 q17 11 q16 45 rfl rfl) _ _ q76 q87 (Tropic.Step.cmp_z _ _ _ _ q69) (Tropic.Mag.twoMark q8 q19)) 2) _ (Tropic.Mag.plus _ _ _ _ q92 _ q110) :); have q112 := (Tropic.Mag.plus _ _ _ _ q73 _
       (Tropic.Mag.plus _ _ _ _ q91 _ q111) :); have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 5 _ 45 rfl rfl) _ _ (Tropic.spot_intro q8 q17 6 q4 45 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
       (@Settings.bounds q2))) q37 _ q112 (@Tropic.checked q8 q17 _ 45 rfl rfl) :); have q114 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q33) q113 :); (Tropic.Mag.finish _ _ q114 :)
     exact Classical.byContradiction q115)
  (suffices q0 : ∀ (P : Production) {f : Flyer P.toScenery}, |Real.log f.s.a| ≤ HPow.hPow (α := ℝ) (Nat.cast P.dial.n) (OfNat.ofNat
                                                                                (nat_lit 2)) ∧ |Real.log f.s.b| ≤ HPow.hPow (α := ℝ) (Nat.cast P.dial.n) (OfNat.ofNat
                                                                                                                  (nat_lit 2)) → (∀ (a : Scenery.Lane P.toScenery), |Flyer.widths f a| ≤ HPow.hPow (α := ℝ) (Nat.cast P.dial.n) (OfNat.ofNat
                                                                                                                  (nat_lit 2)) ∧ Flyer.widths f a ≤ Nat.cast P.dial.n * (Gate.Dial.width P.dial - Scenery.trim P.toScenery)) → Nat.cast
                                                                                                                  (Stamp.m f.s P.dial.n) ≤ HPow.hPow (α := ℝ) (Nat.cast P.dial.n) (OfNat.ofNat
                                                                                                                  (nat_lit 2)) → (∀ (j : Scenery.Pad P.toScenery), commonPrice (f.A j) < HPow.hPow (α := ℝ) (Nat.cast P.dial.n) (OfNat.ofNat
                                                                                                                  (nat_lit 2))) → Flyer.Box f from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q10 := Playhouse.Adverts z
      let q11 := hlog (Slot.a (s f))
      have q12 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q11
      let q16 := fixed ℝ
      have q21 := fun (q13 : ShelfModel.Stage) => have q19 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q13 q11 q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q11 _ q14 (@Transfer.Prog.models_empty q13) q15 :);
        have q18 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q16 _ q17 (@Transfer.tr_std q13 Type ℝ) :); (Transfer.doneBase q13 _ q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13 Type ℝ) q19 :)
      let q34 := Playhouse.n z
      let q35 : (Hy ℝ) := hnatCast q34
      have q36 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q35
      let q37 := sceneOf z.p
      let q45 := q35 ^ 2
      let q48 := hlog (Slot.b (s f))
      have q49 := @internal_abs ℝ Real.linearOrder Real.instAddGroup q48
      have q57 := fun (q50 : ShelfModel.Stage) => have q55 := (fun (q51 : ShelfModel.Sample → ℝ) (q52 : Rep q50 q48 q51) => have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q48 _ q51 (@Transfer.Prog.models_empty q50) q52 :);
        have q54 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q16 _ q53 (@Transfer.tr_std q50 Type ℝ) :); (Transfer.doneBase q50 _ q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℝ) q55 :)
      let q69 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p
      let q70 := Transfer.Prog.readType ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q69
      let q120 := Playhouse.widthTape z - Playhouse.trim z
      have q121 := @instSubHy._proof_1 ℝ Real.instSub (Playhouse.widthTape z) (Playhouse.trim z)
      have q130 := Transfer.doneClose (Transfer.charge ShelfModel.Stage.first q4 z.p)
      have q135 := @hnatCast._proof_1 ℝ Real.instNatCast (Slot.m (s f) q34)
      let q155 := (Playhouse.high z).k
      let q156 := (Playhouse.high z).L
      let q157 := NF.Gal q155
      have q214 := fun (q1 : ShelfModel.Stage) => have q212 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q210 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q208 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Flyer (q2 (q5.run (q7.run i))).toScenery) (q9 : Rep q7.stage f q8) => have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2
        (q5.run (q7.run i))) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ q8 q22 q9 :);
        have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q8 i).s) (@Transfer.Prog.models_empty q7.stage) q24 :);
        have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (s f)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I (s f)) _ (fun i => (q8 i).s.toBand)
        (@Transfer.Prog.models_empty q7.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I (s f))) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.a (s f)) _ (fun i => (q8 i).s.a)
        (@Transfer.Prog.models_empty q7.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Slot.a (s f))) _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q11 _ (fun i => Real.log (q8 i).s.a)
        (@Transfer.Prog.models_empty q7.stage) q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q21) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (|q11|) _ (fun i => |Real.log
        (q8 i).s.a|) (@Transfer.Prog.models_empty q7.stage) (Transfer.rep_rewrite _ _ _ q12 _ _ q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q5) q7) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
        (fixed Scenery) _ q37 _ (fun i => (q2 (q5.run (q7.run i))).toScenery) (@Transfer.Prog.models_empty q7.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q37) _ q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => (q2 (q5.run (q7.run i))).dial.n) (@Transfer.Prog.models_empty q7.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q35 _ (fun i => Nat.cast (q2 (q5.run (q7.run i))).dial.n) (@Transfer.Prog.models_empty q7.stage) q43 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q45 _ ((fun i => Nat.cast (q2 (q5.run (q7.run i))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q33 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q44) :);
        have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (s f))) _ q27 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Slot.b
        (s f)) _ (fun i => (q8 i).s.b) (@Transfer.Prog.models_empty q7.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (Slot.b (s f))) _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q48 _
        (fun i => Real.log (q8 i).s.b) (@Transfer.Prog.models_empty q7.stage) q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (|q48|) _
        (fun i => |Real.log (q8 i).s.b|) (@Transfer.Prog.models_empty q7.stage) (Transfer.rep_rewrite _ _ _ q49 _ _ q62) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q45 _ ((fun i => Nat.cast (q2 (q5.run
        (q7.run i))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q63 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q44) :); have q65 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :); have q206 := (fun (q66 : Reidx q7.stage)
        (q67 : (∀ (i : ShelfModel.Sample), |Real.log (q8 (q66.run i)).s.a| ≤ Nat.cast (q2 (q5.run (q7.run (q66.run i)))).dial.n ^ 2 ∧ |Real.log (q8 (q66.run i)).s.b| ≤ Nat.cast (q2 (q5.run (q7.run (q66.run i)))).dial.n ^ 2 :)) =>
        have q131 : (∀ (q68 : Obj.El q70) (q71 : Reidx q66.stage) (q72 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q5.run (q7.run (q66.run (q71.run i))))).toScenery), Rep q71.stage (α := fun (i : ShelfModel.Sample) => Scenery.Lane (q2
          (q5.run (q7.run (q66.run (q71.run i))))).toScenery) q68 q72 → Transfer.Tr q71.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun
          (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q16 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q16 Transfer.Prog.empty |Transfer.Prog.read
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16 (q130 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) fun
          (j : ShelfModel.Stage) => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) q4 z.p Production
          (Transfer.tr_std (Type 2) Production) fun (y : ShelfModel.Sample → Production) (h : Rep j (α := fun (i : ShelfModel.Sample) => Production) z.p y) => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) q10 f (fun (i : ShelfModel.Sample) => Flyer (y i).toScenery) (Transfer.Prog.rep_readType (j := j)
          ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q69 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y i))
          (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) y Transfer.Prog.models_empty h)) fun (r : Reidx j)
          (y_1 : (i : ShelfModel.Sample) → Flyer (y (r.run i)).toScenery) (h_1 : Rep r.stage (α := fun (i : ShelfModel.Sample) => Flyer (y (r.run i)).toScenery) f y_1) => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) q70 q68 (fun (i : ShelfModel.Sample) => Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType (j := r.stage)
          ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Scenery.Lane (Production.toProgram ρ.2).toScenery) q69 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y
          (r.run i))) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y (r.run i)) Transfer.Prog.models_empty
          (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r))) fun (r_1 : Reidx r.stage) (y_2 : (i : ShelfModel.Sample) → Scenery.Lane (y (r.run (r_1.run i))).toScenery) (h_2 : Rep r_1.stage (α := fun
          (i : ShelfModel.Sample) => Scenery.Lane (y (r.run (r_1.run i))).toScenery) q68 y_2) => Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths
          (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer
          (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) (Transfer.Prog.fits (j := r_1.stage) ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16 (fun
          (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (Sigma.mk (β := fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i))) (y_2 i)) (Transfer.Prog.models_push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68 (fun (i : ShelfModel.Sample) =>
          Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i))) y_2
          (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
          Production) PUnit.unit (y (r.run (r_1.run i)))) (fun (i : ShelfModel.Sample) => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) =>
          PUnit.unit) (fun (i : ShelfModel.Sample) => y (r.run (r_1.run i))) Transfer.Prog.models_empty (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r) r_1))
          (Rep.reidx (α := fun (i : ShelfModel.Sample) => Flyer (y (r.run i)).toScenery) h_1 r_1)) h_2) (Transfer.tr_std Type ℝ)))|) q45) ∧ Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst
          (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q16 (Transfer.Prog.push Unit (fun (ρ : Unit) =>
          ℝ) q16 Transfer.Prog.empty (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16 (q130 (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) fun (j : ShelfModel.Stage) => Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits
          ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) q4 z.p Production (Transfer.tr_std (Type 2) Production) fun (y : ShelfModel.Sample → Production) (h : Rep j (α := fun
          (i : ShelfModel.Sample) => Production) z.p y) => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2)
          (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) q10 f (fun
          (i : ShelfModel.Sample) => Flyer (y i).toScenery) (Transfer.Prog.rep_readType (j := j) ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q69 (fun
          (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y i)) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) =>
          PUnit.unit) y Transfer.Prog.models_empty h)) fun (r : Reidx j) (y_1 : (i : ShelfModel.Sample) → Flyer (y (r.run i)).toScenery) (h_1 : Rep r.stage (α := fun (i : ShelfModel.Sample) => Flyer (y (r.run i)).toScenery) f y_1) =>
          Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) q70 q68 (fun
          (i : ShelfModel.Sample) => Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType (j := r.stage) ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Scenery.Lane
          (Production.toProgram ρ.2).toScenery) q69 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run i))) (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) =>
          Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y (r.run i)) Transfer.Prog.models_empty (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r))) fun
          (r_1 : Reidx r.stage) (y_2 : (i : ShelfModel.Sample) → Scenery.Lane (y (r.run (r_1.run i))).toScenery) (h_2 : Rep r_1.stage (α := fun (i : ShelfModel.Sample) => Scenery.Lane (y (r.run (r_1.run i))).toScenery) q68 y_2) =>
          Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun
          (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push
          ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16) (Transfer.Prog.fits
          (j := r_1.stage) ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) × Scenery.Lane (Production.toProgram ρ.1.2).toScenery) => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) × Scenery.Lane
          (Production.toProgram ρ.1.2).toScenery) => Flyer.widths (z := (Production.toProgram ρ.1.1.2).toScenery) ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68) q16 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer
          (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) (Sigma.mk (β := fun
          (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i))) (y_2 i)) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) (fun
          (ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer (Production.toProgram ρ.2).toScenery) => Scenery.Lane (Production.toProgram ρ.1.2).toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun
          (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery) q10 q69 f) q68 (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => Flyer (Production.toProgram ρ.2).toScenery)
          (Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (y_1 (r_1.run i))) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun (ρ : (_ : PUnit.{1}) × Production) => Flyer
          (Production.toProgram ρ.2).toScenery) q10 q69 f (fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit (y (r.run (r_1.run i)))) (fun (i : ShelfModel.Sample) => y_1 (r_1.run i))
          (Transfer.Prog.models_push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) q4 Transfer.Prog.empty z.p (fun (i : ShelfModel.Sample) => PUnit.unit) (fun (i : ShelfModel.Sample) => y (r.run (r_1.run i))) Transfer.Prog.models_empty
          (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Production) h r) r_1)) (Rep.reidx (α := fun (i : ShelfModel.Sample) => Flyer (y (r.run i)).toScenery) h_1 r_1)) h_2)
          (Transfer.tr_std Type ℝ))))) (q35 * q120))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
          (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Flyer.widths (q8 (q66.run (q71.run i))) (q72 i)|) (HPow.hPow (α := ℝ) (Nat.cast (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n) (OfNat.ofNat (nat_lit 2))))) : ℝ) (Sigma.snd (β := fun
          (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |Flyer.widths (q8 (q66.run (q71.run i))) (q72 i)|) (HPow.hPow (α := ℝ) (Nat.cast (q2 (q5.run (q7.run (q66.run
          (q71.run i))))).dial.n) (OfNat.ofNat (nat_lit 2)))) : ℝ) ∧ LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : Unit) => ℝ) () (Flyer.widths (q8 (q66.run (q71.run i))) (q72 i))) (Nat.cast (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial - Scenery.trim (q2 (q5.run
          (q7.run (q66.run (q71.run i))))).toScenery)))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Flyer.widths (q8 (q66.run (q71.run i)))
          (q72 i))) (Nat.cast (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial - Scenery.trim (q2 (q5.run (q7.run (q66.run (q71.run i))))).toScenery))) : ℝ)) := (fun
        (q68 : Obj.El q70) (q71 : Reidx q66.stage) (q72 : (i : ShelfModel.Sample) → Scenery.Lane (q2 (q5.run (q7.run (q66.run (q71.run i))))).toScenery) (q73 : Rep q71.stage q68 q72) => let q77 := (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) q68 :); have q98 := (fun
        (q78 : ShelfModel.Stage) => have q96 := (fun (q79 : ShelfModel.Sample → Production) (q80 : Rep q78 z.p q79) => have q94 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → Flyer (q79 (q81.run i)).toScenery)
        (q83 : Rep q81.stage f q82) => have q91 := (fun (q84 : Reidx q81.stage) (q85 : (i : ShelfModel.Sample) → Scenery.Lane (q79 (q81.run (q84.run i))).toScenery) (q86 : Rep q84.stage q68 q85) => have q87 := (Transfer.Prog.models_push _
        (fun ρ => Production) q4 _ z.p _ (fun i => q79 (q81.run (q84.run i))) (@Transfer.Prog.models_empty q84.stage) (Rep.reidx (Rep.reidx q80 q81) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _
        (fun i => q82 (q84.run i)) q87 (@Rep.reidx _ q10 _ f q82 q83 q84) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 _ q68 _ q85 q88 q86 :); have q90 := (Transfer.Prog.fits _ (fun ρ => ℝ)
        (fun ρ => Flyer.widths ρ.1.2 ρ.2) _ q16 _ q89 (@Transfer.tr_std q84.stage Type ℝ) :); (Transfer.doneBase q84.stage _ q90 :) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q79 (q81.run i))
        (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q80 q81) :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Lane ρ.2.toScenery) _ _ q92 :); (Transfer.discharge _ _ _ _ _ q93 q91 :) :); (Transfer.discharge _ _ q10 _ _
        (@Transfer.Prog.rep_readType q78 _ _ q69 _ (@Transfer.Prog.models_push q78 (PUnit.{1}) _ q4 _ z.p _ q79 (@Transfer.Prog.models_empty q78) q80)) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78
        (Type 2) Production) q96 :) :); have q99 := (Transfer.doneClose _ _ q98 :); let q100 := (Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
        Flyer.widths ρ.1.2 ρ.2) q77 q16 q99 :); have q105 := (fun (q74 : ShelfModel.Stage) => have q103 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q74 q100 q75) => have q101 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q16 _ q100 _ q75 (@Transfer.Prog.models_empty q74) q76 :); have q102 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q16 _ q101 (@Transfer.tr_std q74 Type ℝ) :); (Transfer.doneBase q74 _ q102 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74 Type ℝ) q103 :) :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q71 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
        (fun i => q2 (q5.run (q7.run (q66.run (q71.run i))))) (@Transfer.Prog.models_empty q71.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q8 (q66.run (q71.run i))) q107
        (Rep.reidx (@Rep.reidx _ q10 _ f q8 q9 q66) q71) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 _ q68 _ q72 q108 q73 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q100 _
        (fun i => Flyer.widths (q8 (q66.run (q71.run i))) (q72 i)) (@Transfer.Prog.models_empty q71.stage) (Transfer.Prog.rep_read _ _ _ _ _ q99 _ q109) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q105) _ q110 :); have q112 := (Transfer.rep_rewrite _ _ _ (@internal_abs ℝ _ _ _) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (|q100|) _ (fun i => |Flyer.widths (q8 (q66.run
        (q71.run i))) (q72 i)|) (@Transfer.Prog.models_empty q71.stage) q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q37) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q37 _ _
        (@Transfer.Prog.models_empty q71.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q71.stage) q106))) :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n) (@Transfer.Prog.models_empty q71.stage) q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q35 _ (fun i => Nat.cast (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n)
        (@Transfer.Prog.models_empty q71.stage) q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q45 _ ((fun i => Nat.cast (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q113
        (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q117) :); have q119 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q118 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.widthTape._proof_1 z) _ q107 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Playhouse.widthTape z) _ (fun i => Gate.Dial.width (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial) (@Transfer.Prog.models_empty q71.stage) q122 :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.trim._proof_1 z) _ q107 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (Playhouse.trim z) _ (fun i => Scenery.trim (q2 (q5.run (q7.run (q66.run
        (q71.run i))))).toScenery) q123 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q120 _ (fun i => Gate.Dial.width (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial - Scenery.trim (q2 (q5.run (q7.run (q66.run
        (q71.run i))))).toScenery) q117 (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q125) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q35 q120) _ q126 :); have q128 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q16 _ (q35 * q120) _ (fun i => Nat.cast (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q66.run (q71.run i))))).dial - Scenery.trim (q2 (q5.run (q7.run (q66.run
        (q71.run i))))).toScenery)) q110 q127 :); have q129 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q128 :); (Transfer.tr_and _ _ _ _ q119 q129 :) :); have q132 := (@Transfer.tr_all q66.stage q70 (fun i => Scenery.Lane
        (q2 (q5.run (q7.run (q66.run i)))).toScenery) (fun a => |Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2)
        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16 (q130
        (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16) q4 z.p Production
        (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
        Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q10 q69 f) a) q16) q10 f (fun i => Flyer (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q69 (fun i => ⟨PUnit.unit, y i⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16) q70 a (fun i => Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType
        ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q69 (fun i => ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y
        (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ)
        (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q10 q69 f) a) q16) (Transfer.Prog.fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16 (fun i => ⟨⟨⟨PUnit.unit, y
        (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f (fun i =>
        ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty
        (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ)))| ≤ q45 ∧ Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
        Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q10 q69 f) a) q16 (q130 (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16) fun j =>
        Transfer.dischargeFixed ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16) q4 z.p Production
        (Transfer.tr_std (Type 2) Production) fun y h => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ =>
        Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q10 q69 f) a) q16) q10 f (fun i => Flyer (y i).toScenery) (Transfer.Prog.rep_readType ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q69 (fun i => ⟨PUnit.unit, y i⟩)
        (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) y Transfer.Prog.models_empty h)) fun r y_1 h_1 => Transfer.discharge ShelfModel.Stage.first (Transfer.Prog.Fits
        ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ =>
        Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16) q70 a (fun i => Scenery.Lane (y (r.run i)).toScenery) (Transfer.Prog.rep_readType
        ((_ : PUnit.{1}) × Production) (fun ρ => Scenery.Lane ρ.2.toScenery) q69 (fun i => ⟨PUnit.unit, y (r.run i)⟩) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y
        (r.run i)) Transfer.Prog.models_empty (Rep.reidx h r))) fun r_1 y_2 h_2 => Transfer.doneBase r_1.stage (Transfer.Prog.Fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ)
        (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ =>
        Flyer ρ.2.toScenery) q10 q69 f) a) q16) (Transfer.Prog.fits ((ρ : (ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) × Scenery.Lane ρ.1.2.toScenery) (fun ρ => ℝ) (fun ρ => Flyer.widths ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a) q16 (fun i => ⟨⟨⟨PUnit.unit, y
        (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩, y_2 i⟩) (Transfer.Prog.models_push ((ρ : (_ : PUnit.{1}) × Production) × Flyer ρ.2.toScenery) (fun ρ => Scenery.Lane ρ.1.2.toScenery) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Production)
        (fun ρ => Flyer ρ.2.toScenery) q10 q69 f) a (fun i => ⟨⟨PUnit.unit, y (r.run (r_1.run i))⟩, y_1 (r_1.run i)⟩) y_2 (Transfer.Prog.models_push ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) q10 q69 f (fun i =>
        ⟨PUnit.unit, y (r.run (r_1.run i))⟩) (fun i => y_1 (r_1.run i)) (Transfer.Prog.models_push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p (fun i => PUnit.unit) (fun i => y (r.run (r_1.run i))) Transfer.Prog.models_empty
        (Rep.reidx (Rep.reidx h r) r_1)) (Rep.reidx h_1 r_1)) h_2) (Transfer.tr_std Type ℝ))) ≤ q35 * q120) (fun i a => |Flyer.widths (q8 (q66.run i)) a| ≤ Nat.cast (q2 (q5.run (q7.run (q66.run i)))).dial.n ^ 2 ∧ Flyer.widths (q8
        (q66.run i)) a ≤ Nat.cast (q2 (q5.run (q7.run (q66.run i)))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q66.run i)))).dial - Scenery.trim (q2 (q5.run (q7.run (q66.run i)))).toScenery) :) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx q3 q5) q7) q66))) q131 :); have q205 := (fun (q133 : Reidx q66.stage)
        (q134 : (∀ (i : ShelfModel.Sample) (a : Scenery.Lane (q2 (q5.run (q7.run (q66.run (q133.run i))))).toScenery), |Flyer.widths (q8 (q66.run (q133.run i))) a| ≤ Nat.cast (q2 (q5.run (q7.run (q66.run
        (q133.run i))))).dial.n ^ 2 ∧ Flyer.widths (q8 (q66.run (q133.run i))) a ≤ Nat.cast (q2 (q5.run (q7.run (q66.run (q133.run i))))).dial.n * (Gate.Dial.width (q2 (q5.run (q7.run (q66.run (q133.run i))))).dial - Scenery.trim (q2
        (q5.run (q7.run (q66.run (q133.run i))))).toScenery) :)) => have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@s._proof_1 z f) _ (@Transfer.Prog.models_push _ _ _ q10 q69 f _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _
        (@Transfer.Prog.models_empty q133.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q133)) (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f q8 q9 q66) q133)) :); have q137 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ (s f) _ (fun i => (q8 (q66.run (q133.run i))).s) (@Transfer.Prog.models_empty q133.stage) q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q37 _ (fun i => (q2
        (q5.run (q7.run (q66.run (q133.run i))))).toScenery) (@Transfer.Prog.models_empty q133.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q133.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q133))) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q37) _ q138 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => (q2 (q5.run (q7.run (q66.run (q133.run i))))).dial.n) q137 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1
        (s f) q34) _ q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Slot.m (s f) q34) _ (fun i => Stamp.m (q8 (q66.run (q133.run i))).s (q2 (q5.run (q7.run (q66.run (q133.run i))))).dial.n)
        (@Transfer.Prog.models_empty q133.stage) q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (hnatCast (Slot.m (s f) q34)) _ (fun i => Nat.cast (Stamp.m (q8 (q66.run (q133.run i))).s (q2 (q5.run (q7.run (q66.run
        (q133.run i))))).dial.n)) (@Transfer.Prog.models_empty q133.stage) (Transfer.Prog.rep_read _ _ _ _ _ q135 _ q142) :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _ q36 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q16 _ q35 _ _
        (@Transfer.Prog.models_empty q133.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q16 (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q34 _ _
        (@Transfer.Prog.models_empty q133.stage) q139))) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (q35 ^ 2 :) _ ((fun i => Nat.cast (q2 (q5.run (q7.run (q66.run
        (q133.run i))))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q143 q144 :); have q146 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q145 :); have q204 := (fun (q147 : Reidx q133.stage)
        (q148 : ∀ (i : ShelfModel.Sample), Nat.cast (Stamp.m (Flyer.s (z := (q2 (q5.run (q7.run (q66.run (q133.run (q147.run i)))))).toScenery) (q8 (q66.run (q133.run (q147.run i))))) (q2 (q5.run (q7.run (q66.run (q133.run
        (q147.run i)))))).dial.n) ≤ HPow.hPow (α := ℝ) (Nat.cast (q2 (q5.run (q7.run (q66.run (q133.run (q147.run i)))))).dial.n) (OfNat.ofNat (nat_lit 2))) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _
        ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q7.run (q66.run (q133.run (q147.run i)))))) (@Transfer.Prog.models_empty q147.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q7) q66) q133) q147) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q149 :); have q191 := (fun (q151 : Obj.El (Playhouse.Pod z)) (q152 : Reidx q147.stage)
        (q153 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).toScenery) (q154 : Rep q152.stage q151 q153) => have q158 := (@NF.total._proof_1 q155 q156 q156 q157 (ieval
        (A f) q151) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))) (@Transfer.Prog.models_empty q152.stage)
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q133) q147) q152) :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q159 :);
        have q161 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q37 _ (fun i => (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).toScenery) (@Transfer.Prog.models_empty q152.stage) q160 :);
        have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q37) _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q155 _ (fun i => (q2 (q5.run (q7.run (q66.run (q133.run
        (q147.run (q152.run i))))))).toStationField) (@Transfer.Prog.models_empty q152.stage) q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q157 _ (fun i => Gal((q2 (q5.run (q7.run (q66.run
        (q133.run (q147.run (q152.run i))))))).K/ℚ)) q163 (@Transfer.Prog.rep_readType _ _ _ _ _ q163) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q156 _ (fun i => (q2 (q5.run (q7.run (q66.run
        (q133.run (q147.run (q152.run i))))))).L) q164 (@Transfer.Prog.rep_readType _ _ _ _ _ q161) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q156 _ (fun i => (q2 (q5.run (q7.run (q66.run
        (q133.run (q147.run (q152.run i))))))).L) q165 (@Transfer.Prog.rep_readType _ _ _ _ _ q161) :); have q167 := (@ieval._proof_1 (Playhouse.Pod z) (Playhouse.Col z) (A f) q151 :); have q168 := (Transfer.Prog.models_push _ (fun ρ =>
        Production) q4 _ ((Playhouse.showing z View.high).p) _ (fun i => q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))) (@Transfer.Prog.models_empty q152.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q133) q147) q152) :); have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q168 :); have q170 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Pod z) _ (fun i => Scenery.Pad (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).toScenery) (@Transfer.Prog.models_empty q152.stage) q169 :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q156 _ (fun i => (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).L) (@Transfer.Prog.models_empty q152.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q161) :); have q172 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q161 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q156 _ (fun i => (q2
        (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).L) q171 q172 :); have q174 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q155 _ (fun i => (q2 (q5.run (q7.run (q66.run (q133.run
        (q147.run (q152.run i))))))).toStationField) q173 q162 :); have q175 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q157 _ (fun i => Gal((q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K/ℚ)) (@Transfer.Prog.models_empty q152.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q163) :);
        have q177 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (Playhouse.high z)) _ (fun i => Matrix (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).L (q2 (q5.run (q7.run
        (q66.run (q133.run (q147.run (q152.run i))))))).L (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K) q176 q175 :); have q178 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q177 :);
        have q179 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Playhouse.Col z) _ (fun i => Gal((q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K/ℚ) → Matrix (q2 (q5.run (q7.run (q66.run
        (q133.run (q147.run (q152.run i))))))).L (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).L (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K) q170 q178 :);
        have q180 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))) (@Transfer.Prog.models_empty q152.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q133) q147) q152) :); have q181 := (Rep.reidx (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f _
        (@Rep.reidx _ q10 _ f q8 q9 q66) q133) q147) q152 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q8 (q66.run (q133.run (q147.run (q152.run i))))) q180 q181 :);
        have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (@A._proof_1 z f) _ q182 :); have q184 := (@Transfer.Prog.models_push q152.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Playhouse.Pod z) (Playhouse.Col z))
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Playhouse.Pod z)) (Playhouse.Col z)) (A f) (fun i =>
        ⟨⟨PUnit.unit, Scenery.Pad (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).toScenery⟩, Gal((q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K/ℚ) → Matrix (q2 (q5.run (q7.run (q66.run (q133.run
        (q147.run (q152.run i))))))).L (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).L (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K⟩) (fun i => (q8 (q66.run (q133.run (q147.run
        (q152.run i))))).A) q179 q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Playhouse.Pod z) _ q151 _ q153 q184 q154 :); have q186 := (@Transfer.Prog.models_push q152.stage
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr q157 (NF.mat q155 q156 q156)) (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q155) q157) q156) q156) (ieval (A f) q151) (fun i =>
        ⟨⟨⟨⟨PUnit.unit, (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).toStationField⟩, Gal((q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).K/ℚ)⟩, (q2 (q5.run (q7.run (q66.run (q133.run (q147.run
        (q152.run i))))))).L⟩, (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).L⟩) (fun i => (q8 (q66.run (q133.run (q147.run (q152.run i))))).A (q153 i)) q166 (Transfer.Prog.rep_read _ _ _ _ _ q167 _ q185) :);
        have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ (NF.total (ieval (A f) q151)) _ (fun i => commonPrice ((q8 (q66.run (q133.run (q147.run (q152.run i))))).A (q153 i))) (@Transfer.Prog.models_empty q152.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q158 _ q186) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q35 _ (fun i => Nat.cast (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q152.run i))))))).dial.n)
        (@Transfer.Prog.models_empty q152.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q16 (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q34 _ _ (@Transfer.Prog.models_empty q152.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q37) _ q161))) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q16 _ q45 _ ((fun i => Nat.cast (q2 (q5.run (q7.run (q66.run (q133.run (q147.run
        (q152.run i))))))).dial.n ^ 2 : (ShelfModel.Sample → ℝ)) :) q187 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q188) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q189 :) :); have q192 := (@Transfer.tr_all q147.stage
        (Playhouse.Pod z) (fun i => Scenery.Pad (q2 (q5.run (q7.run (q66.run (q133.run (q147.run i)))))).toScenery) (fun j => NF.total (ieval (A f) j) < q45) (fun i j => commonPrice ((q8 (q66.run (q133.run (q147.run i)))).A j) < Nat.cast
        (q2 (q5.run (q7.run (q66.run (q133.run (q147.run i)))))).dial.n ^ 2 :) q150 q191 :); have q203 := (fun (q193 : Reidx q147.stage) (q194 : (∀ (i : ShelfModel.Sample) (j : Scenery.Pad (q2 (q5.run (q7.run (q66.run (q133.run (q147.run
        (q193.run i))))))).toScenery), commonPrice ((q8 (q66.run (q133.run (q147.run (q193.run i))))).A j) < Nat.cast (q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q193.run i))))))).dial.n ^ 2 :)) =>
        have q195 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q7.run (q66.run (q133.run (q147.run (q193.run i))))))) (@Transfer.Prog.models_empty q193.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q66) q133) q147) q193) :); have q196 := (Rep.reidx (@Rep.reidx _ q10 _ f _ (@Rep.reidx _ q10 _ f _
        (@Rep.reidx _ q10 _ f q8 q9 q66) q133) q147) q193 :); have q197 := (Transfer.Prog.models_push _ (fun ρ => Flyer ρ.2.toScenery) q10 _ f _ (fun i => q8 (q66.run (q133.run (q147.run (q193.run i))))) q195 q196 :);
        have q198 := (Transfer.Prog.tr_readProp _ (fun ρ => Flyer.Box ρ.2) _ _ q197 :); have q201 := (fun (q199 : ShelfModel.Sample) => q0 _ (q67 (q133.run (q147.run (q193.run q199)))) (q134 (q147.run (q193.run q199))) (q148
        (q193.run q199)) (q194 q199) :); (Transfer.doneBase q193.stage _ (Transfer.finish _ _ q198 q201) :) :); (Transfer.dischargeProof _ _ _ p _ q192 q203 :) :); (Transfer.dischargeProof _ _ _ m _ q146 q204 :) :);
        (Transfer.dischargeProof _ _ _ u _ q132 q205 :) :); (Transfer.dischargeProof _ _ _ g _ (Transfer.tr_and _ _ _ _ q47 q65) q206 :) :); (Transfer.discharge _ _ q10 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ z.p _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) q208 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q210 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q212 :)
      exact Transfer.doneClose _ _ q214); clear f h box g u m p; intro P f g u m p)
  exact ⟨fun i => (u i).1,g.1,g.2,m,p⟩

end Advert

end OAI.NumberTheory.EllipticRank.Casting
