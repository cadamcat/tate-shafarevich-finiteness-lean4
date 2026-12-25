-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Masks
public import OAI.NumberTheory.RankCircuits.Rectangle.Tariff

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA Growth ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] snapshot

def Flyer.single (z : Scenery) (s : Stamp) (x y : ℝ) (A : z.Col) :
    Flyer z where
  s := s
  x j := if j = 0 then x else 0
  y := y
  A _ := A

namespace Playhouse
variable (z : Playhouse) (s : Slot) (x y : ℝˢ) (A : z.Col)

def Spot :=
  s.t ≤ z.master ∧ s.b ≤ z.master ∧ s.a⁻¹ ≤ z.master

def Size (x : ℝˢ) :=
  0 ≤ x ∧ x ≤ z.master

def Handy := z.high.priceB A ≤ z.master

/-- One column repeated; among input positions, only position 0 active. -/
def card : Advert z :=
  Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2).L
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).L (delta% (delta% (delta% (delta% ρ.1).1).1).2).K)) (fun ρ => Flyer (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery) (fun ρ => Flyer.single
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).toScenery (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
    ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal((delta% (delta% (delta% (delta% ρ.1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2).L (delta% (delta% (delta% (delta% ρ.1).1).1).2).L
    (delta% (delta% (delta% (delta% ρ.1).1).1).2).K) (Col z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ)
    (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.1)) s) x) y) A) (Adverts z) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q14 := (high z).k
       have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i =>
         (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ q14 _ (fun i => (q2 i).toStationField) (@Transfer.Prog.models_empty q1) q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ (NF.Gal q14) _ (fun i => Gal((q2 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i =>
         (q2 i).L) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q12) :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q12 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 i).L) q18 q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q14 _ (fun i => (q2 i).toStationField) q20 q13 :);
         have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q2 i).L
         (q2 i).L (q2 i).K) q17 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q40 := (fun (q4 : ShelfModel.Sample → Stamp) (q5 : Rep q1 s q4) => have q38 := (fun (q6 : ShelfModel.Sample → ℝ)
         (q7 : Rep q1 x q6) => have q36 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 y q8) => have q35 := (fun (q25 : Reidx q1) (q26 : (i : ShelfModel.Sample) → Gal((q2 (q25.run i)).K/ℚ) → Matrix (q2 (q25.run i)).L (q2 (q25.run i)).L
         (q2 (q25.run i)).K) (q27 : Rep q25.stage A q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q3 q25) :);
         have q29 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q4 (q25.run i)) q28 (Rep.reidx q5 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q6 (q25.run i)) q29
         (Rep.reidx q7 q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q8 (q25.run i)) q30 (Rep.reidx q9 q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
         Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q26 q31 q27 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q28 :); have q34 := (@Transfer.Prog.fits q25.stage
         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ => Flyer ρ.1.1.1.1.2.toScenery) (fun ρ =>
         Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z)
         (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
         ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q25.run i)⟩, q4
         (q25.run i)⟩, q6 (q25.run i)⟩, q8 (q25.run i)⟩, q26 i⟩) q32 q33 :); (Transfer.doneBase q25.stage _ q34 :) :); (Transfer.discharge _ _ (Col z) _ _ q24 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℝ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Stamp) q40 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q42 :)
       exact Transfer.doneClose _ _ q44))

@[simp] theorem card_s : (z.card s x y A).s = s := by (suffices q0 : ∀ (P : Production) (s : Stamp) (x y : ℝ) (A : Gal(P.K/ℚ) → Matrix P.L P.L P.K), (Flyer.single P.toScenery s x y A).s = s from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          let q16 := fixed StationField
                                                          let q17 := (high z).k
                                                          have q74 := fun (q32 : ShelfModel.Stage) => have q72 := (fun (q33 : ShelfModel.Sample → Production) (q34 : Rep q32 z.p q33) => have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Production) (fixed Production) _ z.p _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q41 :);
                                                            have q43 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q33 i).toScenery) (@Transfer.Prog.models_empty q32) q42 :);
                                                            have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                            (q33 i).toStationField) (@Transfer.Prog.models_empty q32) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q45 :);
                                                            have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q33 i).K/ℚ)) (@Transfer.Prog.models_empty q32) q46 :);
                                                            have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q33 i).L) (@Transfer.Prog.models_empty q32)
                                                            (@Transfer.Prog.rep_readType q32 _ _ _ _ q43) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q43 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q33 i).L) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                            (q33 i).toStationField) q50 q44 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q33 i).L (q33 i).L (q33 i).K) q47 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            ρ.1.2 → ρ.2) _ _ q53 :); have q70 := (fun (q35 : ShelfModel.Sample → Stamp) (q36 : Rep q32 s q35) => have q68 := (fun (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q32 x q37) =>
                                                            have q66 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q32 y q39) => have q65 := (fun (q55 : Reidx q32) (q56 : (i : ShelfModel.Sample) → Gal((q33 (q55.run i)).K/ℚ) → Matrix (q33
                                                            (q55.run i)).L (q33 (q55.run i)).L (q33 (q55.run i)).K) (q57 : Rep q55.stage A q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
                                                            (fun i => q33 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q34 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i =>
                                                            q35 (q55.run i)) q58 (Rep.reidx q36 q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q37 (q55.run i)) q59 (Rep.reidx q38 q55) :);
                                                            have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q39 (q55.run i)) q60 (Rep.reidx q40 q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q56 q61 q57 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q58 :);
                                                            have q64 := (@Transfer.Prog.fits q55.stage
                                                            ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ => Flyer ρ.1.1.1.1.2.toScenery)
                                                            (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ =>
                                                            Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ)
                                                            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp)
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q33 (q55.run i)⟩, q35
                                                            (q55.run i)⟩, q37 (q55.run i)⟩, q39 (q55.run i)⟩, q56 i⟩) q62 q63 :); (Transfer.doneBase q55.stage _ q64 :) :); (Transfer.discharge _ _ (Col z) _ _ q54 q65 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q68 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stamp) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Production) q72 :)
                                                          have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q94 := (fun (q4 : Reidx q1)
                                                            (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                                            (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q12 :);
                                                            have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q13 :);
                                                            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2
                                                            (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q18 :);
                                                            have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q2 (q4.run i)).K/ℚ))
                                                            (@Transfer.Prog.models_empty q4.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L)
                                                            (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q14 :);
                                                            have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L) q21 q22 :);
                                                            have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2 (q4.run i)).toStationField) q23 q15 :); have q25 := (Transfer.Prog.rep_readType _
                                                            (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q2
                                                            (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q20 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q92 := (fun
                                                            (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q4.stage s q6) => have q90 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage x q8) => have q88 := (fun
                                                            (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q4.stage y q10) => have q87 := (fun (q28 : Reidx q4.stage) (q29 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q28.run i))).K/ℚ) → Matrix (q2
                                                            (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).K) (q30 : Rep q28.stage A q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                            (fixed Production) _ z.p _ (fun i => q2 (q4.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q4) q28) :); have q75 := (Transfer.Prog.models_push _
                                                            (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q6 (q28.run i)) q31 (Rep.reidx q7 q28) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q8
                                                            (q28.run i)) q75 (Rep.reidx q9 q28) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q10 (q28.run i)) q76 (Rep.reidx q11 q28) :);
                                                            have q78 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q29 q77 q30 :);
                                                            have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q78 :); have q80 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                            Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (card z s x y A) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                            (q28.run i))⟩) (fun i => Flyer.single (q2 (q4.run (q28.run i))).toScenery (q6 (q28.run i)) (q8 (q28.run i)) (q10 (q28.run i)) (q29 i)) q31 q79 :);
                                                            have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.s._proof_1 z (card z s x y A)) _ q80 :); have q82 := (Transfer.tr_eq _ _ (Advert.s (card z s x y A)) _ _ _ q81
                                                            (Rep.reidx q7 q28) :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 (q2 (q4.run (q28.run q83))) (q6 (q28.run q83)) (q8 (q28.run q83)) (q10 (q28.run q83)) (q29 q83) :);
                                                            (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q82 q85) :) :); (Transfer.discharge _ _ (Col z) _ _ q27 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q4.stage Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q4.stage Type Stamp) q92 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q94 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q96 :)
                                                          exact Transfer.doneClose _ _ q98); clear s x y A card_s; intro P s x y A); rfl
@[simp] theorem card_x : (z.card s x y A).x 0 = x := by (suffices q0 : ∀ (P : Production) (s : Stamp) (x y : ℝ) (A : Gal(P.K/ℚ) → Matrix P.L P.L P.K), (Flyer.single P.toScenery s x y A).x 0 = x from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            let q16 := fixed StationField
                                                            let q17 := (high z).k
                                                            let q31 := Advert.x (card z s x y A)
                                                            have q77 := fun (q35 : ShelfModel.Stage) => have q75 := (fun (q36 : ShelfModel.Sample → Production) (q37 : Rep q35 z.p q36) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Production) (fixed Production) _ z.p _ q36 (@Transfer.Prog.models_empty q35) q37 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q44 :);
                                                              have q46 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q36 i).toScenery) (@Transfer.Prog.models_empty q35) q45 :);
                                                              have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                              (q36 i).toStationField) (@Transfer.Prog.models_empty q35) q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q48 :);
                                                              have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q36 i).K/ℚ)) (@Transfer.Prog.models_empty q35) q49 :);
                                                              have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q36 i).L) (@Transfer.Prog.models_empty q35)
                                                              (@Transfer.Prog.rep_readType q35 _ _ _ _ q46) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q46 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                              (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q36 i).L) q51 q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                              (q36 i).toStationField) q53 q47 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q36 i).L (q36 i).L (q36 i).K) q50 q55 :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                              ρ.1.2 → ρ.2) _ _ q56 :); have q73 := (fun (q38 : ShelfModel.Sample → Stamp) (q39 : Rep q35 s q38) => have q71 := (fun (q40 : ShelfModel.Sample → ℝ) (q41 : Rep q35 x q40) =>
                                                              have q69 := (fun (q42 : ShelfModel.Sample → ℝ) (q43 : Rep q35 y q42) => have q68 := (fun (q58 : Reidx q35) (q59 : (i : ShelfModel.Sample) → Gal((q36 (q58.run i)).K/ℚ) → Matrix
                                                              (q36 (q58.run i)).L (q36 (q58.run i)).L (q36 (q58.run i)).K) (q60 : Rep q58.stage A q59) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                              (fixed Production) _ z.p _ (fun i => q36 (q58.run i)) (@Transfer.Prog.models_empty q58.stage) (Rep.reidx q37 q58) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                              (fixed Stamp) _ s _ (fun i => q38 (q58.run i)) q61 (Rep.reidx q39 q58) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q40 (q58.run i)) q62
                                                              (Rep.reidx q41 q58) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q42 (q58.run i)) q63 (Rep.reidx q43 q58) :);
                                                              have q65 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q59 q64 q60 :);
                                                              have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q61 :); have q67 := (@Transfer.Prog.fits q58.stage
                                                              ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ => Flyer ρ.1.1.1.1.2.toScenery)
                                                              (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ =>
                                                              Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ)
                                                              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q36 (q58.run i)⟩, q38
                                                              (q58.run i)⟩, q40 (q58.run i)⟩, q42 (q58.run i)⟩, q59 i⟩) q65 q66 :); (Transfer.doneBase q58.stage _ q67 :) :); (Transfer.discharge _ _ (Col z) _ _ q57 q68 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type ℝ) q71 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 Type Stamp) q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q35 (Type 2) Production) q75 :)
                                                            have q86 := Performance.instZeroElPad._proof_2 (showing z View.high)
                                                            have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q102 := (fun (q4 : Reidx q1)
                                                              (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                                              (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q12 :);
                                                              have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q13 :);
                                                              have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                              (q2 (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q18 :);
                                                              have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q2 (q4.run i)).K/ℚ))
                                                              (@Transfer.Prog.models_empty q4.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L)
                                                              (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q14 :);
                                                              have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L) q21 q22 :);
                                                              have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2 (q4.run i)).toStationField) q23 q15 :); have q25 := (Transfer.Prog.rep_readType _
                                                              (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix
                                                              (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q20 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q100 := (fun
                                                              (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q4.stage s q6) => have q98 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage x q8) => have q96 := (fun
                                                              (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q4.stage y q10) => have q95 := (fun (q28 : Reidx q4.stage) (q29 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q28.run i))).K/ℚ) → Matrix
                                                              (q2 (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).K) (q30 : Rep q28.stage A q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                              (GermKit.U.standard Type) _ (Pod z) _ (fun i => Scenery.Pad (q2 (q4.run (q28.run i))).toScenery) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                              (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q28))) :);
                                                              have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q32 (@Transfer.tr_std q28.stage Type ℝ) :);
                                                              have q34 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
                                                              (Rep.reidx q3 q4) q28) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q6 (q28.run i)) q34 (Rep.reidx q7 q28) :);
                                                              have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q8 (q28.run i)) q78 (Rep.reidx q9 q28) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                              (fixed ℝ) _ y _ (fun i => q10 (q28.run i)) q79 (Rep.reidx q11 q28) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
                                                              Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q29 q80 q30 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (Transfer.doneClose _ _ q77) _ q81 :); have q83 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z)
                                                              (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (card z s x y A) (fun i => ⟨PUnit.unit, q2 (q4.run (q28.run i))⟩) (fun i =>
                                                              Flyer.single (q2 (q4.run (q28.run i))).toScenery (q6 (q28.run i)) (q8 (q28.run i)) (q10 (q28.run i)) (q29 i)) q34 q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _
                                                              (@Advert.x._proof_1 z (card z s x y A)) _ q83 :); have q85 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Pod z)
                                                              (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                              (GermKit.U.standard Type) Transfer.Prog.empty (Pod z)) (fixed ℝ)) q31 (fun i => ⟨⟨PUnit.unit, Scenery.Pad (q2 (q4.run (q28.run i))).toScenery⟩, ℝ⟩) (fun i => (Flyer.single (q2
                                                              (q4.run (q28.run i))).toScenery (q6 (q28.run i)) (q8 (q28.run i)) (q10 (q28.run i)) (q29 i)).x) q33 q84 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                              (fixed Production) _ ((showing z View.high).p) _ (fun i => q2 (q4.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q4) q28) :);
                                                              have q88 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Pod z) _ 0 _ (fun i => 0) q85 (Transfer.Prog.rep_read _ _ _ _ _ q86 _ q87) :);
                                                              have q89 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Pod z) (fixed ℝ) q31 0) _ q88 :); have q90 := (Transfer.tr_eq _ _ (ieval q31 0) _ _ _ q89 (Rep.reidx q9 q28) :);
                                                              have q93 := (fun (q91 : ShelfModel.Sample) => q0 (q2 (q4.run (q28.run q91))) (q6 (q28.run q91)) (q8 (q28.run q91)) (q10 (q28.run q91)) (q29 q91) :);
                                                              (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q90 q93) :) :); (Transfer.discharge _ _ (Col z) _ _ q27 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                              (@Transfer.tr_std q4.stage Type ℝ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                              (@Transfer.tr_std q4.stage Type Stamp) q100 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q102 :) :);
                                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q104 :)
                                                            exact Transfer.doneClose _ _ q106); clear s x y A card_x; intro P s x y A); simp [Flyer.single]
theorem card_x' {j} (h : j ≠ 0) : (z.card s x y A).x j = 0 := by (suffices q0 : ∀ (P : Production) {j : Scenery.Pad P.toScenery}, ¬j = 0 → ∀ (s : Stamp) (x y : ℝ)
                                                                    (A : Gal(P.K/ℚ) → Matrix P.L P.L P.K), (Flyer.single P.toScenery s x y A).x j = 0 from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     have q9 := Performance.instZeroElPad._proof_2 (showing z View.high)
                                                                     let q24 := fixed StationField
                                                                     let q25 := (high z).k
                                                                     let q39 := Advert.x (card z s x y A)
                                                                     have q84 := fun (q42 : ShelfModel.Stage) => have q82 := (fun (q43 : ShelfModel.Sample → Production) (q44 : Rep q42 z.p q43) => have q51 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Production) (fixed Production) _ z.p _ q43 (@Transfer.Prog.models_empty q42) q44 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (sceneOf._proof_1 z.p) _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q43 i).toScenery)
                                                                       (@Transfer.Prog.models_empty q42) q52 :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q53 :);
                                                                       have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q24 _ q25 _ (fun i => (q43 i).toStationField) (@Transfer.Prog.models_empty q42) q54 :);
                                                                       have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                       (NF.Gal q25) _ (fun i => Gal((q43 i).K/ℚ)) (@Transfer.Prog.models_empty q42) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                       ((high z).L) _ (fun i => (q43 i).L) (@Transfer.Prog.models_empty q42) (@Transfer.Prog.rep_readType q42 _ _ _ _ q53) :); have q59 := (Transfer.Prog.rep_readType _
                                                                       (fun ρ => ρ.2.L) _ _ q53 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q43 i).L) q58 q59 :);
                                                                       have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q24 _ q25 _ (fun i => (q43 i).toStationField) q60 q54 :); have q62 := (Transfer.Prog.rep_readType _
                                                                       (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i =>
                                                                       Matrix (q43 i).L (q43 i).L (q43 i).K) q57 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q80 := (fun
                                                                       (q45 : ShelfModel.Sample → Stamp) (q46 : Rep q42 s q45) => have q78 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q42 x q47) => have q76 := (fun
                                                                       (q49 : ShelfModel.Sample → ℝ) (q50 : Rep q42 y q49) => have q75 := (fun (q65 : Reidx q42) (q66 : (i : ShelfModel.Sample) → Gal((q43 (q65.run i)).K/ℚ) → Matrix (q43
                                                                       (q65.run i)).L (q43 (q65.run i)).L (q43 (q65.run i)).K) (q67 : Rep q65.stage A q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                                       (fixed Production) _ z.p _ (fun i => q43 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q44 q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Stamp) (fixed Stamp) _ s _ (fun i => q45 (q65.run i)) q68 (Rep.reidx q46 q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q47
                                                                       (q65.run i)) q69 (Rep.reidx q48 q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q49 (q65.run i)) q70 (Rep.reidx q50 q65) :);
                                                                       have q72 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q66 q71 q67 :);
                                                                       have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q68 :); have q74 := (@Transfer.Prog.fits q65.stage
                                                                       ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ =>
                                                                       Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                       ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) (Transfer.Prog.push
                                                                       ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ)
                                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                                                       (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q43 (q65.run i)⟩, q45 (q65.run i)⟩, q47 (q65.run i)⟩, q49
                                                                       (q65.run i)⟩, q66 i⟩) q72 q73 :); (Transfer.doneBase q65.stage _ q74 :) :); (Transfer.discharge _ _ (Col z) _ _ q64 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                       (@Transfer.tr_std q42 Type ℝ) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℝ) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                       (@Transfer.tr_std q42 Type Stamp) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 2) Production) q82 :)
                                                                     have q117 := fun (q1 : ShelfModel.Stage) => have q115 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q113 := (fun (q4 : Reidx q1)
                                                                       (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q111 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run
                                                                       (q6.run i))).toScenery) (q8 : Rep q6.stage j q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z View.high).p) _
                                                                       (fun i => q2 (q4.run (q6.run i))) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx (Rep.reidx q3 q4) q6) :); have q11 := (Transfer.tr_eq _ _ _ _ _ _ q8
                                                                       (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q10) :); have q109 := (fun (q12 : Reidx q6.stage) (q13 : ∀ (i : ShelfModel.Sample), ¬q7 (q12.run i) = 0) =>
                                                                       have q20 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q12.run i))))
                                                                       (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (sceneOf._proof_1 z.p) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run (q6.run
                                                                       (q12.run i)))).toScenery) (@Transfer.Prog.models_empty q12.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q22 :);
                                                                       have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) q24 _ q25 _ (fun i => (q2 (q4.run (q6.run (q12.run i)))).toStationField)
                                                                       (@Transfer.Prog.models_empty q12.stage) q23 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q26 :); have q28 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q25) _ (fun i => Gal((q2 (q4.run (q6.run (q12.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q12.stage) q27 :);
                                                                       have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run (q6.run (q12.run i)))).L)
                                                                       (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q22) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q22 :);
                                                                       have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run (q6.run (q12.run i)))).L) q29 q30 :);
                                                                       have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q24 _ q25 _ (fun i => (q2 (q4.run (q6.run (q12.run i)))).toStationField) q31 q23 :);
                                                                       have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                       (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q2 (q4.run (q6.run (q12.run i)))).L (q2 (q4.run (q6.run (q12.run i)))).L (q2 (q4.run (q6.run
                                                                       (q12.run i)))).K) q28 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q107 := (fun (q14 : ShelfModel.Sample → Stamp)
                                                                       (q15 : Rep q12.stage s q14) => have q105 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : Rep q12.stage x q16) => have q103 := (fun (q18 : ShelfModel.Sample → ℝ)
                                                                       (q19 : Rep q12.stage y q18) => have q102 := (fun (q36 : Reidx q12.stage) (q37 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q6.run (q12.run (q36.run i))))).K/ℚ) → Matrix
                                                                       (q2 (q4.run (q6.run (q12.run (q36.run i))))).L (q2 (q4.run (q6.run (q12.run (q36.run i))))).L (q2 (q4.run (q6.run (q12.run (q36.run i))))).K)
                                                                       (q38 : Rep q36.stage A q37) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Pod z) _ (fun i => Scenery.Pad (q2 (q4.run (q6.run
                                                                       (q12.run (q36.run i))))).toScenery) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                       (@Transfer.Prog.models_empty q36.stage) (@Rep.reidx _ _ _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q12) q36))) :); have q41 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q40 (@Transfer.tr_std q36.stage Type ℝ) :); have q85 := (Rep.reidx (Rep.reidx (Rep.reidx
                                                                       (Rep.reidx q3 q4) q6) q12) q36 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q6.run (q12.run
                                                                       (q36.run i))))) (@Transfer.Prog.models_empty q36.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q14
                                                                       (q36.run i)) q86 (Rep.reidx q15 q36) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q16 (q36.run i)) q87 (Rep.reidx q17 q36) :);
                                                                       have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q18 (q36.run i)) q88 (Rep.reidx q19 q36) :); have q90 := (Transfer.Prog.models_push _
                                                                       (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q37 q89 q38 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                       (Transfer.doneClose _ _ q84) _ q90 :); have q92 := (@Transfer.Prog.models_push q36.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z)
                                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (card z s x y A) (fun i => ⟨PUnit.unit, q2 (q4.run (q6.run (q12.run
                                                                       (q36.run i))))⟩) (fun i => Flyer.single (q2 (q4.run (q6.run (q12.run (q36.run i))))).toScenery (q14 (q36.run i)) (q16 (q36.run i)) (q18 (q36.run i)) (q37 i)) q86 q91 :);
                                                                       have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.x._proof_1 z (card z s x y A)) _ q92 :); have q94 := (@Transfer.Prog.models_push q36.stage
                                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Pod z) (fixed ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pod z)) (fixed ℝ)) q39 (fun i =>
                                                                       ⟨⟨PUnit.unit, Scenery.Pad (q2 (q4.run (q6.run (q12.run (q36.run i))))).toScenery⟩, ℝ⟩) (fun i => (Flyer.single (q2 (q4.run (q6.run (q12.run (q36.run i))))).toScenery
                                                                       (q14 (q36.run i)) (q16 (q36.run i)) (q18 (q36.run i)) (q37 i)).x) q41 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Pod z) _ j _ (fun i => q7
                                                                       (q12.run (q36.run i))) q94 (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q7 q8 q12) q36) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Pod z)
                                                                       (fixed ℝ) q39 j) _ q95 :); have q97 := (Transfer.tr_eq _ _ (ieval q39 j) _ _ _ q96 (@Transfer.tr_std q36.stage ℝ 0) :); have q100 := (fun (q98 : ShelfModel.Sample) =>
                                                                       q0 _ (q13 (q36.run q98)) (q14 (q36.run q98)) (q16 (q36.run q98)) (q18 (q36.run q98)) (q37 q98) :); (Transfer.doneBase q36.stage _ (Transfer.finish _ _ q97 q100) :) :);
                                                                       (Transfer.discharge _ _ (Col z) _ _ q35 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                       (@Transfer.tr_std q12.stage Type ℝ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Stamp) q107 :) :); (Transfer.dischargeProof _ _ _ h _
                                                                       (Transfer.tr_not _ _ q11) q109 :) :); (Transfer.discharge _ _ (Pod z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                                       (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.p q2 q3 q4))) q111 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q113 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q115 :)
                                                                     exact Transfer.doneClose _ _ q117); clear s x y A card_x' j h; intro P j h s x y A); exact if_neg h
@[simp] theorem card_y : (z.card s x y A).y = y := by (suffices q0 : ∀ (P : Production) (s : Stamp) (x y : ℝ) (A : Gal(P.K/ℚ) → Matrix P.L P.L P.K), (Flyer.single P.toScenery s x y A).y = y from (by
                                                          set_option backward.isDefEq.respectTransparency false in
                                                          let q16 := fixed StationField
                                                          let q17 := (high z).k
                                                          have q74 := fun (q32 : ShelfModel.Stage) => have q72 := (fun (q33 : ShelfModel.Sample → Production) (q34 : Rep q32 z.p q33) => have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Production) (fixed Production) _ z.p _ q33 (@Transfer.Prog.models_empty q32) q34 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q41 :);
                                                            have q43 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q33 i).toScenery) (@Transfer.Prog.models_empty q32) q42 :);
                                                            have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                            (q33 i).toStationField) (@Transfer.Prog.models_empty q32) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q45 :);
                                                            have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q33 i).K/ℚ)) (@Transfer.Prog.models_empty q32) q46 :);
                                                            have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q33 i).L) (@Transfer.Prog.models_empty q32)
                                                            (@Transfer.Prog.rep_readType q32 _ _ _ _ q43) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q43 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                            (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q33 i).L) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i =>
                                                            (q33 i).toStationField) q50 q44 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q33 i).L (q33 i).L (q33 i).K) q47 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                            ρ.1.2 → ρ.2) _ _ q53 :); have q70 := (fun (q35 : ShelfModel.Sample → Stamp) (q36 : Rep q32 s q35) => have q68 := (fun (q37 : ShelfModel.Sample → ℝ) (q38 : Rep q32 x q37) =>
                                                            have q66 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q32 y q39) => have q65 := (fun (q55 : Reidx q32) (q56 : (i : ShelfModel.Sample) → Gal((q33 (q55.run i)).K/ℚ) → Matrix (q33
                                                            (q55.run i)).L (q33 (q55.run i)).L (q33 (q55.run i)).K) (q57 : Rep q55.stage A q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _
                                                            (fun i => q33 (q55.run i)) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q34 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i =>
                                                            q35 (q55.run i)) q58 (Rep.reidx q36 q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q37 (q55.run i)) q59 (Rep.reidx q38 q55) :);
                                                            have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q39 (q55.run i)) q60 (Rep.reidx q40 q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
                                                            Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q56 q61 q57 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q58 :);
                                                            have q64 := (@Transfer.Prog.fits q55.stage
                                                            ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ => Flyer ρ.1.1.1.1.2.toScenery)
                                                            (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ =>
                                                            Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ)
                                                            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp)
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q33 (q55.run i)⟩, q35
                                                            (q55.run i)⟩, q37 (q55.run i)⟩, q39 (q55.run i)⟩, q56 i⟩) q62 q63 :); (Transfer.doneBase q55.stage _ q64 :) :); (Transfer.discharge _ _ (Col z) _ _ q54 q65 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q68 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stamp) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Production) q72 :)
                                                          have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q94 := (fun (q4 : Reidx q1)
                                                            (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                                            (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q12 :);
                                                            have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q13 :);
                                                            have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2
                                                            (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q18 :);
                                                            have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q2 (q4.run i)).K/ℚ))
                                                            (@Transfer.Prog.models_empty q4.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L)
                                                            (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q14 :);
                                                            have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L) q21 q22 :);
                                                            have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2 (q4.run i)).toStationField) q23 q15 :); have q25 := (Transfer.Prog.rep_readType _
                                                            (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q2
                                                            (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q20 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q92 := (fun
                                                            (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q4.stage s q6) => have q90 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage x q8) => have q88 := (fun
                                                            (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q4.stage y q10) => have q87 := (fun (q28 : Reidx q4.stage) (q29 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q28.run i))).K/ℚ) → Matrix (q2
                                                            (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).K) (q30 : Rep q28.stage A q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Production)
                                                            (fixed Production) _ z.p _ (fun i => q2 (q4.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q4) q28) :); have q75 := (Transfer.Prog.models_push _
                                                            (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q6 (q28.run i)) q31 (Rep.reidx q7 q28) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q8
                                                            (q28.run i)) q75 (Rep.reidx q9 q28) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q10 (q28.run i)) q76 (Rep.reidx q11 q28) :);
                                                            have q78 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q29 q77 q30 :);
                                                            have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q78 :); have q80 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Production) (fun ρ =>
                                                            Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (card z s x y A) (fun i => ⟨PUnit.unit, q2 (q4.run
                                                            (q28.run i))⟩) (fun i => Flyer.single (q2 (q4.run (q28.run i))).toScenery (q6 (q28.run i)) (q8 (q28.run i)) (q10 (q28.run i)) (q29 i)) q31 q79 :);
                                                            have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.y._proof_1 z (card z s x y A)) _ q80 :); have q82 := (Transfer.tr_eq _ _ (Advert.y (card z s x y A)) _ _ _ q81
                                                            (Rep.reidx q11 q28) :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 (q2 (q4.run (q28.run q83))) (q6 (q28.run q83)) (q8 (q28.run q83)) (q10 (q28.run q83)) (q29 q83) :);
                                                            (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q82 q85) :) :); (Transfer.discharge _ _ (Col z) _ _ q27 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q4.stage Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                            (@Transfer.tr_std q4.stage Type Stamp) q92 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q94 :) :);
                                                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q96 :)
                                                          exact Transfer.doneClose _ _ q98); clear s x y A card_y; intro P s x y A); rfl
@[simp] theorem card_A (j) : (z.card s x y A).A j = A := by (suffices q0 : ∀ (P : Production) (s : Stamp) (x y : ℝ) (A : Gal(P.K/ℚ) → Matrix P.L P.L P.K) (j : Scenery.Pad P.toScenery), (Flyer.single P.toScenery s x y A).A j = A from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q16 := fixed StationField
                                                                let q17 := high z
                                                                let q18 := q17.k
                                                                let q21 := GermKit.U.standard Type
                                                                let q22 := NF.Gal q18
                                                                let q34 := Col z
                                                                let q38 := Advert.A (card z s x y A)
                                                                have q98 := fun (q56 : ShelfModel.Stage) => have q96 := (fun (q57 : ShelfModel.Sample → Production) (q58 : Rep q56 z.p q57) => have q65 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Production) (fixed Production) _ z.p _ q57 (@Transfer.Prog.models_empty q56) q58 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q65 :);
                                                                  have q67 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q57 i).toScenery) (@Transfer.Prog.models_empty q56) q66 :);
                                                                  have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q67 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q18 _
                                                                  (fun i => (q57 i).toStationField) (@Transfer.Prog.models_empty q56) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q69 :);
                                                                  have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => Gal((q57 i).K/ℚ)) (@Transfer.Prog.models_empty q56) q70 :);
                                                                  have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q17.L _ (fun i => (q57 i).L) (@Transfer.Prog.models_empty q56)
                                                                  (@Transfer.Prog.rep_readType q56 _ _ _ _ q67) :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q67 :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) q21 _ q17.L _ (fun i => (q57 i).L) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q18 _ (fun i =>
                                                                  (q57 i).toStationField) q74 q68 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q75 :); have q77 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q21 _ (Params.mat q17) _ (fun i => Matrix (q57 i).L (q57 i).L (q57 i).K) q71 q76 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                  ρ.1.2 → ρ.2) _ _ q77 :); have q94 := (fun (q59 : ShelfModel.Sample → Stamp) (q60 : Rep q56 s q59) => have q92 := (fun (q61 : ShelfModel.Sample → ℝ) (q62 : Rep q56 x q61) =>
                                                                  have q90 := (fun (q63 : ShelfModel.Sample → ℝ) (q64 : Rep q56 y q63) => have q89 := (fun (q79 : Reidx q56) (q80 : (i : ShelfModel.Sample) → Gal((q57
                                                                  (q79.run i)).K/ℚ) → Matrix (q57 (q79.run i)).L (q57 (q79.run i)).L (q57 (q79.run i)).K) (q81 : Rep q79.stage A q80) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Production) (fixed Production) _ z.p _ (fun i => q57 (q79.run i)) (@Transfer.Prog.models_empty q79.stage) (Rep.reidx q58 q79) :); have q83 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q59 (q79.run i)) q82 (Rep.reidx q60 q79) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i =>
                                                                  q61 (q79.run i)) q83 (Rep.reidx q62 q79) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q63 (q79.run i)) q84 (Rep.reidx q64 q79) :);
                                                                  have q86 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q34 _ A _ q80 q85 q81 :);
                                                                  have q87 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q82 :); have q88 := (@Transfer.Prog.fits q79.stage
                                                                  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ =>
                                                                  Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                  ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q34 (Transfer.Prog.push
                                                                  ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ)
                                                                  (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                                                  (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q57 (q79.run i)⟩, q59 (q79.run i)⟩, q61 (q79.run i)⟩, q63
                                                                  (q79.run i)⟩, q80 i⟩) q86 q87 :); (Transfer.doneBase q79.stage _ q88 :) :); (Transfer.discharge _ _ q34 _ _ q78 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                  (@Transfer.tr_std q56 Type ℝ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℝ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                  (@Transfer.tr_std q56 Type Stamp) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 2) Production) q96 :)
                                                                have q128 := fun (q1 : ShelfModel.Stage) => have q126 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q124 := (fun (q4 : Reidx q1)
                                                                  (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2
                                                                  (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q12 :);
                                                                  have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery)
                                                                  (@Transfer.Prog.models_empty q4.stage) q13 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q14 :);
                                                                  have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q18 _ (fun i => (q2 (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q15 :);
                                                                  have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q22 _ (fun i => Gal((q2
                                                                  (q4.run i)).K/ℚ)) (@Transfer.Prog.models_empty q4.stage) q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q17.L _ (fun i => (q2 (q4.run i)).L)
                                                                  (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q14 :);
                                                                  have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ q17.L _ (fun i => (q2 (q4.run i)).L) q24 q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  StationField) q16 _ q18 _ (fun i => (q2 (q4.run i)).toStationField) q26 q15 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q27 :);
                                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (Params.mat q17) _ (fun i => Matrix (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q23 q28 :);
                                                                  have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q122 := (fun (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q4.stage s q6) => have q120 := (fun
                                                                  (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage x q8) => have q118 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q4.stage y q10) => have q117 := (fun
                                                                  (q31 : Reidx q4.stage) (q32 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q31.run i))).K/ℚ) → Matrix (q2 (q4.run (q31.run i))).L (q2 (q4.run (q31.run i))).L (q2 (q4.run
                                                                  (q31.run i))).K) (q33 : Rep q31.stage A q32) => have q115 := (fun (q35 : Reidx q31.stage) (q36 : (i : ShelfModel.Sample) → Scenery.Pad (q2 (q4.run (q31.run
                                                                  (q35.run i)))).toScenery) (q37 : Rep q35.stage j q36) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ ((showing z View.high).p) _
                                                                  (fun i => q2 (q4.run (q31.run (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q31) q35) :);
                                                                  have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Scenery.Pad ρ.2.toScenery) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (Pod z) _ (fun i =>
                                                                  Scenery.Pad (q2 (q4.run (q31.run (q35.run i)))).toScenery) (@Transfer.Prog.models_empty q35.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1
                                                                  (sceneOf z.p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _
                                                                  (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q31) q35)))) :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q18 _ (fun i => (q2 (q4.run (q31.run (q35.run i)))).toStationField)
                                                                  (@Transfer.Prog.models_empty q35.stage) q42 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q43 :); have q45 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q21 _ q22 _ (fun i => Gal((q2 (q4.run (q31.run (q35.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q35.stage) q44 :); have q46 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run (q31.run (q35.run i)))).toScenery) (@Transfer.Prog.models_empty q35.stage)
                                                                  (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q35.stage) (Rep.reidx
                                                                  (Rep.reidx (Rep.reidx q3 q4) q31) q35))) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) q21 _ q17.L _ (fun i => (q2 (q4.run (q31.run (q35.run i)))).L) (@Transfer.Prog.models_empty q35.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Type) q21 _ q17.L _ (fun i => (q2 (q4.run (q31.run (q35.run i)))).L) q48 q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q18 _ (fun i => (q2
                                                                  (q4.run (q31.run (q35.run i)))).toStationField) q49 q42 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q50 :);
                                                                  have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q21 _ (Params.mat q17) _ (fun i => Matrix (q2 (q4.run (q31.run (q35.run i)))).L (q2 (q4.run (q31.run (q35.run i)))).L
                                                                  (q2 (q4.run (q31.run (q35.run i)))).K) q45 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _
                                                                  (fun ρ => Type) q21 _ q34 _ (fun i => Gal((q2 (q4.run (q31.run (q35.run i)))).K/ℚ) → Matrix (q2 (q4.run (q31.run (q35.run i)))).L (q2 (q4.run (q31.run (q35.run i)))).L (q2
                                                                  (q4.run (q31.run (q35.run i)))).K) q41 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run (q31.run
                                                                  (q35.run i)))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q31) q35) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
                                                                  (fixed Stamp) _ s _ (fun i => q6 (q31.run (q35.run i))) q55 (Rep.reidx (Rep.reidx q7 q31) q35) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _
                                                                  (fun i => q8 (q31.run (q35.run i))) q99 (Rep.reidx (Rep.reidx q9 q31) q35) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q10 (q31.run
                                                                  (q35.run i))) q100 (Rep.reidx (Rep.reidx q11 q31) q35) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                  Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q34 _ A _ (fun i => q32 (q35.run i)) q101 (@Rep.reidx _ q34 _ A q32 q33 q35) :);
                                                                  have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ q102 :); have q104 := (@Transfer.Prog.models_push q35.stage ((_ : PUnit.{1}) × Production)
                                                                  (fun ρ => Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (card z s x y A) (fun i =>
                                                                  ⟨PUnit.unit, q2 (q4.run (q31.run (q35.run i)))⟩) (fun i => Flyer.single (q2 (q4.run (q31.run (q35.run i)))).toScenery (q6 (q31.run (q35.run i))) (q8 (q31.run (q35.run i)))
                                                                  (q10 (q31.run (q35.run i))) (q32 (q35.run i))) q55 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.A._proof_1 z (card z s x y A)) _ q104 :);
                                                                  have q106 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Pod z) q34) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                  (fun ρ => Type) q21 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q21 Transfer.Prog.empty (Pod z)) q34) q38 (fun i => ⟨⟨PUnit.unit, Scenery.Pad (q2 (q4.run (q31.run
                                                                  (q35.run i)))).toScenery⟩, Gal((q2 (q4.run (q31.run (q35.run i)))).K/ℚ) → Matrix (q2 (q4.run (q31.run (q35.run i)))).L (q2 (q4.run (q31.run (q35.run i)))).L (q2 (q4.run
                                                                  (q31.run (q35.run i)))).K⟩) (fun i => (Flyer.single (q2 (q4.run (q31.run (q35.run i)))).toScenery (q6 (q31.run (q35.run i))) (q8 (q31.run (q35.run i))) (q10 (q31.run
                                                                  (q35.run i))) (q32 (q35.run i))).A) q54 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (Pod z) _ j _ q36 q106 q37 :);
                                                                  have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Pod z) q34 q38 j) _ q107 :); have q109 := (Transfer.tr_eq _ _ (ieval q38 j) _ _ _ q108
                                                                  (@Rep.reidx _ q34 _ A q32 q33 q35) :); have q113 : (∀ (q110 : ShelfModel.Sample), (Flyer.single (q2 (q4.run (q31.run (q35.run q110)))).toScenery (q6 (q31.run (q35.run q110)))
                                                                                                           (q8 (q31.run (q35.run q110))) (q10 (q31.run (q35.run q110))) (q32 (q35.run q110))).A (q36 q110) = q32 (q35.run q110)) := (fun
                                                                  (q110 : ShelfModel.Sample) => let q111 := (q31.run (q35.run q110) :); (q0 (q2 (q4.run q111)) (q6 q111) (q8 q111) (q10 q111) (q32 (q35.run q110)) (q36 q110) :) :);
                                                                  (Transfer.doneBase q35.stage _ (Transfer.finish _ _ q109 q113) :) :); (Transfer.discharge _ _ (Pod z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                  (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.p _ (Rep.reidx q3 q4) q31))) q115 :) :); (Transfer.discharge _ _ q34 _ _ q30 q117 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q120 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Stamp) q122 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q124 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q126 :)
                                                                exact Transfer.doneClose _ _ q128); clear s x y A card_A j; intro P s x y A j); rfl

@[simp] theorem card_total : (z.card s x y A).total = x := by
  (suffices q0 : ∀ (P : Production) (s : Stamp) (x y : ℝ) (A : Gal(P.K/ℚ) → Matrix P.L P.L P.K), ∑ j, (Flyer.single P.toScenery s x y A).x j = x from (by
      set_option backward.isDefEq.respectTransparency false in
      let q16 := fixed StationField
      let q17 := (high z).k
      have q74 := fun (q32 : ShelfModel.Stage) => have q72 := (fun (q33 : ShelfModel.Sample → Production) (q34 : Rep q32 z.p q33) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q33
        (@Transfer.Prog.models_empty q32) q34 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i =>
        (q33 i).toScenery) (@Transfer.Prog.models_empty q32) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _
        (fun i => (q33 i).toStationField) (@Transfer.Prog.models_empty q32) q44 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (NF.Gal q17) _ (fun i => Gal((q33 i).K/ℚ)) (@Transfer.Prog.models_empty q32) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i =>
        (q33 i).L) (@Transfer.Prog.models_empty q32) (@Transfer.Prog.rep_readType q32 _ _ _ _ q43) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q43 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q33 i).L) q48 q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q33 i).toStationField) q50 q44 :);
        have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q33 i).L
        (q33 i).L (q33 i).K) q47 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q53 :); have q70 := (fun (q35 : ShelfModel.Sample → Stamp) (q36 : Rep q32 s q35) => have q68 := (fun (q37 : ShelfModel.Sample → ℝ)
        (q38 : Rep q32 x q37) => have q66 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q32 y q39) => have q65 := (fun (q55 : Reidx q32) (q56 : (i : ShelfModel.Sample) → Gal((q33 (q55.run i)).K/ℚ) → Matrix (q33 (q55.run i)).L (q33
        (q55.run i)).L (q33 (q55.run i)).K) (q57 : Rep q55.stage A q56) => have q58 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q33 (q55.run i)) (@Transfer.Prog.models_empty q55.stage)
        (Rep.reidx q34 q55) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q35 (q55.run i)) q58 (Rep.reidx q36 q55) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _
        (fun i => q37 (q55.run i)) q59 (Rep.reidx q38 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _ (fun i => q39 (q55.run i)) q60 (Rep.reidx q40 q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q56 q61 q57 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Flyer ρ.2.toScenery) _ _ q58 :); have q64 := (@Transfer.Prog.fits q55.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ => Flyer ρ.1.1.1.1.2.toScenery) (fun ρ =>
        Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z)
        (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
        ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q33 (q55.run i)⟩, q35
        (q55.run i)⟩, q37 (q55.run i)⟩, q39 (q55.run i)⟩, q56 i⟩) q62 q63 :); (Transfer.doneBase q55.stage _ q64 :) :); (Transfer.discharge _ _ (Col z) _ _ q54 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32 Type ℝ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℝ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Stamp) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Production) q72 :)
      have q98 := fun (q1 : ShelfModel.Stage) => have q96 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q94 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 z.p) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q13 :);
        have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q14 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2 (q4.run i)).toStationField)
        (@Transfer.Prog.models_empty q4.stage) q15 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q17) _
        (fun i => Gal((q2 (q4.run i)).K/ℚ)) (@Transfer.Prog.models_empty q4.stage) q19 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L)
        (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q14) :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q14 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q4.run i)).L) q21 q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q16 _ q17 _ (fun i => (q2 (q4.run i)).toStationField) q23 q15 :);
        have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q2
        (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q20 q25 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q92 := (fun (q6 : ShelfModel.Sample → Stamp) (q7 : Rep q4.stage s q6) =>
        have q90 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q4.stage x q8) => have q88 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q4.stage y q10) => have q87 := (fun (q28 : Reidx q4.stage) (q29 : (i : ShelfModel.Sample) → Gal((q2
        (q4.run (q28.run i))).K/ℚ) → Matrix (q2 (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).L (q2 (q4.run (q28.run i))).K) (q30 : Rep q28.stage A q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q4) q28) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q6
        (q28.run i)) q31 (Rep.reidx q7 q28) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q8 (q28.run i)) q75 (Rep.reidx q9 q28) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ y _
        (fun i => q10 (q28.run i)) q76 (Rep.reidx q11 q28) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q29 q77 q30 :);
        have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q74) _ q78 :); have q80 := (@Transfer.Prog.models_push q28.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p) (card z s x y A) (fun i => ⟨PUnit.unit, q2 (q4.run (q28.run i))⟩) (fun i => Flyer.single (q2 (q4.run (q28.run i))).toScenery (q6
        (q28.run i)) (q8 (q28.run i)) (q10 (q28.run i)) (q29 i)) q31 q79 :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.total._proof_1 z (card z s x y A)) _ q80 :); have q82 := (Transfer.tr_eq _ _ (Advert.total
        (card z s x y A)) _ _ _ q81 (Rep.reidx q9 q28) :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 (q2 (q4.run (q28.run q83))) (q6 (q28.run q83)) (q8 (q28.run q83)) (q10 (q28.run q83)) (q29 q83) :); (Transfer.doneBase q28.stage _
        (Transfer.finish _ _ q82 q85) :) :); (Transfer.discharge _ _ (Col z) _ _ q27 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q4.stage Type ℝ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q4.stage Type Stamp) q92 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q94 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q96 :)
      exact Transfer.doneClose _ _ q98); clear s x y A card_total; intro P s x y A); simp [Flyer.single]

@[simp] theorem card_earn : (z.card s x y A).earn = x + y - s.mu := by
  simp [Advert.earn]

theorem size_zero : z.Size 0 := ⟨le_rfl,sq_nonneg _⟩

theorem size_master : z.Size z.master := ⟨sq_nonneg _,le_rfl⟩

theorem master_min : 2 ≤ z.master := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                         have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                         let q6 := Tropic.Step.one q5
                                         have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) q6) (@Iff.refl _) q3
                                         have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                         let q9 := Scale.v (high z).u
                                         have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (high z).bar q6) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                         let q11 := bar z ^ 2
                                         have q12 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (high z).bar) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                           Tropic.Op.sub q5 2 q11)) }) 1 ((high z).bar) 11 rfl rfl
                                         have q13 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (high z).bar) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                           Tropic.Op.sub q5 2 q11)) }) 2 q11 11 rfl rfl
                                         have q14 := Tropic.Mag.ofPow _ _ _ _ q12 _ _ q13 _ (@Eq.refl (Obj.El (fixed ℝ)) q11) (Tropic.Step.cmp_z _ _ _ _ q10)
                                         have q15 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q14)
                                         have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl))) _ q15
                                         have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.rscale q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl) q6 _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q11 _ q13 _ _ (@Tropic.spot_intro q5 _ 3 _ 11 rfl rfl)
                                           (@Tropic.Op.subRow q5 _ q11)))
                                         have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (high z).bar) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                           Tropic.Op.sub q5 2 q11)) }) 4 (Tropic.Op.sub q5 2 q11) 11 rfl rfl
                                         have q24 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (high z).bar) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                           Tropic.Op.sub q5 2 q11)) }) 0 q6 11 rfl rfl
                                         have q30 := fun (q28 : Tropic.Good q5 true true q11) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q11 1 (@Eq.refl (Obj.El (fixed ℝ)) q11))
                                           (@Tropic.Step.sign_zero q5 q11 (@Tropic.Step.pow_even q5 _ q11 1 (@Eq.refl (Obj.El (fixed ℝ)) q11)) q28))
                                         have q35 := fun (q33 : Tropic.Good q5 false false q11) => Tropic.Step.cmp_z _ _ _ _ q10 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q11 1 (@Eq.refl (Obj.El (fixed ℝ)) q11)) q33)
                                         have q38 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (high z).bar) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                           Tropic.Op.sub q5 2 q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 11 2))))))) 11 rfl rfl
                                         have q40 := fun (q1 : ¬2 ≤ master z) => have q21 := (fun (q19 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 2 q11)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 _ q11)
                                           (@Tropic.Step.sign_cover q5 _ q19)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q22 (Classical.byContradiction q21) :); have q32 := (fun (q17 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q11 q6) =>
                                           have q25 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q24 q17) 2 :); have q26 := (Tropic.Lin.plus _ _ _ _ _ q25
                                           (Tropic.Pack.spot (Nat.pow 11 4)) q23 :); have q27 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q18) _ q26 :); (Tropic.Lin.finish q5
                                           ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => (high z).bar) (Tropic.fork q5 2 (fun h => q11) (Tropic.fork q5 3 (fun h => 2) fun h =>
                                           Tropic.Op.sub q5 2 q11)) }) true q11 true (Tropic.Pack.spot (Nat.pow 11 2)) q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 11 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4))
                                           (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 2)
                                           (Tropic.Pack.spot (Nat.pow 11 4)))) q27 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q30 :) :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl)
                                           (Classical.byContradiction q32) q35 (Tropic.Mag.twoMark q5 q9) :); have q37 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 _ q9 q9 q6 _
                                           (@Tropic.spot_intro q5 _ 0 q6 11 rfl rfl) _ _ q12 q10 q8) _ q36 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q12 q10 q8 _ (Tropic.Mag.plus _ _ _ _ q16 _ q37) q38 :);
                                           (Tropic.Mag.finish _ _ q39 :)
                                         exact Classical.byContradiction q40)

theorem handy_zero : z.Handy 0 := by
  rw [Handy,z.high.priceB_zero]; exact sq_nonneg _

theorem handy_one : z.Handy 1 := by
  rw [Handy,z.high.priceB_one]; exact sq_nonneg _

variable {s x y A}

theorem card_fit (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Fit := by
  simp only [Advert.Fit,card_s,card_y,card_A]
  refine ⟨fun j => ?_,hy.1,hy.2,hs.1,hs.2.1,hs.2.2,fun _ => ha⟩
  by_cases h : j = 0
  · rw [h,card_x]; exact hx
  · rw [card_x' _ _ _ _ _ h]; exact z.size_zero

/-- Pristine cube layout: pad 0, no output, incidental stamp. -/
def cube (x : ℝˢ) := z.card default x 0 0

theorem cube_fit (hx : z.Size x) : (z.cube x).Fit := by
  refine z.card_fit ?_ hx z.size_zero z.handy_zero
  have h := z.master_min
  (suffices q0 : ∀ (P : Production), Nat.cast (nat_lit 2) ≤ P.bar ^ OfNat.ofNat (nat_lit 2) → Stamp.t default ≤ P.bar ^ OfNat.ofNat (nat_lit 2) ∧ (Stamp.toBand default).b ≤ P.bar ^ OfNat.ofNat
     (nat_lit 2) ∧ (Stamp.toBand default).a⁻¹ ≤ P.bar ^ OfNat.ofNat (nat_lit 2) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := fixed ℝ
      have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q9 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (bar z)
      let q19 : Slot := default
      have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q44 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage ℝ (Nat.cast 2)) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Production)
        (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q10 :); have q12 := (Transfer.Prog.models_push _
        (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) q11 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 (sceneOf z.p)) _ q12 :);
        have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (bar z) _ (fun i => (q2 (q4.run i)).bar) (@Transfer.Prog.models_empty q4.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (master z) _ (fun i => (q2
        (q4.run i)).bar ^ 2 :) q8 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q14) :); have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q43 := (fun (q17 : Reidx q4.stage)
        (q18 : (∀ (i : ShelfModel.Sample), Nat.cast 2 ≤ (q2 (q4.run (q17.run i))).bar ^ 2 :)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q19 _ (fun i => default) (@Transfer.Prog.models_empty q17.stage)
        (@Transfer.tr_std q17.stage Stamp default) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q19) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.t q19) _ (fun (i : ShelfModel.Sample) =>
        Stamp.t default) (@Transfer.Prog.models_empty q17.stage) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run (q17.run i))).toScenery)
        (@Transfer.Prog.models_empty q17.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q17.stage) (@Rep.reidx _ _ _ z.p _
        (Rep.reidx q3 q4) q17))) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 (sceneOf z.p)) _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (bar z) _ (fun i => (q2 (q4.run (q17.run i))).bar)
        (@Transfer.Prog.models_empty q17.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (master z) _ (fun i => (q2 (q4.run (q17.run i))).bar ^ 2 :) q22 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q25) :);
        have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q19) _ q20 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
        (Slot.I q19) _ (fun (i : ShelfModel.Sample) => Stamp.toBand default) (@Transfer.Prog.models_empty q17.stage) q28 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I q19)) _ q29 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.b q19) _ (fun (i : ShelfModel.Sample) => (Stamp.toBand default).b) (@Transfer.Prog.models_empty q17.stage) q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q6 _ (master z) _ (fun i => (q2 (q4.run (q17.run i))).bar ^ 2 :) q31 (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q25) :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q32 :);
        have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I q19)) _ q29 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (Slot.a q19) _ (fun (i : ShelfModel.Sample) => (Stamp.toBand default).a)
        (@Transfer.Prog.models_empty q17.stage) q34 :); have q36 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.a q19)) _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ ((Slot.a q19)⁻¹) _
        (fun (i : ShelfModel.Sample) => (Stamp.toBand default).a⁻¹) (@Transfer.Prog.models_empty q17.stage) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q6 _ (master z) _ (fun i => (q2 (q4.run (q17.run i))).bar ^ 2 :) q37
        (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q25) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q38 :); have q40 := (Transfer.tr_and _ _ _ _ q27 (Transfer.tr_and _ _ _ _ q33 q39) :); have q42 := (Transfer.finish
        (Spot z q19) _ q40 (fun (q41 : ShelfModel.Sample) => q0 _ (q18 q41)) :); (Transfer.doneBase q17.stage _ q42 :) :); (Transfer.dischargeProof _ _ _ h _ q16 q43 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q46 :)
      exact Transfer.doneClose _ _ q48); clear h; intro P h)
  refine ⟨le_trans ?_ h,h,le_trans ?_ h⟩
  · change 1 ≤ _; norm_num
  · change (1:ℝ)⁻¹ ≤ _; norm_num

def tab := z.master + 2*z.master

theorem card_ready (s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Ready z.tab := by
  have p := z.np
  have m : 0 < z.master := by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                               let q4 := (high z).bar
                               let q5 := bar z ^ 2
                               have q10 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (high z).u) q4 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                               have q11 := fun (q1 : ¬0 < master z) => have q7 := (fun (q6 : ¬Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ q5) q6) :); have q8 := (Tropic.Step.sign_zero _ _
                                 (Tropic.Step.pow_even q3 q4 q5 1 rfl) (Classical.byContradiction q7) :); have q9 := (@Iff.mp (Tropic.Good q3 false false q5) (Tropic.Good q3 false false q4) (Tropic.Step.pow_zero_link q3 q4 q5 1 rfl) q8 :);
                                 (Tropic.Step.cmp_z _ _ _ _ q10 q9 :)
                               exact Classical.byContradiction q11)
  (suffices q0 : ∀ (P : Production), ∀ {x12 : ℝ}, (0 ≤ x12 ∧ x12 ≤ P.bar ^ 2) → ∀ {x14 : ℝ}, (0 ≤ x14 ∧ x14 ≤ P.bar ^ 2) → ∀ {x16 : (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
                                                                                                                                ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
                                                                                                                                ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K}, (commonPrice x16 / Nat.cast P.dial.n ≤ P.bar ^ 2) → (@LT.lt ℝ _ 0
     (Nat.cast P.dial.n)) → OfNat.ofNat (nat_lit 0) < P.bar ^ OfNat.ofNat (nat_lit 2) → ∀ (s : Stamp), ∃ (d : NumberField.RingOfIntegers P.K), Flyer.room (Flyer.single P.toScenery s x12 x14 x16) d (P.bar ^ OfNat.ofNat (nat_lit 2) + Nat.cast
     (nat_lit 2) * P.bar ^ OfNat.ofNat (nat_lit 2)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q9 := fixed ℝ
      have q14 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (bar z)
      let q15 := sceneOf z.p
      let q18 := fixed Scenery
      let q22 := master z
      let q44 := fixed StationField
      let q45 := high z
      let q46 := q45.k
      let q49 := NF.Gal q46
      let q51 := q45.L
      let q62 := q45.n
      have q63 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.total A) (hnatCast q62)
      have q148 := fun (q106 : ShelfModel.Stage) => have q146 := (fun (q107 : ShelfModel.Sample → Production) (q108 : Rep q106 z.p q107) => have q115 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ q107
        (@Transfer.Prog.models_empty q106) q108 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q18 _ q15 _ (fun i => (q107 i).toScenery)
        (@Transfer.Prog.models_empty q106) q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q15) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => StationField) q44 _ q46 _ (fun i =>
        (q107 i).toStationField) (@Transfer.Prog.models_empty q106) q118 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q49 _ (fun i => Gal((q107 i).K/ℚ)) (@Transfer.Prog.models_empty q106) q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q51 _ (fun i => (q107 i).L)
        (@Transfer.Prog.models_empty q106) (@Transfer.Prog.rep_readType q106 _ _ _ _ q117) :); have q123 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q117 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q51 _ (fun i => (q107 i).L) q122 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => StationField) q44 _ q46 _ (fun i => (q107 i).toStationField) q124 q118 :);
        have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat q45) _ (fun i => Matrix (q107 i).L
        (q107 i).L (q107 i).K) q121 q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q127 :); have q144 := (fun (q109 : ShelfModel.Sample → Stamp) (q110 : Rep q106 s q109) => have q142 := (fun
        (q111 : ShelfModel.Sample → ℝ) (q112 : Rep q106 x q111) => have q140 := (fun (q113 : ShelfModel.Sample → ℝ) (q114 : Rep q106 y q113) => have q139 := (fun (q129 : Reidx q106) (q130 : (i : ShelfModel.Sample) → Gal((q107
        (q129.run i)).K/ℚ) → Matrix (q107 (q129.run i)).L (q107 (q129.run i)).L (q107 (q129.run i)).K) (q131 : Rep q129.stage A q130) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q107 (q129.run i))
        (@Transfer.Prog.models_empty q129.stage) (Rep.reidx q108 q129) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q109 (q129.run i)) q132 (Rep.reidx q110 q129) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ x _ (fun i => q111 (q129.run i)) q133 (Rep.reidx q112 q129) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ y _ (fun i => q113 (q129.run i)) q134
        (Rep.reidx q114 q129) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ q130 q135 q131 :); have q137 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Flyer ρ.2.toScenery) _ _ q132 :); have q138 := (@Transfer.Prog.fits q129.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ =>
        Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ =>
        Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) q9 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp)
        (fun ρ => ℝ) q9 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) s) x) y) A) (Adverts z) (fun i =>
        ⟨⟨⟨⟨⟨PUnit.unit, q107 (q129.run i)⟩, q109 (q129.run i)⟩, q111 (q129.run i)⟩, q113 (q129.run i)⟩, q130 i⟩) q136 q137 :); (Transfer.doneBase q129.stage _ q138 :) :); (Transfer.discharge _ _ (Col z) _ _ q128 q139 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type ℝ) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type ℝ) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q106 Type Stamp) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 2) Production) q146 :)
      have q157 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q190 := fun (q1 : ShelfModel.Stage) => have q188 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q186 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage ℝ 0) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
        (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q16 :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Scenery) q18 _ q15 _ (fun i => (q2 (q5.run i)).toScenery) (@Transfer.Prog.models_empty q5.stage) q17 :); have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q15) _ q19 :); have q21 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ (bar z) _ (fun i => (q2 (q5.run i)).bar) (@Transfer.Prog.models_empty q5.stage) q20 :); have q184 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q5.stage x q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q9 _ x _ q7 q10 q8 :); have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ x _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q22 _ (fun i => (q2 (q5.run i)).bar ^ 2 :) q13 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q21) :); have q24 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :);
        have q182 := (fun (q25 : Reidx q5.stage) (q26 : (∀ (i : ShelfModel.Sample), 0 ≤ q7 (q25.run i) ∧ q7 (q25.run i) ≤ (q2 (q5.run (q25.run i))).bar ^ 2 :)) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ 0) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q18 _ q15 _ (fun i => (q2 (q5.run (q25.run i))).toScenery)
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q18 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q25.stage) (@Rep.reidx _ q4 _ z.p _
        (Rep.reidx q3 q5) q25))) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q15) _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (bar z) _ (fun i => (q2 (q5.run (q25.run i))).bar)
        (@Transfer.Prog.models_empty q25.stage) q34 :); have q180 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q25.stage y q27) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ y _ q27 q29 q28 :);
        have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ y _ q27 (@Transfer.Prog.models_empty q25.stage) q28 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q9 _ q22 _ (fun i => (q2 (q5.run (q25.run i))).bar ^ 2 :) q32 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q35) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q36 :); have q178 := (fun
        (q38 : Reidx q25.stage) (q39 : (∀ (i : ShelfModel.Sample), 0 ≤ q27 (q38.run i) ∧ q27 (q38.run i) ≤ (q2 (q5.run (q25.run (q38.run i)))).bar ^ 2 :)) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _
        (fun i => q2 (q5.run (q25.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q25) q38) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q40 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q18 _ q15 _ (fun i => (q2 (q5.run (q25.run (q38.run i)))).toScenery) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (snapshot._proof_1 q15) _ q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q44 _ q46 _ (fun i => (q2 (q5.run (q25.run (q38.run i)))).toStationField) (@Transfer.Prog.models_empty q38.stage) q43 :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q47 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q49 _ (fun i => Gal((q2 (q5.run (q25.run (q38.run i)))).K/ℚ))
        (@Transfer.Prog.models_empty q38.stage) q48 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q51 _ (fun i => (q2 (q5.run (q25.run (q38.run i)))).L) (@Transfer.Prog.models_empty q38.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q42 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q51 _ (fun i => (q2 (q5.run
        (q25.run (q38.run i)))).L) q52 q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) q44 _ q46 _ (fun i => (q2 (q5.run (q25.run (q38.run i)))).toStationField) q54 q43 :); have q56 := (Transfer.Prog.rep_readType _
        (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat q45) _ (fun i => Matrix (q2 (q5.run (q25.run (q38.run i)))).L (q2 (q5.run (q25.run
        (q38.run i)))).L (q2 (q5.run (q25.run (q38.run i)))).K) q50 q56 :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q177 := (fun (q59 : Reidx q38.stage) (q60 : (i : ShelfModel.Sample) → Gal((q2
        (q5.run (q25.run (q38.run (q59.run i))))).K/ℚ) → Matrix (q2 (q5.run (q25.run (q38.run (q59.run i))))).L (q2 (q5.run (q25.run (q38.run (q59.run i))))).L (q2 (q5.run (q25.run (q38.run (q59.run i))))).K) (q61 : Rep q59.stage A q60) =>
        have q64 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q18 _ q15 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run i))))).toScenery) (@Transfer.Prog.models_empty q59.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q18
        (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q59.stage) (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q25) q38) q59))) :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q15) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q44 _ q46 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run i))))).toStationField)
        (@Transfer.Prog.models_empty q59.stage) q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q49 _ (fun i => Gal((q2 (q5.run (q25.run (q38.run (q59.run i))))).K/ℚ)) q66
        (@Transfer.Prog.rep_readType _ _ _ _ _ q66) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q51 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run i))))).L) q67
        (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q51 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run i))))).L) q68
        (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → Matrix ρ.1.2 ρ.2 ρ.1.1.1.2.K) (Arr q49 (NF.mat q46 q51 q51)) _ A _ q60 q69 q61 :);
        have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@NF.total._proof_1 q46 q51 q51 q49 A) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (NF.total A) _ (fun i => commonPrice (q60 i))
        (@Transfer.Prog.models_empty q59.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q15) _ q64 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q62 _ (fun i => (q2 (q5.run (q25.run
        (q38.run (q59.run i))))).dial.n) (@Transfer.Prog.models_empty q59.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q62) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q9 _ (hnatCast q62) _ (fun i => Nat.cast (q2 (q5.run (q25.run (q38.run (q59.run i))))).dial.n) q72 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (Params.priceB q45 A) _ (fun i => commonPrice
        (q60 i) / Nat.cast (q2 (q5.run (q25.run (q38.run (q59.run i))))).dial.n) (@Transfer.Prog.models_empty q59.stage) (Transfer.Prog.rep_read _ _ _ _ _ q63 _ q76) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q22 _
        (fun i => (q2 (q5.run (q25.run (q38.run (q59.run i))))).bar ^ 2 :) q77 (@Transfer.Prog.rep_read _ _ _ _ _ q9 q14 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q59.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q9 (snapshot._proof_6 q15) _ q64))) :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q78 :); have q176 := (fun (q80 : Reidx q59.stage)
        (q81 : (∀ (i : ShelfModel.Sample), commonPrice (q60 (q80.run i)) / Nat.cast (q2 (q5.run (q25.run (q38.run (q59.run (q80.run i)))))).dial.n ≤ (q2 (q5.run (q25.run (q38.run (q59.run (q80.run i)))))).bar ^ 2 :)) =>
        have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q80.stage) (@Transfer.tr_std q80.stage ℝ 0) :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q25) q38) q59) q80)) :);
        have q84 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q18 _ q15 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run (q80.run i)))))).toScenery) (@Transfer.Prog.models_empty q80.stage) q83 :);
        have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q15) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n z) _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run (q80.run i)))))).dial.n)
        (@Transfer.Prog.models_empty q80.stage) q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (n z)) _ q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (hnatCast (n z)) _
        (fun i => Nat.cast (q2 (q5.run (q25.run (q38.run (q59.run (q80.run i)))))).dial.n) q82 q87 :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q88 :); have q149 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q8 q25) q38) q59) q80 :); have q152 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q38) q59) q80 :); have q175 := (fun (q90 : Reidx q80.stage) (q91 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q2 (q5.run (q25.run
        (q38.run (q59.run (q80.run (q90.run i))))))).dial.n)) => have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q90.stage) (@Transfer.tr_std q90.stage ℝ 0) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run i))))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ z.p _
        (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q25) q38) q59) q80) q90) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q18 _ q15 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run i))))))).toScenery) (@Transfer.Prog.models_empty q90.stage) q94 :);
        have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q15) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (bar z) _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run i))))))).bar)
        (@Transfer.Prog.models_empty q90.stage) q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q22 _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run i))))))).bar ^ 2 :) q92
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q97) :); have q99 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q98 :); have q174 := (fun (q100 : Reidx q90.stage) (q101 : (∀ (i : ShelfModel.Sample), 0 < (q2 (q5.run (q25.run
        (q38.run (q59.run (q80.run (q90.run (q100.run i)))))))).bar ^ 2 :)) => have q104 := (Rep.reidx (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (@Rep.reidx _ q4 _ z.p _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q25) q38) q59) q80) q90) q100 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run (q100.run i))))))))
        (@Transfer.Prog.models_empty q100.stage) q104 :); have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q15) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q18 _ q15 _ _ (@Transfer.Prog.models_empty q100.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ q18 (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q100.stage) q104))) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _
        (bar z) _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run (q100.run i)))))))).bar) (@Transfer.Prog.models_empty q100.stage) q158 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q22 _ (fun i => (q2
        (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run (q100.run i)))))))).bar ^ 2 :) (@Transfer.Prog.models_empty q100.stage) (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q159) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul 2 q22) _ (@Transfer.Prog.models_push _ _ _ q9 _ q22 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q9 _ _ _ _ (@Transfer.Prog.models_empty q100.stage) (@Transfer.tr_std _ ℝ _))
        (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q159)) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (2 * q22) _ (fun i => Nat.cast 2 * (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run
        (q100.run i)))))))).bar ^ 2 :) q160 q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q22 (2 * q22)) _ q162 :); have q172 := (fun (q102 : ShelfModel.Sample → Stamp)
        (q103 : Rep q100.stage s q102) => have q150 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q102 q105 q103 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ x _ (fun i => q7 (q25.run (q38.run
        (q59.run (q80.run (q90.run (q100.run i))))))) q150 (Rep.reidx (Rep.reidx q149 q90) q100) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ y _ (fun i => q27 (q38.run (q59.run (q80.run (q90.run (q100.run i)))))) q151
        (Rep.reidx (Rep.reidx q152 q90) q100) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ A _ (fun i => q60 (q80.run (q90.run (q100.run i)))) q153
        (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A q60 q61 q80) q90) q100) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q148) _ q154 :); have q156 := (@Transfer.Prog.models_push q100.stage
        ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (card z s x y A) (fun i => ⟨PUnit.unit, q2 (q5.run (q25.run (q38.run (q59.run
        (q80.run (q90.run (q100.run i)))))))⟩) (fun i => Flyer.single (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run (q100.run i)))))))).toScenery (q102 i) (q7 (q25.run (q38.run (q59.run (q80.run (q90.run (q100.run i))))))) (q27
        (q38.run (q59.run (q80.run (q90.run (q100.run i)))))) (q60 (q80.run (q90.run (q100.run i))))) q105 q155 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (tab z) _ (fun i => (q2 (q5.run (q25.run (q38.run (q59.run
        (q80.run (q90.run (q100.run i)))))))).bar ^ 2 + Nat.cast 2 * (q2 (q5.run (q25.run (q38.run (q59.run (q80.run (q90.run (q100.run i)))))))).bar ^ 2 :) q156 q163 :); have q165 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ∃ d, Flyer.room ρ.1.2 d ρ.2) _ _ q164 :); have q170 := (fun (q166 : ShelfModel.Sample) => have q167 := (q26 (q38.run (q59.run (q80.run (q90.run (q100.run q166))))) :); have q168 := (q39 (q59.run (q80.run (q90.run
        (q100.run q166)))) :); (q0 _ q167 q168 (q81 (q90.run (q100.run q166))) (q91 (q100.run q166)) (q101 q166) (q102 q166) :) :); have q171 := (Transfer.finish (Advert.Ready (card z s x y A) (tab z)) _ q165 q170 :);
        (Transfer.doneBase q100.stage _ q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q100.stage Type Stamp) q172 :) :); (Transfer.dischargeProof _ _ _ m _ q99 q174 :) :);
        (Transfer.dischargeProof _ _ _ p _ q89 q175 :) :); (Transfer.dischargeProof _ _ _ ha _ q79 q176 :) :); (Transfer.discharge _ _ (Col z) _ _ q58 q177 :) :); (Transfer.dischargeProof _ _ _ hy _
        (Transfer.tr_and _ _ _ _ q31 q37) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type ℝ) q180 :) :); (Transfer.dischargeProof _ _ _ hx _ (Transfer.tr_and _ _ _ _ q12 q24) q182 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℝ) q184 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q188 :)
      exact Transfer.doneClose _ _ q190); clear x y A card_ready s hx hy ha p m; intro P x hx y hy A ha p m s)
  set q := P.bar^2
  change _ ≤ q at ha
  have q0 : 0 < q := m
  obtain ⟨d,h⟩ := commonPrice_exists
    (show commonPrice A < 2*q*P.n by rw [← div_lt_iff₀ p]; exact ha.trans_lt (by linarith))
  refine ⟨⟨d,(h 1).whole⟩, ⟨?_,fun _ σ => (h σ).integral⟩,?_,?_,?_⟩
  · exact fun e => (h 1).ne (congrArg Subtype.val e)
  · change 0 ≤ P.n * (q + 2*q : ℝ)
    positivity
  · intro j σ
    have t : (if j = 0 then x else 0) ≤ q := by split; exact hx.2; exact q0.le
    refine le_trans (add_le_add le_rfl (h σ).row) ?_
    change P.n * ((if j = 0 then x else 0) - 2*P.fold) + _ ≤ P.n * (q + 2*q)
    have : 0 ≤ P.fold := by unfold Scenery.fold; positivity
    nlinarith
  · refine le_trans (add_le_add le_rfl (h 1).house) ?_
    change P.n * (y - 2*P.fold) + _ ≤ P.n * (q + 2*q)
    have : 0 ≤ P.fold := by unfold Scenery.fold; positivity
    have : y ≤ q := hy.2
    nlinarith

variable [PrismAPI] [z.OffBook]

theorem cube_stock (hx : z.Size x) : (z.cube x).Stock x 0 := by
  simpa only [cube,card_total] using Advert.free (z.cube_fit hx) (by (suffices q0 : ∀ (P : Production) {x : ℝ}, (Flyer.single P.toScenery default x 0 0).A = 0 from (by
                                                                         set_option backward.isDefEq.respectTransparency false in
                                                                         let q22 := fixed StationField
                                                                         let q23 := (high z).k
                                                                         let q26 := NF.Gal q23
                                                                         have q54 := fun (q9 : ShelfModel.Stage) => have q52 := (fun (q10 : ShelfModel.Sample → Production) (q11 : Rep q9 z.p q10) => have q18 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Production) (fixed Production) _ z.p _ q10 (@Transfer.Prog.models_empty q9) q11 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                           (sceneOf._proof_1 z.p) _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q10 i).toScenery)
                                                                           (@Transfer.Prog.models_empty q9) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q20 :);
                                                                           have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q10 i).toStationField) (@Transfer.Prog.models_empty q9) q21 :);
                                                                           have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                           (GermKit.U.standard Type) _ q26 _ (fun i => Gal((q10 i).K/ℚ)) (@Transfer.Prog.models_empty q9) q25 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                           (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q10 i).L) (@Transfer.Prog.models_empty q9) (@Transfer.Prog.rep_readType q9 _ _ _ _ q20) :);
                                                                           have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q20 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                           ((high z).L) _ (fun i => (q10 i).L) q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i =>
                                                                           (q10 i).toStationField) q30 q21 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q31 :);
                                                                           have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Params.mat (high z)) _ (fun i => Matrix (q10 i).L (q10 i).L
                                                                           (q10 i).K) q27 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q33 :); have q50 := (fun (q12 : ShelfModel.Sample → Stamp) (q13 : Rep q9
                                                                           (I := fixed Stamp) (α := fun (i : ShelfModel.Sample) => Stamp) default q12) => have q48 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q9 x q14) =>
                                                                           have q46 := (fun (q16 : ShelfModel.Sample → ℝ) (q17 : @Rep q9 (fixed ℝ) (fun i => ℝ) 0 q16) => have q45 := (fun (q35 : Reidx q9)
                                                                           (q36 : (i : ShelfModel.Sample) → Gal((q10 (q35.run i)).K/ℚ) → Matrix (q10 (q35.run i)).L (q10 (q35.run i)).L (q10 (q35.run i)).K) (q37 : @Rep q35.stage (Col z)
                                                                           (fun i => Gal((q10 (q35.run i)).K/ℚ) → Matrix (q10 (q35.run i)).L (q10 (q35.run i)).L (q10 (q35.run i)).K) 0 q36) => have q38 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q10 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q11 q35) :);
                                                                           have q39 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => q12 (q35.run i)) q38 (Rep.reidx q13 q35) :);
                                                                           have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ (fun i => q14 (q35.run i)) q39 (Rep.reidx q15 q35) :); have q41 := (Transfer.Prog.models_push _
                                                                           (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => q16 (q35.run i)) q40 (Rep.reidx q17 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ 0 _ q36 q41 q37 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                           Flyer ρ.2.toScenery) _ _ q38 :); have q44 := (@Transfer.Prog.fits q35.stage
                                                                           ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) × (Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K)) (fun ρ =>
                                                                           Flyer ρ.1.1.1.1.2.toScenery) (fun ρ => Flyer.single ρ.1.1.1.1.2.toScenery ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                                                           ((_ : (_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) × ℝ) (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z)
                                                                           (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Production) × Stamp) × ℝ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Production) × Stamp)
                                                                           (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push PUnit.{1} (fun ρ => Production)
                                                                           (fixed Production) Transfer.Prog.empty z.p) default) x) 0) 0) (Adverts z) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q10 (q35.run i)⟩, q12 (q35.run i)⟩, q14 (q35.run i)⟩, q16
                                                                           (q35.run i)⟩, q36 i⟩) q42 q43 :); (Transfer.doneBase q35.stage _ q44 :) :); (Transfer.discharge _ _ (Col z) _ _ q34 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q9 Type ℝ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 Type ℝ) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q9 Type Stamp) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Production) q52 :)
                                                                         have q58 := NF.instZeroElArrMat._proof_1 q23 q26 ((high z).L)
                                                                         have q80 := fun (q1 : ShelfModel.Stage) => have q78 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q76 := (fun (q4 : Reidx q1)
                                                                           (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i =>
                                                                           q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _
                                                                           (fun i => default) q8 (@Transfer.tr_std q4.stage Stamp default) :); have q59 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _
                                                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 z.p) _
                                                                           (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4)))) :); have q60 := (Transfer.Prog.models_push _
                                                                           (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q4.run i)).toStationField) (@Transfer.Prog.models_empty q4.stage) q59 :);
                                                                           have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                           (GermKit.U.standard Type) _ q26 _ (fun i => Gal((q2 (q4.run i)).K/ℚ)) (@Transfer.Prog.models_empty q4.stage) q61 :); have q63 := (Transfer.Prog.models_push _
                                                                           (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q4.run i)).toScenery) (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
                                                                           (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4))) :);
                                                                           have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                           ((high z).L) _ (fun i => (q2 (q4.run i)).L) q62 q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2
                                                                           (q4.run i)).toStationField) q65 q59 :); have q74 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q4.stage x q6) => have q56 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                           ℝ) (fixed ℝ) _ x _ q6 q55 q7 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) q56 (@Transfer.tr_std q4.stage ℝ 0) :);
                                                                           have q67 := (Transfer.Prog.models_push _ (fun ρ => Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ 0 _ (fun i => 0) q57
                                                                           (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q66) :); have q68 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q67 :);
                                                                           have q69 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Production) (fun ρ => Flyer ρ.2.toScenery) (Adverts z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                                           Production) (fixed Production) Transfer.Prog.empty z.p) (cube z x) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Flyer.single (q2 (q4.run i)).toScenery default
                                                                           (q6 i) 0 0) q8 q68 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2.A = 0) _ _ q69 :); have q72 := (fun (q71 : ShelfModel.Sample) => @q0 (q2 (q4.run q71))
                                                                           (q6 q71) :); have q73 := (Transfer.finish (Advert.clear (cube z x)) _ q70 q72 :); (Transfer.doneBase q4.stage _ q73 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                           (@Transfer.tr_std q4.stage Type ℝ) q74 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q76 :) :);
                                                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q78 :)
                                                                         exact Transfer.doneClose _ _ q80); clear x cube_stock hx; intro P x); rfl)

theorem opened : z.Open := (z.cube_stock z.size_zero).choose

theorem card_stock (hs : z.Spot s) (hx : z.Size x) (hy : z.Size y) (ha : z.Handy A) :
    (z.card s x y A).Stock (x+y-s.mu) ((z.card s x y A).fare z.tab) := by
  rw [← z.card_earn s x y A]
  exact Advert.mask (z.card_fit hs hx hy ha) (z.card_ready s hx hy ha)
    (by unfold tab; (set_option backward.isDefEq.respectTransparency false in
                     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                     let q3 := master z + 2 * master z
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     have q6 := Tropic.Op.scaleMul q5 2 (bar z ^ 2 :) (2 * master z) 1 2 rfl (Tropic.Op.castRow q5 2)
                     let q7 := (high z).bar
                     have q8 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 0 (2 * master z) 19 rfl rfl
                     have q9 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                           (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 1 (bar z ^ 2 :) 19 rfl rfl
                     have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ q9 _ _ q8 q3 _ (@Tropic.spot_intro q5 _ 2 q3 19 rfl rfl) rfl)
                     have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ q6) _ q10
                     let q13 := Tropic.Step.two q5
                     have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                     have q15 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 50) (Tropic.Step.one q5)) (@Iff.refl _) q14
                     have q16 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) (Tropic.Step.one q5) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
                     have q18 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q7 _) (@And.left _ _ (@facts z)))
                     have q19 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 7 (Tropic.Op.sub q5 q7 (Scale.v StageSize.R)) 19 rfl rfl
                     have q20 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 5 (Scale.v StageSize.R) 19 rfl rfl
                     have q23 := And.right (And.right (Settings.gaps ((high z).toSettings)))
                     have q24 := @Iff.mp (0 < q7) (¬Tropic.Good q5 true true q7) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q7) (And.left q23)
                     have q26 := fun (q17 : ¬Tropic.Promo q5 true q7 (Scale.v StageSize.R)) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q17)
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q19 q18) :); have q22 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q7 _ (@Tropic.Lin.radd q5 _ _ _
                       (@Tropic.spot_intro q5 _ 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 5 _ 19 rfl rfl) q7 _ (@Tropic.spot_intro q5 _ 6 q7 19 rfl rfl) (@Tropic.Op.subRow q5 q7 _))) _ q21 :);
                       (Tropic.Lin.finish q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                   (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                          (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) true q7 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro q5 _ 6 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 19 7))))) q22 0 (@Tropic.checked q5 _ _ 19 rfl rfl) q24 :)
                     have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
                     have q28 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (high z).u) q7 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                     have q29 := Tropic.Step.cmp_link _ q13 _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q28)
                     have q30 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 4 (Tropic.Step.cost q5 (Scale.v StageSize.R)) 19 rfl rfl
                     have q31 := Tropic.Mag.weak _ _ _ q13 _ _ q20 _ _ q30 (Tropic.Step.cost_lb q5 (Scale.v StageSize.R)) q29 (Tropic.Mag.twoMark q5 (Scale.v StageSize.R))
                     have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 19 rfl rfl) (@Tropic.Mag.rootMark q5 _)) 2) _ (Tropic.Mag.times _ _ _ _ q31 2)
                     have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 3 _ 19 rfl rfl))) _ q32
                     have q36 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 3 (Tropic.Step.one q5) 19 rfl rfl
                     have q37 := Tropic.spot_intro q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                            (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) 2 q3 19 rfl rfl
                     have q38 := Tropic.checked q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 19 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus
                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 19 2)))))))) 19 rfl rfl
                     have q44 := Tropic.checked q5 (({ base := 19, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => 2 * master z) fun h => bar z ^ 2) (Tropic.fork q5 2 (fun h => q3) fun h => Tropic.Step.one q5))
                                                         (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q5 6 (fun h => q7) fun h => Tropic.Op.sub q5 q7
                       (Scale.v StageSize.R))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                       (Tropic.Pack.spot (Nat.pow 19 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))
                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 1)) 3)) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 1))) 19 rfl rfl
                     have q46 := fun (q1 : ¬Scale.Mod StageSize.R q3) => have q40 := (fun (q12 : (Tropic.Cmp q5 q13 q3 (bar z ^ 2) :)) => have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ _ _ (@Tropic.Mag.weak q5 _ _ q13 q7 _
                       (@Tropic.spot_intro q5 _ 6 q7 19 rfl rfl) _ _ q20 q27 (Tropic.Step.cmp_z _ _ _ _ q28) (Tropic.Mag.twoMark q5 (Scale.v StageSize.R))) 2) _ (@Tropic.Mag.weak q5 _ _ q13 q3 _
                       (@Tropic.spot_intro q5 _ 2 q3 19 rfl rfl) _ _ q9 q12 (@Tropic.Step.cmp_z q5 _ q3 _ q1) (Tropic.Mag.twoMark q5 (Scale.v StageSize.R))) :); have q35 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _
                       (@Tropic.Mag.ofPow q5 _ q7 _ (@Tropic.spot_intro q5 _ 6 q7 19 rfl rfl) _ _ q9 2 rfl (Tropic.Step.cmp_z _ _ _ _ q28))) _ q34 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q37 q1 q16 _
                       (Tropic.Mag.plus _ _ _ _ q33 _ q35) q38 :); (Tropic.Mag.finish _ _ q39 :) :); have q41 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q9 q40) 3 :);
                       have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q11) _ q41 :); have q43 := (Tropic.Step.cmp_z q5 (Scale.v StageSize.R) q3 (Tropic.Step.one q5) q1 :);
                       (Tropic.Lin.finish _ _ _ _ false _ q37 _ q42 0 q44 q43 :)
                     exact Classical.byContradiction q46))

end Playhouse

end OAI.NumberTheory.EllipticRank.Casting
