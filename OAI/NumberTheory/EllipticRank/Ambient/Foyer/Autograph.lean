-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Foyer.CurtainCall
public import OAI.NumberTheory.EllipticRank.Ambient.Acoustics.Credits

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square NSA Growth HX ScaleSeq
open scoped Performance

set_option synthInstance.maxSize 4096
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot

variable [PrismAPI]

namespace Playhouse
variable (z : Playhouse) [z.OffBook]

abbrev crank :=
  (z.gala .high .solo).wheel.comp (z.resonate .high)

structure Poster (t : Souvenirs z) : Prop where
  cube (x) : t.cube x = z.cubeKey x
  card (s : Slot) (x A) : t.card s x A = z.cardKey s x s.mu A
  cart (c f) : t.cart c f = z.cartKey c f
  out : t.out = z.crank

lemma poster : ∃ t, z.Poster t := by
  obtain ⟨cube,h₁⟩ : ∃ g : (fixed ℝ) ⟶ᵢ (z.showing .high).U, ∀ x, g x = z.cubeKey x := by
    (suffices q0 : ∀ (capture : Production) (capture_1 : Nonempty capture.U), ∃ (g : ℝ → capture.U), ∀ (x : ℝ), g x = Program.index capture.toProgram (Flyer.single capture.toScenery default x (OfNat.ofNat (nat_lit 0)) (OfNat.ofNat
       (nat_lit 0))) x (OfNat.ofNat (nat_lit 0)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 := fixed Production
        let q7 := fixed ℝ
        let q9 := Performance.U (showing z View.high)
        let q13 := Arr q7 q9
        let q33 := (high z).k
        have q37 := NF.instZeroElArrMat._proof_1 q33 (NF.Gal q33) ((high z).L)
        have q49 := @opened _ qi1 qi2
        have q64 := fun (q1 : ShelfModel.Stage) => have q62 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q60 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i)).U) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) (@Transfer.Prog.models_empty q5.stage) (@Transfer.tr_std q5.stage Type ℝ) :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q9 _ (fun i => (q2 (q5.run i)).U) q8 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q5.stage)
          (@Rep.reidx q1 q4 _ z.p q2 q3 q5))) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q56 := (fun (q12 : NSA.Obj.El q13) (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → ℝ → (q2 (q5.run
          (q14.run i))).U) (q16 : Rep q14.stage q12 q15) => have q54 := (fun (q17 : NSA.Obj.El q7) (q18 : Reidx q14.stage) (q19 : ShelfModel.Sample → ℝ) (q20 : Rep q18.stage q17 q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) (GermKit.U.standard Type) _ q7 _ (fun i => ℝ) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage Type ℝ) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((showing z View.high).p) _
          (fun i => q2 (q5.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q18) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q22 :);
          have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q9 _ (fun i => (q2 (q5.run (q14.run (q18.run i)))).U) q21 q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ q12 _
          (fun i => q15 (q18.run i)) q24 (@Rep.reidx _ q13 _ q12 q15 q16 q18) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ q17 _ q19 q25 q20 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q7 q9 q12 q17) _ q26 :); have q28 := (Advert.index._proof_2 (cube z q17) q17 0 (@opened _ qi1 qi2) :); have q30 := (fun (q29 : ShelfModel.Sample) => q6 (q14.run (q18.run q29)) :);
          have q31 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q18) :);
          have q32 := (@Transfer.Prog.models_assumeProof q18.stage ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) (@opened _ qi1 qi2) (fun i =>
          ⟨PUnit.unit, q2 (q5.run (q14.run (q18.run i)))⟩) q30 q31 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ default _ (fun i => default) q31 (@Transfer.tr_std q18.stage Stamp default) :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q17 _ q19 q34 q20 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0) q35 (@Transfer.tr_std q18.stage ℝ 0) :);
          have q38 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ z.p _ (fun i => q2 (q5.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q14) q18) :);
          have q39 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ (sceneOf z.p) _ (fun i => (q2 (q5.run (q14.run (q18.run i)))).toScenery)
          (@Transfer.Prog.models_empty q18.stage) q39 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 (sceneOf z.p)) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ q33 _ (fun i => (q2 (q5.run (q14.run (q18.run i)))).toStationField) (@Transfer.Prog.models_empty q18.stage) q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q42 :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal q33) _ (fun i => Gal((q2 (q5.run (q14.run (q18.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q18.stage) q43 :);
          have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((high z).L) _ (fun i => (q2 (q5.run (q14.run (q18.run i)))).L) q44 (@Transfer.Prog.rep_readType _ _ _ _ _ q40) :);
          have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q33 _ (fun i => (q2 (q5.run (q14.run (q18.run i)))).toStationField) q45 q41 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
          Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) (Col z) _ 0 _ (fun i => 0) q36 (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q46) :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _
          (card._proof_1 z default q17 0 0) _ q47 :); have q50 := (@Transfer.Prog.models_push q18.stage ({ ρ : (_ : PUnit.{1}) × Production // Nonempty ρ.2.U }) (fun ρ => Flyer ρ.1.2.toScenery) (Adverts z) (Transfer.Prog.assumeProof
          ((_ : PUnit.{1}) × Production) (fun ρ => Nonempty ρ.2.U) (Open z) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty z.p) q49) (cube z q17) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q14.run (q18.run i)))⟩, q6
          (q14.run (q18.run i))⟩) (fun i => Flyer.single (q2 (q5.run (q14.run (q18.run i)))).toScenery default (q19 i) 0 0) q32 q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ q17 _ q19 q50 q20 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q7 _ 0 _ (fun i => 0) q51 (@Transfer.tr_std q18.stage ℝ 0) :); (Transfer.tr_eq _ _ (ieval q12 q17) (cubeKey z q17) _ _ q27 (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q52) :) :);
          (@Transfer.tr_all q14.stage q7 (fun i => ℝ) (fun x => ieval q12 x = cubeKey z x) (fun i x => q15 i x = Program.index (q2 (q5.run (q14.run i))).toProgram (Flyer.single (q2 (q5.run (q14.run i))).toScenery default x 0 0) x 0)
          (@Transfer.tr_std q14.stage Type ℝ) q54 :) :); have q57 := (@Transfer.tr_ex q5.stage q13 (fun i => ℝ → (q2 (q5.run i)).U) (fun g => ∀ (x : NSA.Obj.El q7), ieval g x = cubeKey z x) (fun i g => ∀ (x : ℝ), g x = Program.index (q2
          (q5.run i)).toProgram (Flyer.single (q2 (q5.run i)).toScenery default x 0 0) x 0) q11 q56 :); have q59 := (Transfer.finish _ _ q57 (fun (q58 : ShelfModel.Sample) => q0 _ (q6 q58)) :); (Transfer.doneBase q5.stage _ q59 :) :);
          (Transfer.dischargeProof _ _ _ (id (@opened _ qi1 qi2)) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ z.p _ q2 (@Transfer.Prog.models_empty q1) q3)) q60 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q62 :)
        exact Transfer.doneClose _ _ q64); intro capture capture); exact ⟨_,fun _ => rfl⟩
  obtain ⟨card,h₂⟩ : ∃ g : (fixed Stamp) ⟶ᵢ (fixed ℝ) ⟶ᵢ z.Col ⟶ᵢ (z.showing .high).U,
      ∀ (s : Slot) x A, g s x A = z.cardKey s x s.mu A := by
    (suffices q0 : ∀ (capture : Production) (capture_1 : Nonempty capture.U), ∃ (g : Stamp → ℝ → (Gal(capture.K/ℚ) → Matrix capture.L capture.L capture.K) → capture.U), ∀ (s : Stamp) (x : ℝ)
       (A : Gal(capture.K/ℚ) → Matrix capture.L capture.L capture.K), g s x A = Program.index capture.toProgram (Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A) (x + s.t * Band.ell s.toBand - s.t * Band.ell s.toBand)
       ((capture.bar ^ OfNat.ofNat (nat_lit 2) + Nat.cast (nat_lit 2) * capture.bar ^ OfNat.ofNat (nat_lit 2)) * ((Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single capture.toScenery s x
       (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.b⁻¹)) + Scenery.coeff capture.toScenery * ((Flyer.single capture.toScenery s x
       (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single capture.toScenery s x
       (s.t * Band.ell s.toBand) A).s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell (Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.toBand)) + (Flyer.single capture.toScenery s x
       (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single capture.toScenery s x
       (s.t * Band.ell s.toBand) A).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single capture.toScenery s x (s.t * Band.ell s.toBand) A).s (Scenery.n capture.toScenery)) * (rdLog capture.K / Nat.cast (nat_lit 2)))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q6 := GermKit.U.standard Type
        let q7 := fixed Stamp
        let q9 := fixed ℝ
        let q11 := sceneOf z.p
        let q12 := fun (ρ : PUnit.{1}) => Production
        let q15 := fun (ρ : PUnit.{1}) => Scenery
        let q18 := fun (ρ : PUnit.{1}) => StationField
        let q19 := fixed StationField
        let q20 := (high z).k
        let q23 := fun (ρ : Sigma q18) => Gal(ρ.2.K/ℚ)
        let q24 := NF.Gal q20
        let q26 := (high z).L
        let q32 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K
        let q34 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2
        let q35 := Col z
        let q37 := Performance.U (showing z View.high)
        let q39 := Arr q35 q37
        let q41 := Arr q9 q39
        let q44 := Arr q7 q41
        let q109 := fun (ρ : Sigma q12) => Nonempty ρ.2.U
        let q110 := Transfer.Prog.push PUnit.{1} q12 (fixed Production) Transfer.Prog.empty z.p
        let q126 := fun (ρ : Subtype q109) => Flyer ρ.1.2.toScenery
        have q127 := @opened _ qi1 qi2
        let q145 := NF.rd (k z) / 2
        have q148 := @instAddHy._proof_1 ℝ Real.instAdd (master z) (2 * master z)
        have q149 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 (bar z)
        have q204 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (NF.rd (k z)) 2
        have q304 := fun (q1 : ShelfModel.Stage) => have q302 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) =>
          have q300 : (∀ (q4 : Reidx q1), (∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i)).U) → Transfer.Need q4.stage ShelfModel.Stage.first (∃ (x : NSA.Obj.El q44), ∀ (s : Slot) (x_1 : NSA.Obj.El q9) (A : NSA.Obj.El q35), ieval (ieval
            (ieval x s) x_1) A = cardKey z s x_1 (Slot.mu s) A)) := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q4.run i)).U) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => Stamp)
          (@Transfer.Prog.models_empty q4.stage) (@Transfer.tr_std q4.stage Type Stamp) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q9 _ (fun i => ℝ) (@Transfer.Prog.models_empty q4.stage)
          (@Transfer.tr_std q4.stage Type ℝ) :); have q13 := (Transfer.Prog.models_push _ q12 (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
          have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q13 :); have q16 := (Transfer.Prog.models_push _ q15 (fixed Scenery) _ q11 _ (fun i => (q2 (q4.run i)).toScenery)
          (@Transfer.Prog.models_empty q4.stage) q14 :); have q17 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q16 :); let q21 := (fun i => (q2 (q4.run i)).toStationField :);
          have q22 := (Transfer.Prog.models_push _ q18 q19 _ q20 _ q21 (@Transfer.Prog.models_empty q4.stage) q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => Gal((q2 (q4.run i)).K/ℚ))
          (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_readType _ q23 _ _ q22) :); let q27 := (fun i => (q2 (q4.run i)).L :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ q27
          (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q16) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q16 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q26 _ q27 q28 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q20 _ q21 q30 q17 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Params.mat (high z)) _ (fun i => Matrix
          (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) q25 (Transfer.Prog.rep_readType _ q32 _ _ q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => Gal((q2 (q4.run i)).K/ℚ) → Matrix (q2
          (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) (@Transfer.Prog.models_empty q4.stage) (Transfer.Prog.rep_readType _ q34 _ _ q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (q2
          (q4.run i)).U) q36 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q12 _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4))) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q39 _ (fun i => (Gal((q2 (q4.run i)).K/ℚ) → Matrix (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) → (q2 (q4.run i)).U) q10 (Transfer.Prog.rep_readType _ q34 _ _ q38) :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => Type) q6 _ q41 _ (fun i => ℝ → (Gal((q2 (q4.run i)).K/ℚ) → Matrix (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K) → (q2 (q4.run i)).U) q8 (Transfer.Prog.rep_readType _ q34 _ _ q40) :); have q282 := (fun
          (q43 : NSA.Obj.El q44) (q45 : Reidx q4.stage) (q46 : (i : ShelfModel.Sample) → Stamp → ℝ → (Gal((q2 (q4.run (q45.run i))).K/ℚ) → Matrix (q2 (q4.run (q45.run i))).L (q2 (q4.run (q45.run i))).L (q2 (q4.run (q45.run i))).K) → (q2
          (q4.run (q45.run i))).U) (q47 : Rep q45.stage q43 q46) => have q266 := (fun (q48 : Slot) (q49 : Reidx q45.stage) (q50 : ShelfModel.Sample → Stamp) (q51 : Rep q49.stage q48 q50) => have q114 := (@instMulHy._proof_1 ℝ Real.instMul
          (Slot.t q48) (Slot.ell q48) :); have q238 := (fun (q235 : Reidx q49.stage) (q236 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q235.run q236))))).toStationField⟩) :); have q246 := (fun
          (q239 : Reidx q49.stage) (q240 : ShelfModel.Sample → ℝ) (q241 : ShelfModel.Sample) => have q243 := (NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toStationField⟩) :); fun (q242 : Gal((q2 (q4.run
          (q45.run (q49.run (q239.run q241))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q239.run q241))))).L (q2 (q4.run (q45.run (q49.run (q239.run q241))))).L (q2 (q4.run (q45.run (q49.run (q239.run q241))))).K) =>
          have q244 := (NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toStationField⟩) :); (Advert.index._proof_1 ((⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q45.run (q49.run (q239.run q241))))⟩, q5 (q45.run (q49.run
          (q239.run q241)))⟩, Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50 (q239.run q241)).toBand) q242⟩, q240 q241 + (q50
          (q239.run q241)).t * Band.ell (q50 (q239.run q241)).toBand - (q50 (q239.run q241)).t * Band.ell (q50 (q239.run q241)).toBand⟩, ((q2 (q4.run (q45.run (q49.run (q239.run q241))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run
          (q239.run q241))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241)
          ((q50 (q239.run q241)).t * Band.ell (q50 (q239.run q241)).toBand) q242).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery (q50 (q239.run q241)) (q240 q241) ((q50 (q239.run q241)).t * Band.ell (q50
          (q239.run q241)).toBand) q242).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q239.run q241))))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run (q239.run q241))))).K / Nat.cast 2))⟩ : ((_ : (_ : Sigma q126) × ℝ) × ℝ)) :) :) :);
          have q250 := (fun (q247 : Reidx q49.stage) (q248 : ShelfModel.Sample) => NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q247.run q248))))).toStationField⟩) :);
          have q251 : (∀ (q52 : NSA.Obj.El q9) (q53 : Reidx q49.stage) (q54 : ShelfModel.Sample → ℝ), Rep q53.stage q52 q54 → Transfer.Tr q53.stage (∀ (x : NSA.Obj.El q35), ieval (ieval (ieval q43 q48) q52) x = cardKey z q48 q52
            (Slot.mu q48) x) fun i => ∀ (y : Gal((q2 (q4.run (q45.run (q49.run (q53.run i))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run i))))).L (q2 (q4.run (q45.run (q49.run (q53.run i))))).L (q2 (q4.run (q45.run (q49.run
            (q53.run i))))).K), q46 (q49.run (q53.run i)) (q50 (q53.run i)) (q54 i) y = Program.index (q2 (q4.run (q45.run (q49.run (q53.run i))))).toProgram (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50
            (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y) (q54 i + (q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand - (q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) (((q2 (q4.run (q45.run
            (q49.run (q53.run i))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run i))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50
            (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
            (q53.run i)).toBand) y).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.b⁻¹)) + Scenery.coeff (q2 (q4.run
            (q45.run (q49.run (q53.run i))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.t * ((Flyer.single (q2
            (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50
            (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
            (q53.run i)).toBand) y).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
            (q53.run i)).toBand) y).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.t * ((Flyer.single (q2 (q4.run
            (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i))
            (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
            (q53.run i)).toBand) y).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) y).s
            (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run (q53.run i))))).K / Nat.cast 2))) :) := (fun (q52 : NSA.Obj.El q9) (q53 : Reidx q49.stage) (q54 : ShelfModel.Sample → ℝ)
          (q55 : Rep q53.stage q52 q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q45) q49) q53 :); have q57 := (Transfer.Prog.models_push _ q12 (fixed Production) _ z.p _ (fun i => q2 (q4.run (q45.run (q49.run
          (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) q56 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q57 :); have q59 := (Transfer.Prog.models_push _ q15 (fixed Scenery) _ q11 _ (fun i => (q2
          (q4.run (q45.run (q49.run (q53.run i))))).toScenery) (@Transfer.Prog.models_empty q53.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q59 :); let q61 := (fun i => (q2 (q4.run (q45.run
          (q49.run (q53.run i))))).toStationField :); have q62 := (Transfer.Prog.models_push _ q18 q19 _ q20 _ q61 (@Transfer.Prog.models_empty q53.stage) q60 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i =>
          Gal((q2 (q4.run (q45.run (q49.run (q53.run i))))).K/ℚ)) (@Transfer.Prog.models_empty q53.stage) (Transfer.Prog.rep_readType _ q23 _ _ q62) :); let q64 := (fun i => (q2 (q4.run (q45.run (q49.run (q53.run i))))).L :);
          have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ q64 (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q59) :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q59 :);
          have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ q64 q65 q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q20 _ q61 q67 q60 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ (Params.mat (high z)) _ (fun i => Matrix (q2 (q4.run (q45.run (q49.run (q53.run i))))).L (q2 (q4.run (q45.run (q49.run (q53.run i))))).L (q2 (q4.run (q45.run (q49.run (q53.run i))))).K) q63
          (Transfer.Prog.rep_readType _ q32 _ _ q68) :); let q75 := (ieval (ieval q43 q48) q52 :); have q129 := (@instSubHy._proof_1 ℝ Real.instSub (q52 + Slot.mu q48) (Slot.mu q48) :); have q130 := (@instAddHy._proof_1 ℝ Real.instAdd q52
          (Slot.mu q48) :); have q220 := (fun (q70 : NSA.Obj.El q35) (q71 : Reidx q53.stage) (q72 : (i : ShelfModel.Sample) → Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) => let q74 := (q71.stage :); fun (q73 : Rep q74 q70 q72) =>
          have q76 := (Transfer.Prog.models_push _ q15 (fixed Scenery) _ q11 _ (fun i => (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery) (@Transfer.Prog.models_empty q74) (@Transfer.Prog.rep_read q74 _ _ _ _ _
          (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ _ _ _ (@Transfer.Prog.models_empty q74) (@Rep.reidx _ _ _ z.p _ q56 q71))) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _
          (snapshot._proof_1 q11) _ q76 :); let q78 := (fun i => (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toStationField :); have q79 := (Transfer.Prog.models_push _ q18 q19 _ q20 _ q78
          (@Transfer.Prog.models_empty q74) q77 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ)) (@Transfer.Prog.models_empty q74)
          (Transfer.Prog.rep_readType _ q23 _ _ q79) :); let q81 := (fun i => (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ q81
          (@Transfer.Prog.models_empty q74) (@Transfer.Prog.rep_readType q74 _ _ _ _ q76) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q76 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q26 _ q81 q82 q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => StationField) q19 _ q20 _ q78 q84 q77 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (Params.mat (high z)) _ (fun i => Matrix
          (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) q80 (Transfer.Prog.rep_readType _ q32 _ _ q85) :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run
          (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) (@Transfer.Prog.models_empty q74) (Transfer.Prog.rep_readType _ q34 _ _ q86) :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q6 _ q37 _ (fun i => (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).U) q87 (@Transfer.Prog.rep_readType q74 _ _ _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ _ _ _ (@Transfer.Prog.models_empty q74)
          (@Rep.reidx _ _ _ z.p _ q56 q71))) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i => Stamp) (@Transfer.Prog.models_empty q74) (@Transfer.tr_std q74 Type Stamp) :);
          have q90 := (Transfer.Prog.rep_readType _ q34 _ _ (@Transfer.Prog.models_push q74 _ _ q6 _ q39 _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ q6 _ q9 _ _ (@Transfer.Prog.models_empty q74) (@Transfer.tr_std q74 Type ℝ))
          (@Transfer.Prog.rep_readType q74 _ q34 _ _ q88)) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q41 _ (fun i => ℝ → (Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ) → Matrix (q2 (q4.run (q45.run
          (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) → (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).U) q89 q90 :);
          have q92 := (Transfer.Prog.models_push _ q34 q44 _ q43 _ (fun i => q46 (q49.run (q53.run (q71.run i)))) q91 (@Rep.reidx _ q44 _ q43 _ (@Rep.reidx _ q44 _ q43 _ (@Rep.reidx _ q44 _ q43 q46 q47 q49) q53) q71) :);
          let q93 := (fun i => q50 (q53.run (q71.run i)) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q7 _ q48 _ q93 q92 (Rep.reidx (Rep.reidx q51 q53) q71) :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q7 q41 q43 q48) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q9 _ (fun i => ℝ) (@Transfer.Prog.models_empty q74) (@Transfer.tr_std q74 Type ℝ) :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q39 _ (fun i => (Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run
          (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) → (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).U) q96 (@Transfer.Prog.rep_readType q74 _ q34 _ _ q88) :);
          have q98 := (@Transfer.Prog.models_push q74 ((_ : (_ : PUnit.{1}) × Type) × Type) q34 q41 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q9) q39) (ieval q43 q48) (fun i => ⟨⟨PUnit.unit, ℝ⟩, (Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run
          (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) → (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).U⟩) (fun i => q46 (q49.run (q53.run (q71.run i))) (q50 (q53.run
          (q71.run i)))) q97 q95 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q9 _ q52 _ (fun i => q54 (q71.run i)) q98 (Rep.reidx q55 q71) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q9 q39
          (ieval q43 q48) q52) _ q99 :); have q101 := (@Transfer.Prog.models_push q74 ((_ : (_ : PUnit.{1}) × Type) × Type) q34 q39 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q6 Transfer.Prog.empty q35) q37) q75 (fun i => ⟨⟨PUnit.unit, Gal((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run
          (q53.run (q71.run i)))))).L (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K⟩, (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).U⟩) (fun i => q46 (q49.run (q53.run (q71.run i))) (q50 (q53.run (q71.run i))) (q54
          (q71.run i))) q88 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q35 _ q70 _ q72 q101 q73 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q35 q37 q75 q70) _ q102 :);
          let q104 := (card z q48 q52 (Slot.mu q48) q70 :); let q105 := (Advert.fare q104 (tab z) :); have q106 := (Advert.index._proof_2 q104 (q52 + Slot.mu q48 - Slot.mu q48) q105 (@opened _ qi1 qi2) :); have q108 := (fun
          (q107 : ShelfModel.Sample) => q5 (q45.run (q49.run (q53.run (q71.run q107)))) :); have q111 := (@Transfer.Prog.models_assumeProof q74 (Sigma q12) q109 _ q110 (@opened _ qi1 qi2) (fun i => ⟨PUnit.unit, q2 (q4.run (q45.run (q49.run
          (q53.run (q71.run i)))))⟩) q108 (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ z.p _ _ (@Transfer.Prog.models_empty q74) (@Rep.reidx _ _ _ z.p _ q56 q71)) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
          Stamp) q7 _ q48 _ q93 (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ z.p _ _ (@Transfer.Prog.models_empty q74) (@Rep.reidx _ _ _ z.p _ q56 q71)) (Rep.reidx (Rep.reidx q51 q53) q71) :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q52 _ (fun i => q54 (q71.run i)) q112 (Rep.reidx q55 q71) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q7 _ q48 _ q93 (@Transfer.Prog.models_empty q74)
          (Rep.reidx (Rep.reidx q51 q53) q71) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q48) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (Slot.t q48) _ (fun i => (q50 (q53.run
          (q71.run i))).t) (@Transfer.Prog.models_empty q74) q116 :); have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q48) _ q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q48) _
          (fun i => (q50 (q53.run (q71.run i))).toBand) (@Transfer.Prog.models_empty q74) q118 :); have q120 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I q48)) _ q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q9 _ (Slot.ell q48) _ (fun i => Band.ell (q50 (q53.run (q71.run i))).toBand) q117 q120 :); let q122 := (fun i => (q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand :);
          have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (Slot.mu q48) _ q122 q113 (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q121) :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
          Gal(ρ.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.2.L ρ.1.1.1.2.L ρ.1.1.1.2.K) q35 _ q70 _ q72 q123 q73 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (card._proof_1 z q48 q52 (Slot.mu q48) q70) _ q124 :);
          have q128 := (@Transfer.Prog.models_push q74 (Subtype q109) q126 (Adverts z) (Transfer.Prog.assumeProof (Sigma q12) q109 (Open z) q110 q127) q104 (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))⟩, q5
          (q45.run (q49.run (q53.run (q71.run i))))⟩) (fun i => Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50
          (q53.run (q71.run i))).toBand) (q72 i)) q111 q125 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q52 _ (fun i => q54 (q71.run i)) (@Transfer.Prog.models_empty q74) (Rep.reidx q55 q71) :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (Slot.mu q48) _ q122 q131 (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q121) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q52 + Slot.mu q48) _ (fun i =>
          q54 (q71.run i) + (q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (@Transfer.Prog.models_empty q74) (Transfer.Prog.rep_read _ _ _ _ _ q130 _ q132) :); have q134 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q9 _ (Slot.mu q48) _ q122 q133 (Transfer.Prog.rep_read _ _ _ _ _ q114 _ q121) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (q52 + Slot.mu q48 - Slot.mu q48) _ (fun i => q54 (q71.run i) + (q50
          (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand - (q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) q128 (Transfer.Prog.rep_read _ _ _ _ _ q129 _ q134) :);
          let q136 := (Advert.s q104 :); let q137 := (Slot.nu q136 :); let q138 := (tab z * q137 :); let q139 := (Slot.self q136 :); let q140 := (coeff z * q139 :); let q141 := (q138 + q140 :); let q142 := (Slot.t q136 :);
          let q143 := (q142 * q137 :); let q144 := (Advert.factor q104 :); let q146 := (q144 * q145 :); let q147 := (q143 * q146 :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_6 q11) _ q76 :);
          have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (bar z) _ (fun i => (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar) (@Transfer.Prog.models_empty q74) q150 :); have q152 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q9 _ (master z) _ (fun i => (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2 :) (@Transfer.Prog.models_empty q74) (Transfer.Prog.rep_read _ _ _ _ _ q149 _ q151) :);
          have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 (master z)) _ (@Transfer.Prog.models_push q74 _ _ q9 _ _ _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) _ q9 _ _ _ _
          (@Transfer.Prog.models_empty q74) (@Transfer.tr_std q74 ℝ _)) (Transfer.Prog.rep_read _ _ _ _ _ q149 _ q151)) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (2 * master z) _ (fun i => Nat.cast 2 * (q2 (q4.run
          (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2 :) q152 q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (tab z) _ (fun i => (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2 :) (@Transfer.Prog.models_empty q74) (Transfer.Prog.rep_read _ _ _ _ _ q148 _ q154) :); let q156 := (Slot.a q136 :);
          let q157 := (q156⁻¹ :); let q158 := (Slot.b q136 :); let q159 := (q158⁻¹ :); let q160 := (q157 - q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.s._proof_1 z q104) _
          (@Transfer.Prog.models_push q74 _ _ _ q110 q104 _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ z.p _ _ (@Transfer.Prog.models_empty q74) (@Rep.reidx _ _ _ z.p _ q56 q71)) q125) :);
          have q162 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q7 _ q136 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s) (@Transfer.Prog.models_empty q74) q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q136) _ q162 :);
          have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q142 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t) (@Transfer.Prog.models_empty q74) q163 :); let q165 := (Slot.I q136 :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 q136) _ q162 :);
          have q167 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ q165 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand) (@Transfer.Prog.models_empty q74) q166 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 q165) _ q167 :);
          have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q156 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a) (@Transfer.Prog.models_empty q74) q168 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q156) _ q169 :);
          have q171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q157 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹) (@Transfer.Prog.models_empty q74) q170 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 q165) _ q167 :);
          have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q158 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b) (@Transfer.Prog.models_empty q74) q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv q158) _ q173 :);
          have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q159 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹) q171 q174 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q157 q159) _ q175 :);
          have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q160 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹) q164 q176 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q142 q160) _ q177 :);
          have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q137 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) q155 q178 :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (tab z) q137) _ q179 :);
          have q181 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q138 _ (fun i => ((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.b⁻¹)) :) (@Transfer.Prog.models_empty q74) q180 :); have q182 := (@instMulHy._proof_1 ℝ Real.instMul (coeff z) q139 :); have q183 := (Transfer.Prog.rep_read _ _ _ _ _ (coeff._proof_1 z) _
          (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ z.p _ _ (@Transfer.Prog.models_empty q74) (@Rep.reidx _ _ _ z.p _ q56 q71)) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ (coeff z) _ (fun i => Scenery.coeff
          (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery) (@Transfer.Prog.models_empty q74) q183 :); let q185 := (Slot.ell q136 :); let q186 := (2 / q185 :); let q187 := (hlog q186 :);
          have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q142 q137) _ (@Transfer.Prog.models_push q74 _ _ q9 _ q137 _ _ q164 q178) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q143 _
          (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand)
          (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand)
          (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand)
          (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand)
          (q72 i)).s.b⁻¹))) (@Transfer.Prog.models_empty q74) q188 :); have q190 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 q185 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q74) (@Transfer.tr_std q74 ℝ (Nat.cast 2)) :); have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 q165) _ q167 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q185 _
          (fun i => Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand)
          (q72 i)).s.toBand) q191 q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q186 _ (fun i => Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run
          (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand) (@Transfer.Prog.models_empty q74) (Transfer.Prog.rep_read _ _ _ _ _ q190 _ q193) :);
          have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q186) _ q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q187 _ (fun i => Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run
          (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand)) q189 q195 :);
          have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q143 q187) _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q139 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run
          (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run
          (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand)) q184 q197 :);
          have q199 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q140 _ (fun i => Scenery.coeff (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run
          (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand))) q181
          (Transfer.Prog.rep_read _ _ _ _ _ q182 _ q198) :); have q200 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q138 q140) _ q199 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q141 _
          (fun i => ((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand)) :) (@Transfer.Prog.models_empty q74) q200 :); have q202 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.factor._proof_1 z q104) _
          (@Transfer.Prog.models_push q74 _ _ _ q110 q104 _ _ (@Transfer.Prog.models_push q74 (PUnit.{1}) q12 _ _ z.p _ _ (@Transfer.Prog.models_empty q74) (@Rep.reidx _ _ _ z.p _ q56 q71)) q125) :);
          have q203 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q144 _ (fun i => Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i))
          ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery))) (@Transfer.Prog.models_empty q74) q202 :);
          have q205 := (Transfer.Prog.models_push _ q18 q19 _ (k z) _ q78 (@Transfer.Prog.models_empty q74) q77 :); have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.rd._proof_1 (k z)) _ q205 :); have q207 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q9 _ (NF.rd (k z)) _ (fun i => rdLog (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K) (@Transfer.Prog.models_empty q74) q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ 2 _ (fun i =>
          Nat.cast 2) q207 (@Transfer.tr_std q74 ℝ (Nat.cast 2)) :); have q209 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q145 _ (fun i => rdLog (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K / Nat.cast 2) q203
          (Transfer.Prog.rep_read _ _ _ _ _ q204 _ q208) :); have q210 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q144 q145) _ q209 :); have q211 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q146 _
          (fun i => Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).K / Nat.cast 2)) q189 q210 :);
          have q212 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q143 q146) _ q211 :); have q215 := (fun (q213 : ShelfModel.Sample) => NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run q213)))))).toStationField⟩) :); have q216 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q9 _ q147 _ (fun i => (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54
          (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54
          (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54
          (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54
          (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run
          (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery)) * (rdLog (q2 (q4.run (q45.run
          (q49.run (q53.run (q71.run i)))))).K / Nat.cast 2))) q201 q212 :); have q217 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q141 q147) _ q216 :); have q218 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q9 _ q105 _ (fun i => ((q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run
          (q71.run i))).toBand) (q72 i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54 (q71.run i)) ((q50 (q53.run
          (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery (q50 (q53.run (q71.run i))) (q54
          (q71.run i)) ((q50 (q53.run (q71.run i))).t * Band.ell (q50 (q53.run (q71.run i))).toBand) (q72 i)).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run (q71.run i)))))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run (q53.run
          (q71.run i)))))).K / Nat.cast 2)) :) q135 q217 :); (Transfer.tr_eq _ _ (ieval q75 q70) (cardKey z q48 q52 (Slot.mu q48) q70) _ _ q103 (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q218) :) :); have q223 := (fun
          (q221 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q53.run q221))))).toStationField⟩) :); have q229 := (fun (q224 : ShelfModel.Sample) => have q226 := (NF.Gal._proof_1 (⟨PUnit.unit, (q2
          (q4.run (q45.run (q49.run (q53.run q224))))).toStationField⟩) :); fun (q225 : Gal((q2 (q4.run (q45.run (q49.run (q53.run q224))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run q224))))).L (q2 (q4.run (q45.run (q49.run
          (q53.run q224))))).L (q2 (q4.run (q45.run (q49.run (q53.run q224))))).K) => have q227 := (NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toStationField⟩) :); (Advert.index._proof_1
          ((⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q45.run (q49.run (q53.run q224))))⟩, q5 (q45.run (q49.run (q53.run q224)))⟩, Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50
          (q53.run q224)).t * Band.ell (q50 (q53.run q224)).toBand) q225⟩, q54 q224 + (q50 (q53.run q224)).t * Band.ell (q50 (q53.run q224)).toBand - (q50 (q53.run q224)).t * Band.ell (q50 (q53.run q224)).toBand⟩, ((q2 (q4.run (q45.run
          (q49.run (q53.run q224))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run q224))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50
          (q53.run q224)).t * Band.ell (q50 (q53.run q224)).toBand) q225).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50
          (q53.run q224)).t * Band.ell (q50 (q53.run q224)).toBand) q225).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery (q50 (q53.run q224)) (q54 q224) ((q50 (q53.run q224)).t * Band.ell (q50
          (q53.run q224)).toBand) q225).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run q224))))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run (q53.run q224))))).K / Nat.cast 2))⟩ : ((_ : (_ : Sigma q126) × ℝ) × ℝ)) :) :) :);
          have q232 := (fun (q230 : ShelfModel.Sample) => NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run (q53.run q230))))).toStationField⟩) :); have q233 := (Transfer.Prog.rep_readType _ q34 _ _ q69 :);
          (@Transfer.tr_all.{0} q53.stage q35 (fun i => Gal((q2 (q4.run (q45.run (q49.run (q53.run i))))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run (q53.run i))))).L (q2 (q4.run (q45.run (q49.run (q53.run i))))).L (q2 (q4.run (q45.run
          (q49.run (q53.run i))))).K) (fun A => ieval q75 A = cardKey z q48 q52 (Slot.mu q48) A) (fun i A => q46 (q49.run (q53.run i)) (q50 (q53.run i)) (q54 i) A = Program.index (q2 (q4.run (q45.run (q49.run (q53.run i))))).toProgram
          (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A) (q54 i + (q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand - (q50
          (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) (((q2 (q4.run (q45.run (q49.run (q53.run i))))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run (q49.run (q53.run i))))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run
          (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50
          (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
          (q53.run i)).toBand) A).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50
          (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
          (q53.run i)).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run
          (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run
          (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50
          (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50
          (q53.run i)).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run
          (q49.run (q53.run i))))).toScenery (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery
          (q50 (q53.run i)) (q54 i) ((q50 (q53.run i)).t * Band.ell (q50 (q53.run i)).toBand) A).s (Scenery.n (q2 (q4.run (q45.run (q49.run (q53.run i))))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run
          (q53.run i))))).K / Nat.cast 2))) :) (Transfer.Prog.rep_readType _ q34 _ _ q69) q220 :) :); have q254 := (fun (q252 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run q252)))).toStationField⟩) :);
          have q261 := (fun (q255 : ShelfModel.Sample) (q256 : ℝ) => have q258 := (NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run q255)))).toStationField⟩) :); fun (q257 : Gal((q2 (q4.run (q45.run
          (q49.run q255)))).K/ℚ) → Matrix (q2 (q4.run (q45.run (q49.run q255)))).L (q2 (q4.run (q45.run (q49.run q255)))).L (q2 (q4.run (q45.run (q49.run q255)))).K) => have q259 := (NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run
          (q49.run q255)))).toStationField⟩) :); (Advert.index._proof_1 ((⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q45.run (q49.run q255)))⟩, q5 (q45.run (q49.run q255))⟩, Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256
          ((q50 q255).t * Band.ell (q50 q255).toBand) q257⟩, q256 + (q50 q255).t * Band.ell (q50 q255).toBand - (q50 q255).t * Band.ell (q50 q255).toBand⟩, ((q2 (q4.run (q45.run (q49.run q255)))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run
          (q49.run q255)))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery
          (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.b⁻¹)) + Scenery.coeff (q2
          (q4.run (q45.run (q49.run q255)))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.t * ((Flyer.single (q2 (q4.run (q45.run
          (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell
          (q50 q255).toBand) q257).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run
          (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell
          (q50 q255).toBand) q257).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery
          (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s.b⁻¹)) * (Sharp.discFactor
          (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run q255)))).toScenery (q50 q255) q256 ((q50 q255).t * Band.ell (q50 q255).toBand) q257).s (Scenery.n (q2 (q4.run (q45.run (q49.run q255)))).toScenery)) * (rdLog (q2 (q4.run
          (q45.run (q49.run q255)))).K / Nat.cast 2))⟩ : ((_ : (_ : Sigma q126) × ℝ) × ℝ)) :) :) :); have q264 := (fun (q262 : ShelfModel.Sample) => NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run (q49.run q262)))).toStationField⟩) :);
          (Transfer.tr_all _ _ (fun x => ∀ (A : NSA.Obj.El q35), ieval (ieval (ieval q43 q48) x) A = cardKey z q48 x (Slot.mu q48) A) (fun i x => ∀ (A : Gal((q2 (q4.run (q45.run (q49.run i)))).K/ℚ) → Matrix (q2 (q4.run (q45.run
          (q49.run i)))).L (q2 (q4.run (q45.run (q49.run i)))).L (q2 (q4.run (q45.run (q49.run i)))).K), q46 (q49.run i) (q50 i) x A = Program.index (q2 (q4.run (q45.run (q49.run i)))).toProgram (Flyer.single (q2 (q4.run (q45.run
          (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A) (x + (q50 i).t * Band.ell (q50 i).toBand - (q50 i).t * Band.ell (q50 i).toBand) (((q2 (q4.run (q45.run (q49.run i)))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run
          (q45.run (q49.run i)))).bar ^ 2) * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x
          ((q50 i).t * Band.ell (q50 i).toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run
          (q49.run i)))).toScenery * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x
          ((q50 i).t * Band.ell (q50 i).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery
          (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.toBand)) + (Flyer.single
          (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell
          (q50 i).toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x
          ((q50 i).t * Band.ell (q50 i).toBand) A).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run (q49.run i)))).toScenery (q50 i) x ((q50 i).t * Band.ell (q50 i).toBand) A).s (Scenery.n (q2 (q4.run (q45.run
          (q49.run i)))).toScenery)) * (rdLog (q2 (q4.run (q45.run (q49.run i)))).K / Nat.cast 2))) :) (@Transfer.tr_std q49.stage Type ℝ) q251 :) :); have q269 := (fun (q267 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run
          (q45.run q267))).toStationField⟩) :); have q277 := (fun (q270 : ShelfModel.Sample) (q271 : Stamp) (q272 : ℝ) => have q274 := (NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run q270))).toStationField⟩) :); fun (q273 : Gal((q2
          (q4.run (q45.run q270))).K/ℚ) → Matrix (q2 (q4.run (q45.run q270))).L (q2 (q4.run (q45.run q270))).L (q2 (q4.run (q45.run q270))).K) => have q275 := (NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run (q45.run q270))).toStationField⟩) :);
          (Advert.index._proof_1 ((⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q45.run q270))⟩, q5 (q45.run q270)⟩, Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272
          (q271.t * Band.ell q271.toBand) q273⟩, q272 + q271.t * Band.ell q271.toBand - q271.t * Band.ell q271.toBand⟩, ((q2 (q4.run (q45.run q270))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run q270))).bar ^ 2) * ((Flyer.single (q2 (q4.run
          (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.t * ((Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.a⁻¹ - (Flyer.single (q2 (q4.run
          (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run q270))).toScenery * ((Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272
          (q271.t * Band.ell q271.toBand) q273).s.t * ((Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.t * ((Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272
          (q271.t * Band.ell q271.toBand) q273).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run
          (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.t * ((Flyer.single (q2 (q4.run
          (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.t * ((Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.a⁻¹ - (Flyer.single (q2 (q4.run
          (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run q270))).toScenery q271 q272 (q271.t * Band.ell q271.toBand) q273).s (Scenery.n (q2
          (q4.run (q45.run q270))).toScenery)) * (rdLog (q2 (q4.run (q45.run q270))).K / Nat.cast 2))⟩ : ((_ : (_ : Sigma q126) × ℝ) × ℝ)) :) :) :); have q280 := (fun (q278 : ShelfModel.Sample) => NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run
          (q45.run q278))).toStationField⟩) :); (Transfer.tr_all _ _ (fun s => ∀ (x : NSA.Obj.El q9) (A : NSA.Obj.El q35), ieval (ieval (ieval q43 s) x) A = cardKey z s x (Slot.mu s) A) (fun i s => ∀ (x : ℝ) (A : Gal((q2 (q4.run
          (q45.run i))).K/ℚ) → Matrix (q2 (q4.run (q45.run i))).L (q2 (q4.run (q45.run i))).L (q2 (q4.run (q45.run i))).K), q46 i s x A = Program.index (q2 (q4.run (q45.run i))).toProgram (Flyer.single (q2 (q4.run
          (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A) (x + s.t * Band.ell s.toBand - s.t * Band.ell s.toBand) (((q2 (q4.run (q45.run i))).bar ^ 2 + Nat.cast 2 * (q2 (q4.run (q45.run i))).bar ^ 2) * ((Flyer.single (q2 (q4.run
          (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run i))).toScenery s x
          (s.t * Band.ell s.toBand) A).s.b⁻¹)) + Scenery.coeff (q2 (q4.run (q45.run i))).toScenery * ((Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run
          (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run (q45.run i))).toScenery s x
          (s.t * Band.ell s.toBand) A).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.toBand)) + (Flyer.single (q2 (q4.run (q45.run i))).toScenery s x
          (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single
          (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run (q45.run i))).toScenery s x (s.t * Band.ell s.toBand) A).s (Scenery.n (q2 (q4.run
          (q45.run i))).toScenery)) * (rdLog (q2 (q4.run (q45.run i))).K / Nat.cast 2))) :) (@Transfer.tr_std q45.stage Type Stamp) q266 :) :); have q285 := (fun (q283 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q2
          (q4.run q283)).toStationField⟩) :); have q293 := (fun (q286 : ShelfModel.Sample) (q287 : Stamp) (q288 : ℝ) => have q290 := (NF.Gal._proof_1 (⟨PUnit.unit, (q2 (q4.run q286)).toStationField⟩) :); fun (q289 : Gal((q2
          (q4.run q286)).K/ℚ) → Matrix (q2 (q4.run q286)).L (q2 (q4.run q286)).L (q2 (q4.run q286)).K) => have q291 := (NF.kits._proof_1 (⟨PUnit.unit, (q2 (q4.run q286)).toStationField⟩) :); (Advert.index._proof_1 ((⟨⟨⟨⟨⟨PUnit.unit, q2
          (q4.run q286)⟩, q5 q286⟩, Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289⟩, q288 + q287.t * Band.ell q287.toBand - q287.t * Band.ell q287.toBand⟩, ((q2
          (q4.run q286)).bar ^ 2 + Nat.cast 2 * (q2 (q4.run q286)).bar ^ 2) * ((Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.t * ((Flyer.single (q2 (q4.run q286)).toScenery q287 q288
          (q287.t * Band.ell q287.toBand) q289).s.a⁻¹ - (Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.b⁻¹)) + Scenery.coeff (q2 (q4.run q286)).toScenery * ((Flyer.single (q2
          (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.t * ((Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.t * ((Flyer.single (q2 (q4.run q286)).toScenery q287 q288
          (q287.t * Band.ell q287.toBand) q289).s.a⁻¹ - (Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2
          (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.toBand)) + (Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.t * ((Flyer.single (q2
          (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.t * ((Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.a⁻¹ - (Flyer.single (q2
          (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run q286)).toScenery q287 q288 (q287.t * Band.ell q287.toBand) q289).s (Scenery.n (q2
          (q4.run q286)).toScenery)) * (rdLog (q2 (q4.run q286)).K / Nat.cast 2))⟩ : ((_ : (_ : Sigma q126) × ℝ) × ℝ)) :) :) :); have q296 := (fun (q294 : ShelfModel.Sample) => NF.kits._proof_1 (⟨PUnit.unit, (q2
          (q4.run q294)).toStationField⟩) :); have q297 := (Transfer.tr_ex q44 _ (fun g => ∀ (s : Slot) (x : NSA.Obj.El q9) (A : NSA.Obj.El q35), ieval (ieval (ieval g s) x) A = cardKey z s x (Slot.mu s) A) ((fun i g => ∀ (s : Stamp)
          (x : ℝ) (A : Gal((q2 (q4.run i)).K/ℚ) → Matrix (q2 (q4.run i)).L (q2 (q4.run i)).L (q2 (q4.run i)).K), g s x A = Program.index (q2 (q4.run i)).toProgram (Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A)
          (x + s.t * Band.ell s.toBand - s.t * Band.ell s.toBand) (((q2 (q4.run i)).bar ^ 2 + Nat.cast 2 * (q2 (q4.run i)).bar ^ 2) * ((Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2
          (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.b⁻¹)) + Scenery.coeff (q2 (q4.run i)).toScenery * ((Flyer.single (q2
          (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run i)).toScenery s x
          (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (Flyer.single (q2 (q4.run i)).toScenery s x
          (s.t * Band.ell s.toBand) A).s.toBand)) + (Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.t * ((Flyer.single (q2
          (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.a⁻¹ - (Flyer.single (q2 (q4.run i)).toScenery s x (s.t * Band.ell s.toBand) A).s.b⁻¹)) * (Sharp.discFactor (Stamp.m (Flyer.single (q2 (q4.run i)).toScenery s x
          (s.t * Band.ell s.toBand) A).s (Scenery.n (q2 (q4.run i)).toScenery)) * (rdLog (q2 (q4.run i)).K / Nat.cast 2))) : ((i : ShelfModel.Sample) → (Stamp → ℝ → (Gal((q2 (q4.run i)).K/ℚ) → Matrix (q2 (q4.run i)).L (q2 (q4.run i)).L (q2
          (q4.run i)).K) → (q2 (q4.run i)).U) → Prop)) :) (Transfer.Prog.rep_readType _ q34 _ _ q42) q282 :); have q299 := (Transfer.finish _ _ q297 (fun (q298 : ShelfModel.Sample) => q0 _ (q5 q298)) :);
          (Transfer.doneBase q4.stage _ q299 :) :); (Transfer.dischargeProof _ _ _ (id (@opened _ qi1 qi2)) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.p _ q2
          (@Transfer.Prog.models_empty q1) q3)) q300 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q302 :)
        exact Transfer.doneClose _ _ q304); intro capture capture); exact ⟨_,fun _ _ _ => rfl⟩
  obtain ⟨cart,h₃⟩ : ∃ g : Quotes ⟶ᵢ z.high.Cart ⟶ᵢ (z.showing .high).U, ∀ c f, g c f = z.cartKey c f := by
    (suffices q0 : ∀ (capture : ℕ) (capture_1 : Production) (capture_2 : Nonempty capture_1.U)
       (capture_3 : capture_1.pad = capture), ∃ (g : QuoteData → (Fin capture → Gal(capture_1.K/ℚ) → Matrix capture_1.L capture_1.L capture_1.K) → capture_1.U), ∀ (c : QuoteData)
       (f : Fin capture → Gal(capture_1.K/ℚ) → Matrix capture_1.L capture_1.L capture_1.K), g c f = Program.index capture_1.toProgram { x := fun (x : Scenery.Pad capture_1.toScenery) => c.x, y := c.y, s := c.s, A := fun
                                                                                                                                          (j : Scenery.Pad capture_1.toScenery) => f (Fin.cast (cart._proof_5 ⟨Sigma.mk (β := fun
       (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).K)
       (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
       Production) PUnit.unit capture_1) c) capture) f, capture_3⟩) j) } (∑ j : Scenery.Pad capture_1.toScenery, Flyer.x { x := fun (x : Scenery.Pad capture_1.toScenery) => c.x, y := c.y, s := c.s, A := fun
                                                                                                                             (j : Scenery.Pad capture_1.toScenery) => f (Fin.cast (cart._proof_5 (⟨Sigma.mk (β := fun
                                                                                                                             (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) =>
                                                                                                                             Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L
                                                                                                                             (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun
                                                                                                                             (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun
                                                                                                                             (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk (β := fun (ρ : PUnit.{1}) =>
                                                                                                                             Production) PUnit.unit capture_1) c) capture) f, capture_3⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).K) // (Production.toProgram ρ.1.1.1.2).pad = ρ.1.2 })) j) : Flyer capture_1.toScenery } j + Flyer.y
       (z := capture_1.toScenery) { x := fun (x : Scenery.Pad capture_1.toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad capture_1.toScenery) => f (Fin.cast (cart._proof_5 (⟨Sigma.mk (β := fun
                                      (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                      (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk (β := fun
                                      (ρ : PUnit.{1}) => Production) PUnit.unit capture_1) c) capture) f, capture_3⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix
                                                                                                                           (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                                                                                                           (Production.toProgram ρ.1.1.2).K) // (Production.toProgram ρ.1.1.1.2).pad = ρ.1.2 })) j) : Flyer capture_1.toScenery } - (Flyer.s
       (z := capture_1.toScenery) { x := fun (x : Scenery.Pad capture_1.toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad capture_1.toScenery) => f (Fin.cast (cart._proof_5 (⟨Sigma.mk (β := fun
                                      (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                      (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk (β := fun
                                      (ρ : PUnit.{1}) => Production) PUnit.unit capture_1) c) capture) f, capture_3⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix
                                                                                                                           (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                                                                                                           (Production.toProgram ρ.1.1.2).K) // (Production.toProgram ρ.1.1.1.2).pad = ρ.1.2 })) j) : Flyer capture_1.toScenery }).t * Band.ell
       (Flyer.s (z := capture_1.toScenery) { x := fun (x : Scenery.Pad capture_1.toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad capture_1.toScenery) => f (Fin.cast (cart._proof_5 (⟨Sigma.mk (β := fun
                                               (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) => Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                               (Production.toProgram ρ.1.1.2).K) (Sigma.mk (β := fun (ρ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) => ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × Production) => QuoteData) (Sigma.mk
                                               (β := fun (ρ : PUnit.{1}) => Production) PUnit.unit capture_1) c) capture) f, capture_3⟩ : { ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Production) × QuoteData) × ℕ) × (Fin ρ.2 → Gal((Production.toProgram ρ.1.1.2).K/ℚ) → Matrix
                                                                                                                                              (Production.toProgram ρ.1.1.2).L (Production.toProgram ρ.1.1.2).L
                                                                                                                                              (Production.toProgram ρ.1.1.2).K) // (Production.toProgram ρ.1.1.1.2).pad = ρ.1.2 })) j) : Flyer capture_1.toScenery }).toBand)
       (c.y * (c.s.t * (c.s.a⁻¹ - c.s.b⁻¹)) + capture_1.K0 / Nat.cast (nat_lit 100000000) * (c.s.t * (c.s.t * (c.s.a⁻¹ - c.s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell c.s.toBand))) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q6 := fixed Production
        let q9 := fun (ρ : PUnit.{1}) => Production
        let q14 := GermKit.U.standard Type
        let q17 := sceneOf z.p
        let q20 := fun (ρ : PUnit.{1}) => Scenery
        let q23 := fixed StationField
        let q24 := high z
        let q25 := q24.k
        let q28 := fun (ρ : (_ : PUnit.{1}) × StationField) => Gal(ρ.2.K/ℚ)
        let q29 := NF.Gal q25
        let q31 := q24.L
        let q37 := fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K
        let q39 := fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => ρ.1.2 → ρ.2
        let q41 := Params.Cart q24
        let q43 := Performance.U (showing z View.high)
        let q45 := Arr q41 q43
        let q48 := Arr Quotes q45
        let q109 := fun (ρ : Sigma q9) => Nonempty ρ.2.U
        let q110 := Transfer.Prog.push PUnit.{1} q9 q6 Transfer.Prog.empty z.p
        let q114 := fun (ρ : Sigma q9) => QuoteData
        let q115 := fun (ρ : (_ : Sigma q114) × ℕ) => Fin ρ.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.1.1.2.L ρ.1.1.2.L ρ.1.1.2.K
        have q117 := ticketNo._proof_2 z
        let q120 := fun (ρ : Subtype q109) => Flyer ρ.1.2.toScenery
        have q121 := @opened _ qi1 qi2
        let q123 := fixed ℝ
        let q149 := q24.K0
        let q150 := q149 / 100000000
        have q179 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q149 100000000
        have q283 := fun (q1 : ShelfModel.Stage) => have q281 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (EjN 14) q2) => have q279 := (fun (q4 : ShelfModel.Sample → Production) (q5 : Rep q1 z.p q4) => have q277 := (fun
          (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Nonempty (q4 (q7.run i)).U) => have q10 := (Transfer.Prog.models_push _ q9 q6 _ z.p _ (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :);
          have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (ticketNo._proof_2 z) _ q10 :);
          have q275 : (∀ (q12 : Reidx q7.stage), (∀ (i : ShelfModel.Sample), (q4 (q7.run (q12.run i))).pad = q2 (q7.run (q12.run i))) → Transfer.Need q12.stage ShelfModel.Stage.first (∃ (x : NSA.Obj.El q48), ∀ (c : NSA.Obj.El Quotes)
            (f : NSA.Obj.El q41), ieval (ieval x c) f = cartKey z c f)) := (fun (q12 : Reidx q7.stage) (q13 : ∀ (i : ShelfModel.Sample), (q4 (q7.run (q12.run i))).pad = q2 (q7.run (q12.run i))) => have q15 := (Transfer.Prog.models_push _
          (fun ρ => Type) q14 _ Quotes _ (fun i => QuoteData) (@Transfer.Prog.models_empty q12.stage) (@Transfer.tr_std q12.stage Type QuoteData) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Quota _ (fun i => Fin (q2
          (q7.run (q12.run i)))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (@Rep.reidx _ _ _ _ _
          (Rep.reidx q3 q7) q12))) :); have q18 := (Transfer.Prog.models_push _ q9 q6 _ z.p _ (fun i => q4 (q7.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q7) q12) :);
          have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q18 :); have q21 := (Transfer.Prog.models_push _ q20 (fixed Scenery) _ q17 _ (fun i => (q4 (q7.run (q12.run i))).toScenery)
          (@Transfer.Prog.models_empty q12.stage) q19 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q17) _ q21 :); let q26 := (fun i => (q4 (q7.run (q12.run i))).toStationField :);
          have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) q23 _ q25 _ q26 (@Transfer.Prog.models_empty q12.stage) q22 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q29 _ (fun i => Gal((q4 (q7.run
          (q12.run i))).K/ℚ)) (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_readType _ q28 _ _ q27) :); let q32 := (fun i => (q4 (q7.run (q12.run i))).L :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q14 _ q31 _ q32 (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q21 :); have q35 := (Transfer.Prog.models_push _
          (fun ρ => Type) q14 _ q31 _ q32 q33 q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q23 _ q25 _ q26 q35 q22 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Params.mat q24) _ (fun i =>
          Matrix (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).K) q30 (Transfer.Prog.rep_readType _ q37 _ _ q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Params.branch q24) _
          (fun i => Gal((q4 (q7.run (q12.run i))).K/ℚ) → Matrix (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).K) q16 (Transfer.Prog.rep_readType _ q39 _ _ q38) :); have q42 := (Transfer.Prog.models_push _
          (fun ρ => Type) q14 _ q41 _ (fun i => Fin (q2 (q7.run (q12.run i))) → Gal((q4 (q7.run (q12.run i))).K/ℚ) → Matrix (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).K)
          (@Transfer.Prog.models_empty q12.stage) (Transfer.Prog.rep_readType _ q39 _ _ q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => (q4 (q7.run (q12.run i))).U) q42
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) q9 q6 _ _ _ _ (@Transfer.Prog.models_empty q12.stage) (Rep.reidx (Rep.reidx q5 q7) q12))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q14 _ q45 _ (fun i => (Fin (q2 (q7.run (q12.run i))) → Gal((q4 (q7.run (q12.run i))).K/ℚ) → Matrix (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).K) → (q4 (q7.run (q12.run i))).U) q15
          (Transfer.Prog.rep_readType _ q39 _ _ q44) :); have q254 := (fun (q47 : NSA.Obj.El q48) (q49 : Reidx q12.stage) (q50 : (i : ShelfModel.Sample) → QuoteData → (Fin (q2 (q7.run (q12.run (q49.run i)))) → Gal((q4 (q7.run (q12.run
          (q49.run i)))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run i)))).L (q4 (q7.run (q12.run (q49.run i)))).L (q4 (q7.run (q12.run (q49.run i)))).K) → (q4 (q7.run (q12.run (q49.run i)))).U) (q51 : Rep q49.stage q47 q50) =>
          have q220 := (fun (q217 : Reidx q49.stage) (q218 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run (q217.run q218))))).toStationField⟩) :); have q228 := (fun (q221 : Reidx q49.stage)
          (q222 : ShelfModel.Sample → QuoteData) (q223 : ShelfModel.Sample) => have q225 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toStationField⟩) :); fun (q224 : Fin (q2 (q7.run (q12.run (q49.run
          (q221.run q223))))) → Gal((q4 (q7.run (q12.run (q49.run (q221.run q223))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q221.run q223))))).L (q4 (q7.run (q12.run (q49.run (q221.run q223))))).L (q4 (q7.run (q12.run (q49.run
          (q221.run q223))))).K) => have q226 := (cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run (q49.run (q221.run q223))))⟩, q222 q223⟩, q2 (q7.run (q12.run (q49.run (q221.run q223))))⟩, q224⟩, q13 (q49.run (q221.run q223))⟩) :);
          (Advert.index._proof_1 (Sigma.mk (β := fun (ρ : (_ : Sigma q120) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Sigma q120) => ℝ) (Sigma.mk (β := q120) ⟨Sigma.mk (β := q9) PUnit.unit (q4 (q7.run (q12.run (q49.run (q221.run q223))))), q8
          (q12.run (q49.run (q221.run q223)))⟩ { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery) => (q222 q223).x, y := (q222 q223).y, s := (q222 q223).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run
                                                   (q49.run (q221.run q223))))).toScenery) => q224 (Fin.cast q226 j) }) (∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
          (q221.run q223))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery) => (q222 q223).x, y := (q222 q223).y, s := (q222 q223).s, A := fun (j : Scenery.Pad (q4 (q7.run
                                                     (q12.run (q49.run (q221.run q223))))).toScenery) => q224 (Fin.cast q226 j) : Flyer (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run
          (q49.run (q221.run q223))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery) => (q222 q223).x, y := (q222 q223).y, s := (q222 q223).s, A := fun (j : Scenery.Pad (q4 (q7.run
                                                      (q12.run (q49.run (q221.run q223))))).toScenery) => q224 (Fin.cast q226 j) : Flyer (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery } - (Flyer.s (z := (q4 (q7.run (q12.run
          (q49.run (q221.run q223))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery) => (q222 q223).x, y := (q222 q223).y, s := (q222 q223).s, A := fun (j : Scenery.Pad (q4 (q7.run
                                                      (q12.run (q49.run (q221.run q223))))).toScenery) => q224 (Fin.cast q226 j) : Flyer (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run
          (q12.run (q49.run (q221.run q223))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery) => (q222 q223).x, y := (q222 q223).y, s := (q222 q223).s, A := fun (j : Scenery.Pad (q4
                                                               (q7.run (q12.run (q49.run (q221.run q223))))).toScenery) => q224 (Fin.cast q226 j) : Flyer (q4 (q7.run (q12.run (q49.run (q221.run q223))))).toScenery }).toBand))
          ((q222 q223).y * ((q222 q223).s.t * ((q222 q223).s.a⁻¹ - (q222 q223).s.b⁻¹)) + (q4 (q7.run (q12.run (q49.run (q221.run q223))))).K0 / Nat.cast
          (nat_lit 100000000) * ((q222 q223).s.t * ((q222 q223).s.t * ((q222 q223).s.a⁻¹ - (q222 q223).s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell (q222 q223).s.toBand)))) :) :); have q235 := (fun (q229 : Reidx q49.stage)
          (q230 : ShelfModel.Sample → QuoteData) (q231 : ShelfModel.Sample) => have q233 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run (q229.run q231))))).toStationField⟩) :); fun (q232 : Fin (q2 (q7.run (q12.run (q49.run
          (q229.run q231))))) → Gal((q4 (q7.run (q12.run (q49.run (q229.run q231))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q229.run q231))))).L (q4 (q7.run (q12.run (q49.run (q229.run q231))))).L (q4 (q7.run (q12.run (q49.run
          (q229.run q231))))).K) => cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run (q49.run (q229.run q231))))⟩, q230 q231⟩, q2 (q7.run (q12.run (q49.run (q229.run q231))))⟩, q232⟩, q13 (q49.run (q229.run q231))⟩) :);
          have q236 : (∀ (q52 : NSA.Obj.El Quotes) (q53 : Reidx q49.stage) (q54 : ShelfModel.Sample → QuoteData), Rep q53.stage (α := fun (i : ShelfModel.Sample) => QuoteData) q52 q54 → Transfer.Tr q53.stage (∀ (x : NSA.Obj.El q41), ieval
            (ieval q47 q52) x = cartKey z q52 x) fun (i : ShelfModel.Sample) => ∀ (y : Fin (q2 (q7.run (q12.run (q49.run (q53.run i))))) → Gal((q4 (q7.run (q12.run (q49.run (q53.run i))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run
            (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).K), q50 (q53.run i) (q54 i) y = Program.index (q4 (q7.run (q12.run (q49.run
            (q53.run i))))).toProgram { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                          (q53.run i))))).toScenery) => y (Fin.cast (q235 q53 q54 i y) j) } (∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
            (q53.run i))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                                   (q53.run i))))).toScenery) => y (Fin.cast (q235 q53 q54 i y) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run (q49.run
            (q53.run i))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                           (q53.run i))))).toScenery) => y (Fin.cast (q235 q53 q54 i y) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery } - (Flyer.s (z := (q4 (q7.run (q12.run (q49.run
            (q53.run i))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                           (q53.run i))))).toScenery) => y (Fin.cast (q235 q53 q54 i y) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run (q12.run (q49.run
            (q53.run i))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                           (q53.run i))))).toScenery) => y (Fin.cast (q235 q53 q54 i y) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery }).toBand)
            ((q54 i).y * ((q54 i).s.t * ((q54 i).s.a⁻¹ - (q54 i).s.b⁻¹)) + (q4 (q7.run (q12.run (q49.run (q53.run i))))).K0 / Nat.cast (nat_lit 100000000) * ((q54 i).s.t * ((q54 i).s.t * ((q54 i).s.a⁻¹ - (q54 i).s.b⁻¹)) * Real.log (Nat.cast
            (nat_lit 2) / Band.ell (q54 i).s.toBand)))) := (fun (q52 : NSA.Obj.El Quotes) (q53 : Reidx q49.stage) (q54 : ShelfModel.Sample → QuoteData) (q55 : Rep q53.stage q52 q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q3 q7) q12) q49) q53 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 14) _ (fun i => q2 (q7.run (q12.run (q49.run (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) q56 :);
          have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Quota _ (fun i => Fin (q2 (q7.run (q12.run (q49.run (q53.run i))))))
          (@Transfer.Prog.models_empty q53.stage) q58 :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ (@Transfer.Prog.models_push _ (PUnit.{1}) q9 q6 _ _ _ _ (@Transfer.Prog.models_empty q53.stage)
          (@Rep.reidx _ q6 _ z.p _ (@Rep.reidx _ q6 _ z.p _ (Rep.reidx (Rep.reidx q5 q7) q12) q49) q53)) :); have q61 := (Transfer.Prog.models_push _ q20 (fixed Scenery) _ q17 _ (fun i => (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).toScenery) (@Transfer.Prog.models_empty q53.stage) q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q17) _ q61 :); let q63 := (fun i => (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).toStationField :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q23 _ q25 _ q63 (@Transfer.Prog.models_empty q53.stage) q62 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q14 _ q29 _ (fun i => Gal((q4 (q7.run (q12.run (q49.run (q53.run i))))).K/ℚ)) (@Transfer.Prog.models_empty q53.stage) (Transfer.Prog.rep_readType _ q28 _ _ q64) :); let q66 := (fun i => (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).L :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q31 _ q66 (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q61) :); have q68 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.2.L) _ _ q61 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q31 _ q66 q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => StationField) q23 _ q25 _ q63 q69 q62 :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Params.mat q24) _ (fun i => Matrix (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).K) q65 (Transfer.Prog.rep_readType _ q37 _ _ q70) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Params.branch q24) _ (fun i => Gal((q4 (q7.run (q12.run (q49.run (q53.run i))))).K/ℚ) → Matrix
          (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).K) q59 (Transfer.Prog.rep_readType _ q39 _ _ q71) :); let q148 := (Slot.nu
          (Quote.s q52) :); let q151 := (q150 * Slot.self (Quote.s q52) :); have q152 := (@instAddHy._proof_1 ℝ Real.instAdd (Quote.y q52 * q148) q151 :); have q153 := (@instMulHy._proof_1 ℝ Real.instMul (Quote.y q52) q148 :);
          let q157 := ((Slot.a (Quote.s q52))⁻¹ :); let q158 := ((Slot.b (Quote.s q52))⁻¹ :); have q159 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s q52)) (q157 - q158) :); have q164 := (@instInvHy._proof_1 ℝ Real.instInv (Slot.a
          (Quote.s q52)) :); have q170 := (@instInvHy._proof_1 ℝ Real.instInv (Slot.b (Quote.s q52)) :); have q178 := (@instMulHy._proof_1 ℝ Real.instMul q150 (Slot.self (Quote.s q52)) :); let q184 := (2 / Slot.ell (Quote.s q52) :);
          have q185 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s q52) * q148) (hlog q184) :); have q186 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t (Quote.s q52)) q148 :);
          have q189 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 2 (Slot.ell (Quote.s q52)) :); have q200 := (fun (q73 : NSA.Obj.El q41) (q74 : Reidx q53.stage) (q75 : (i : ShelfModel.Sample) → Fin (q2 (q7.run (q12.run (q49.run
          (q53.run (q74.run i)))))) → Gal((q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run
          (q12.run (q49.run (q53.run (q74.run i)))))).K) => let q77 := (q74.stage :); fun (q76 : Rep q77 q73 q75) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ Quota _ (fun i => Fin (q2 (q7.run (q12.run (q49.run (q53.run
          (q74.run i))))))) (@Transfer.Prog.models_empty q77) (@Transfer.Prog.rep_readType q77 _ _ _ _ (@Transfer.Prog.models_push q77 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q77) (@Rep.reidx _ _ _ _ _ q56 q74))) :);
          let q79 := (fun i => q4 (q7.run (q12.run (q49.run (q53.run (q74.run i))))) :); have q80 := (Transfer.Prog.models_push _ q9 q6 _ z.p _ q79 (@Transfer.Prog.models_empty q77) (@Rep.reidx _ q6 _ z.p _ (@Rep.reidx _ q6 _ z.p _
          (@Rep.reidx _ q6 _ z.p _ (Rep.reidx (Rep.reidx q5 q7) q12) q49) q53) q74) :); have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 z.p) _ q80 :); have q82 := (Transfer.Prog.models_push _ q20 (fixed Scenery) _ q17 _
          (fun i => (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) (@Transfer.Prog.models_empty q77) q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q17) _ q82 :); let q84 := (fun i => (q4
          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toStationField :); have q85 := (Transfer.Prog.models_push _ (fun ρ => StationField) q23 _ q25 _ q84 (@Transfer.Prog.models_empty q77) q83 :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q29 _ (fun i => Gal((q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K/ℚ)) (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_readType _ q28 _ _ q85) :);
          let q87 := (fun i => (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q31 _ q87 (@Transfer.Prog.models_empty q77)
          (@Transfer.Prog.rep_readType q77 _ _ _ _ q82) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q82 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q31 _ q87 q88 q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => StationField) q23 _ q25 _ q84 q90 q83 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ (Params.mat q24) _ (fun i => Matrix (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K) q86 (Transfer.Prog.rep_readType _ q37 _ _ q91) :); have q93 := (Transfer.Prog.models_push _
          (fun ρ => Type) q14 _ (Params.branch q24) _ (fun i => Gal((q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K) q78 (Transfer.Prog.rep_readType _ q39 _ _ q92) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q41 _ (fun i => Fin (q2 (q7.run
          (q12.run (q49.run (q53.run (q74.run i)))))) → Gal((q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K) (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_readType _ q39 _ _ q93) :); have q95 := (Transfer.Prog.models_push _ q9 q6 _
          ((showing z View.high).p) _ q79 (@Transfer.Prog.models_empty q77) (@Rep.reidx _ q6 _ z.p _ (@Rep.reidx _ q6 _ z.p _ (@Rep.reidx _ q6 _ z.p _ (Rep.reidx (Rep.reidx q5 q7) q12) q49) q53) q74) :);
          have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.U) _ _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q43 _ (fun i => (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).U) q94 q96 :);
          have q98 := (Transfer.Prog.models_push _ q39 q48 _ q47 _ (fun i => q50 (q53.run (q74.run i))) (@Transfer.Prog.models_push q77 _ _ q14 _ q45 _ _ (@Transfer.Prog.models_push q77 (PUnit.{1}) _ q14 _ _ _ _
          (@Transfer.Prog.models_empty q77) (@Transfer.tr_std q77 Type _)) (@Transfer.Prog.rep_readType q77 _ q39 _ _ q97)) (@Rep.reidx _ q48 _ q47 _ (@Rep.reidx _ q48 _ q47 q50 q51 q53) q74) :); have q99 := (Transfer.Prog.models_push _
          (fun ρ => ρ.1.1.2) Quotes _ q52 _ (fun i => q54 (q74.run i)) q98 (Rep.reidx q55 q74) :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Quotes q45 q47 q52) _ q99 :); have q101 := (@Transfer.Prog.models_push q77
          ((_ : (_ : PUnit.{1}) × Type) × Type) q39 q45 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q41) q43) (ieval q47 q52) (fun i =>
          ⟨⟨PUnit.unit, Fin (q2 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))) → Gal((q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run (q12.run
          (q49.run (q53.run (q74.run i)))))).L (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K⟩, (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).U⟩) (fun i => q50 (q53.run (q74.run i)) (q54 (q74.run i))) q97 q100 :);
          have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q41 _ q73 _ q75 q101 q76 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q41 q43 (ieval q47 q52) q73) _ q102 :); let q104 := (cart z q52 q73 :);
          have q105 := (Advert.index._proof_2 q104 (Advert.earn q104) (Params.cashBound q24 q52) (@opened _ qi1 qi2) :); have q107 := (fun (q106 : ShelfModel.Sample) => q8 (q12.run (q49.run (q53.run (q74.run q106)))) :);
          have q108 := (Transfer.Prog.models_push _ q9 q6 _ z.p _ q79 (@Transfer.Prog.models_empty q77) (@Rep.reidx _ q6 _ z.p _ (@Rep.reidx _ q6 _ z.p _ (@Rep.reidx _ q6 _ z.p _ (Rep.reidx (Rep.reidx q5 q7) q12) q49) q53) q74) :);
          have q111 := (@Transfer.Prog.models_assumeProof q77 (Sigma q9) q109 _ q110 (@opened _ qi1 qi2) (fun i => ⟨PUnit.unit, q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))⟩) q107 q108 :); have q113 := (fun
          (q112 : ShelfModel.Sample) => q13 (q49.run (q53.run (q74.run q112))) :); have q116 := (Transfer.Prog.models_push _ q115 q41 _ q73 _ q75 (@Transfer.Prog.models_push q77 _ _ _ _ _ _ _
          (@Transfer.Prog.models_push q77 _ _ _ q110 q52 _ _ q108 (Rep.reidx q55 q74)) (@Rep.reidx _ _ _ _ _ q56 q74)) q76 :); have q118 := (@Transfer.Prog.models_assumeProof q77 (Sigma q115) (fun ρ => ρ.1.1.1.2.pad = ρ.1.2)
          (Transfer.Prog.read (Sigma q9) (fun ρ => ℕ) (fun ρ => ρ.2.pad) (Transfer.Prog.push PUnit.{1} q9 q6 Transfer.Prog.empty z.p) (fixed ℕ) q117 = EjN 14) (Transfer.Prog.push ((_ : Sigma q114) × ℕ) q115 q41 (Transfer.Prog.push
          (Sigma q114) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push (Sigma q9) q114 (fixed QuoteData) q110 q52) (EjN 14)) q73) (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z) (fun i => ⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run
          (q49.run (q53.run (q74.run i)))))⟩, q54 (q74.run i)⟩, q2 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))⟩, q75 i⟩) q113 q116 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (cart._proof_2 z q52 q73) _ q118 :);
          have q122 := (@Transfer.Prog.models_push q77 (Subtype q109) q120 (Adverts z) (Transfer.Prog.assumeProof (Sigma q9) q109 (Open z) q110 q121) q104 (fun i => ⟨⟨PUnit.unit, q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))⟩, q8
          (q12.run (q49.run (q53.run (q74.run i))))⟩) (fun i => { x := fun x => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun j => q75 i (Fin.cast (cart._proof_5 ⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run
          (q49.run (q53.run (q74.run i)))))⟩, q54 (q74.run i)⟩, q2 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))⟩, q75 i⟩, q13 (q49.run (q53.run (q74.run i)))⟩) j) }) q111 q119 :); let q124 := (Advert.total q104 :);
          let q125 := (q124 + Advert.y q104 :); let q126 := (Advert.s q104 :); have q127 := (@instSubHy._proof_1 ℝ Real.instSub q125 (Slot.mu q126) :); have q128 := (@instAddHy._proof_1 ℝ Real.instAdd q124 (Advert.y q104) :);
          have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.total._proof_1 z q104) _ (@Transfer.Prog.models_push q77 _ _ _ q110 q104 _ _ q108 q119) :); have q132 := (fun (q130 : ShelfModel.Sample) => cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4
          (q7.run (q12.run (q49.run (q53.run (q74.run q130)))))⟩, q54 (q74.run q130)⟩, q2 (q7.run (q12.run (q49.run (q53.run (q74.run q130)))))⟩, q75 q130⟩, q13 (q49.run (q53.run (q74.run q130)))⟩) :);
          have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q124 _ (fun (i : ShelfModel.Sample) => ∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun
                                                  (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) } j) (@Transfer.Prog.models_empty q77) q129 :);
          have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@Advert.y._proof_1 z q104) _ (@Transfer.Prog.models_push q77 _ _ _ q110 q104 _ _ q108 q119) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Advert.y q104) _ (fun
          (i : ShelfModel.Sample) => Flyer.y (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) }) q133 q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q125 _ (fun
          (i : ShelfModel.Sample) => ∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun
                                                  (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) } j + Flyer.y (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery })
          (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_read _ _ _ _ _ q128 _ q135) :); have q137 := (@instMulHy._proof_1 ℝ Real.instMul (Slot.t q126) (Slot.ell q126) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
          (@Advert.s._proof_1 z q104) _ (@Transfer.Prog.models_push q77 _ _ _ q110 q104 _ _ q108 q119) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ q126 _ (fun (i : ShelfModel.Sample) => Flyer.s (z := (q4
          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54
                                                                             (q74.run i)).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) })
          (@Transfer.Prog.models_empty q77) q138 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 q126) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.t q126) _ (fun
          (i : ShelfModel.Sample) => (Flyer.s (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) }).t) (@Transfer.Prog.models_empty q77) q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _
          (Slot.I._proof_1 q126) _ q139 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I q126) _ (fun (i : ShelfModel.Sample) => (Flyer.s (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) }).toBand) (@Transfer.Prog.models_empty q77) q142 :); have q144 := (Transfer.Prog.rep_read _ _ _ _ _
          (HB.ell._proof_1 (Slot.I q126)) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.ell q126) _ (fun (i : ShelfModel.Sample) => Band.ell (Flyer.s (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) }).toBand) q141 q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.mu q126) _
          (fun (i : ShelfModel.Sample) => (Flyer.s (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery }).t * Band.ell (Flyer.s
          (z := (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54
                                                                                       (q74.run i)).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4
                                                                                       (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery }).toBand) q136 (Transfer.Prog.rep_read _ _ _ _ _ q137 _ q145) :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Advert.earn q104) _ (fun (i : ShelfModel.Sample) => ∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun
                                                  (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run
                                                  (q74.run i)))))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery } - (Flyer.s (z := (q4 (q7.run
          (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54
                                                                     (q74.run i)).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4 (q7.run (q12.run
                                                                     (q49.run (q53.run (q74.run i)))))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => (q54 (q74.run i)).x, y := (q54 (q74.run i)).y, s := (q54 (q74.run i)).s, A := fun (j : Scenery.Pad (q4
                                          (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery) => q75 i (Fin.cast (q132 i) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).toScenery }).toBand) q122
          (Transfer.Prog.rep_read _ _ _ _ _ q127 _ q146) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => QuoteData) (fixed QuoteData) _ q52 _ (fun i => q54 (q74.run i)) (@Transfer.Prog.models_empty q77) (Rep.reidx q55 q74) :);
          have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.y._proof_1 q52) _ q154 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Quote.y q52) _ (fun i => (q54 (q74.run i)).y)
          (@Transfer.Prog.models_empty q77) q155 :); have q160 := (Transfer.Prog.rep_read _ _ _ _ _ (Quote.s._proof_1 q52) _ q154 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ (Quote.s q52) _ (fun i => (q54
          (q74.run i)).s) (@Transfer.Prog.models_empty q77) q160 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.t._proof_1 (Quote.s q52)) _ q161 :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.t
          (Quote.s q52)) _ (fun i => (q54 (q74.run i)).s.t) (@Transfer.Prog.models_empty q77) q162 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 (Quote.s q52)) _ q161 :); have q166 := (Transfer.Prog.models_push _
          (fun ρ => Band) (fixed Band) _ (Slot.I (Quote.s q52)) _ (fun i => (q54 (q74.run i)).s.toBand) (@Transfer.Prog.models_empty q77) q165 :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I
          (Quote.s q52))) _ q166 :); have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.a (Quote.s q52)) _ (fun i => (q54 (q74.run i)).s.a) (@Transfer.Prog.models_empty q77) q167 :);
          have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q157 _ (fun i => (q54 (q74.run i)).s.a⁻¹) (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q168) :);
          have q171 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I (Quote.s q52))) _ q166 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.b (Quote.s q52)) _ (fun i => (q54 (q74.run i)).s.b)
          (@Transfer.Prog.models_empty q77) q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q158 _ (fun i => (q54 (q74.run i)).s.b⁻¹) q169 (Transfer.Prog.rep_read _ _ _ _ _ q170 _ q172) :);
          have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q157 q158) _ q173 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (q157 - q158) _ (fun i => (q54 (q74.run i)).s.a⁻¹ - (q54
          (q74.run i)).s.b⁻¹) q163 q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q148 _ (fun i => (q54 (q74.run i)).s.t * ((q54 (q74.run i)).s.a⁻¹ - (q54 (q74.run i)).s.b⁻¹)) q156
          (Transfer.Prog.rep_read _ _ _ _ _ q159 _ q175) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Quote.y q52 * q148) _ (fun i => (q54 (q74.run i)).y * ((q54 (q74.run i)).s.t * ((q54 (q74.run i)).s.a⁻¹ - (q54
          (q74.run i)).s.b⁻¹))) (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_read _ _ _ _ _ q153 _ q176) :); have q180 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_4 q17) _ q82 :); have q181 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q123 _ q149 _ (fun i => (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K0) (@Transfer.Prog.models_empty q77) q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ 100000000 _ (fun i =>
          Nat.cast 100000000) q181 (@Transfer.tr_std q77 ℝ (Nat.cast 100000000)) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q150 _ (fun i => (q4 (q7.run (q12.run (q49.run (q53.run
          (q74.run i)))))).K0 / Nat.cast 100000000) (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_read _ _ _ _ _ q179 _ q182) :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ q186 _
          (@Transfer.Prog.models_push q77 _ _ q123 _ q148 _ _ q163 (Transfer.Prog.rep_read _ _ _ _ _ q159 _ q175)) :); have q188 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.t (Quote.s q52) * q148) _ (fun i => (q54
          (q74.run i)).s.t * ((q54 (q74.run i)).s.t * ((q54 (q74.run i)).s.a⁻¹ - (q54 (q74.run i)).s.b⁻¹))) (@Transfer.Prog.models_empty q77) q187 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ 2 _ (fun i => Nat.cast 2)
          (@Transfer.Prog.models_empty q77) (@Transfer.tr_std q77 ℝ (Nat.cast 2)) :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.ell._proof_1 (Slot.I (Quote.s q52))) _ q166 :); have q192 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q123 _ (Slot.ell (Quote.s q52)) _ (fun i => Band.ell (q54 (q74.run i)).s.toBand) q190 q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q184 _ (fun i => Nat.cast 2 / Band.ell (q54 (q74.run i)).s.toBand)
          (@Transfer.Prog.models_empty q77) (Transfer.Prog.rep_read _ _ _ _ _ q189 _ q192) :); have q194 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 q184) _ q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _
          (hlog q184) _ (fun i => Real.log (Nat.cast 2 / Band.ell (q54 (q74.run i)).s.toBand)) q188 q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ (Slot.self (Quote.s q52)) _ (fun i => (q54 (q74.run i)).s.t * ((q54
          (q74.run i)).s.t * ((q54 (q74.run i)).s.a⁻¹ - (q54 (q74.run i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (q54 (q74.run i)).s.toBand)) q183 (Transfer.Prog.rep_read _ _ _ _ _ q185 _ q195) :);
          have q197 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _ q151 _ (fun i => (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K0 / Nat.cast 100000000 * ((q54 (q74.run i)).s.t * ((q54 (q74.run i)).s.t * ((q54
          (q74.run i)).s.a⁻¹ - (q54 (q74.run i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (q54 (q74.run i)).s.toBand))) q177 (Transfer.Prog.rep_read _ _ _ _ _ q178 _ q196) :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q123 _
          (Params.cashBound q24 q52) _ (fun i => (q54 (q74.run i)).y * ((q54 (q74.run i)).s.t * ((q54 (q74.run i)).s.a⁻¹ - (q54 (q74.run i)).s.b⁻¹)) + (q4 (q7.run (q12.run (q49.run (q53.run (q74.run i)))))).K0 / Nat.cast 100000000 * ((q54
          (q74.run i)).s.t * ((q54 (q74.run i)).s.t * ((q54 (q74.run i)).s.a⁻¹ - (q54 (q74.run i)).s.b⁻¹)) * Real.log (Nat.cast 2 / Band.ell (q54 (q74.run i)).s.toBand))) q147 (Transfer.Prog.rep_read _ _ _ _ _ q152 _ q197) :);
          (Transfer.tr_eq _ _ (ieval (ieval q47 q52) q73) (cartKey z q52 q73) _ _ q103 (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q198) :) :); have q203 := (fun (q201 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run
          (q49.run (q53.run q201))))).toStationField⟩) :); have q209 := (fun (q204 : ShelfModel.Sample) => have q206 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toStationField⟩) :); fun (q205 : Fin (q2
          (q7.run (q12.run (q49.run (q53.run q204))))) → Gal((q4 (q7.run (q12.run (q49.run (q53.run q204))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run q204))))).L (q4 (q7.run (q12.run (q49.run (q53.run q204))))).L (q4 (q7.run
          (q12.run (q49.run (q53.run q204))))).K) => have q207 := (cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run (q49.run (q53.run q204))))⟩, q54 q204⟩, q2 (q7.run (q12.run (q49.run (q53.run q204))))⟩, q205⟩, q13 (q49.run
          (q53.run q204))⟩) :); (Advert.index._proof_1 (Sigma.mk (β := fun (ρ : (_ : Sigma q120) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Sigma q120) => ℝ) (Sigma.mk (β := q120) ⟨Sigma.mk (β := q9) PUnit.unit (q4 (q7.run (q12.run (q49.run
          (q53.run q204))))), q8 (q12.run (q49.run (q53.run q204)))⟩ { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery) => (q54 q204).x, y := (q54 q204).y, s := (q54 q204).s, A := fun (j : Scenery.Pad
                                                                         (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery) => q205 (Fin.cast q207 j) }) (∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
          (q53.run q204))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery) => (q54 q204).x, y := (q54 q204).y, s := (q54 q204).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run
                                                    (q49.run (q53.run q204))))).toScenery) => q205 (Fin.cast q207 j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run (q49.run
          (q53.run q204))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery) => (q54 q204).x, y := (q54 q204).y, s := (q54 q204).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                            (q53.run q204))))).toScenery) => q205 (Fin.cast q207 j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery } - (Flyer.s (z := (q4 (q7.run (q12.run (q49.run
          (q53.run q204))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery) => (q54 q204).x, y := (q54 q204).y, s := (q54 q204).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                            (q53.run q204))))).toScenery) => q205 (Fin.cast q207 j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run (q12.run (q49.run
          (q53.run q204))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery) => (q54 q204).x, y := (q54 q204).y, s := (q54 q204).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                            (q53.run q204))))).toScenery) => q205 (Fin.cast q207 j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run q204))))).toScenery }).toBand))
          ((q54 q204).y * ((q54 q204).s.t * ((q54 q204).s.a⁻¹ - (q54 q204).s.b⁻¹)) + (q4 (q7.run (q12.run (q49.run (q53.run q204))))).K0 / Nat.cast
          (nat_lit 100000000) * ((q54 q204).s.t * ((q54 q204).s.t * ((q54 q204).s.a⁻¹ - (q54 q204).s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell (q54 q204).s.toBand)))) :) :); have q214 := (fun (q210 : ShelfModel.Sample) =>
          have q212 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run (q53.run q210))))).toStationField⟩) :); fun (q211 : Fin (q2 (q7.run (q12.run (q49.run (q53.run q210))))) → Gal((q4 (q7.run (q12.run (q49.run
          (q53.run q210))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run q210))))).L (q4 (q7.run (q12.run (q49.run (q53.run q210))))).L (q4 (q7.run (q12.run (q49.run (q53.run q210))))).K) => cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4
          (q7.run (q12.run (q49.run (q53.run q210))))⟩, q54 q210⟩, q2 (q7.run (q12.run (q49.run (q53.run q210))))⟩, q211⟩, q13 (q49.run (q53.run q210))⟩) :); have q215 := (Transfer.Prog.rep_readType _ q39 _ _ q72 :);
          (@Transfer.tr_all.{0} q53.stage q41 (fun i => Fin (q2 (q7.run (q12.run (q49.run (q53.run i))))) → Gal((q4 (q7.run (q12.run (q49.run (q53.run i))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run
          (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).K) (fun f => ieval (ieval q47 q52) f = cartKey z q52 f) (fun (i : ShelfModel.Sample) (f : Fin (q2 (q7.run (q12.run (q49.run (q53.run i))))) → Gal((q4 (q7.run
          (q12.run (q49.run (q53.run i))))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).L (q4 (q7.run (q12.run (q49.run (q53.run i))))).K) => q50 (q53.run i)
          (q54 i) f = Program.index (q4 (q7.run (q12.run (q49.run (q53.run i))))).toProgram { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun
                                                                                                (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => f (Fin.cast (q214 i f) j) } (∑ j : Scenery.Pad (q4 (q7.run (q12.run
          (q49.run (q53.run i))))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                                          (q53.run i))))).toScenery) => f (Fin.cast (q214 i f) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                         (q53.run i))))).toScenery) => f (Fin.cast (q214 i f) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery } - (Flyer.s (z := (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                         (q53.run i))))).toScenery) => f (Fin.cast (q214 i f) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run (q12.run (q49.run
          (q53.run i))))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery) => (q54 i).x, y := (q54 i).y, s := (q54 i).s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run
                                         (q53.run i))))).toScenery) => f (Fin.cast (q214 i f) j) : Flyer (q4 (q7.run (q12.run (q49.run (q53.run i))))).toScenery }).toBand) ((q54 i).y * ((q54 i).s.t * ((q54 i).s.a⁻¹ - (q54 i).s.b⁻¹)) + (q4
          (q7.run (q12.run (q49.run (q53.run i))))).K0 / Nat.cast (nat_lit 100000000) * ((q54 i).s.t * ((q54 i).s.t * ((q54 i).s.a⁻¹ - (q54 i).s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell (q54 i).s.toBand))))
          (Transfer.Prog.rep_readType _ q39 _ _ q72) q200 :) :); have q239 := (fun (q237 : ShelfModel.Sample) => NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run q237)))).toStationField⟩) :); have q246 := (fun
          (q240 : ShelfModel.Sample) (q241 : QuoteData) => have q243 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run q240)))).toStationField⟩) :); fun (q242 : Fin (q2 (q7.run (q12.run (q49.run q240)))) → Gal((q4 (q7.run
          (q12.run (q49.run q240)))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run q240)))).L (q4 (q7.run (q12.run (q49.run q240)))).L (q4 (q7.run (q12.run (q49.run q240)))).K) => have q244 := (cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run
          (q12.run (q49.run q240)))⟩, q241⟩, q2 (q7.run (q12.run (q49.run q240)))⟩, q242⟩, q13 (q49.run q240)⟩) :); (Advert.index._proof_1 (Sigma.mk (β := fun (ρ : (_ : Sigma q120) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Sigma q120) => ℝ)
          (Sigma.mk (β := q120) ⟨Sigma.mk (β := q9) PUnit.unit (q4 (q7.run (q12.run (q49.run q240)))), q8 (q12.run
          (q49.run q240))⟩ { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q241.x, y := q241.y, s := q241.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q242
                               (Fin.cast q244 j) }) (∑ j : Scenery.Pad (q4 (q7.run (q12.run
          (q49.run q240)))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q241.x, y := q241.y, s := q241.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) =>
                                                   q242 (Fin.cast q244 j) : Flyer (q4 (q7.run (q12.run (q49.run q240)))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run
          (q49.run q240)))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q241.x, y := q241.y, s := q241.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q242
                                           (Fin.cast q244 j) : Flyer (q4 (q7.run (q12.run (q49.run q240)))).toScenery } - (Flyer.s (z := (q4 (q7.run (q12.run
          (q49.run q240)))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q241.x, y := q241.y, s := q241.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q242
                                           (Fin.cast q244 j) : Flyer (q4 (q7.run (q12.run (q49.run q240)))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run (q12.run
          (q49.run q240)))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q241.x, y := q241.y, s := q241.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run q240)))).toScenery) => q242
                                           (Fin.cast q244 j) : Flyer (q4 (q7.run (q12.run (q49.run q240)))).toScenery }).toBand)) (q241.y * (q241.s.t * (q241.s.a⁻¹ - q241.s.b⁻¹)) + (q4 (q7.run (q12.run (q49.run q240)))).K0 / Nat.cast
          (nat_lit 100000000) * (q241.s.t * (q241.s.t * (q241.s.a⁻¹ - q241.s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell q241.s.toBand)))) :) :); have q252 := (fun (q247 : ShelfModel.Sample) (q248 : QuoteData) =>
          have q250 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run (q49.run q247)))).toStationField⟩) :); fun (q249 : Fin (q2 (q7.run (q12.run (q49.run q247)))) → Gal((q4 (q7.run (q12.run (q49.run q247)))).K/ℚ) → Matrix (q4 (q7.run
          (q12.run (q49.run q247)))).L (q4 (q7.run (q12.run (q49.run q247)))).L (q4 (q7.run (q12.run (q49.run q247)))).K) => cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run (q49.run q247)))⟩, q248⟩, q2 (q7.run (q12.run
          (q49.run q247)))⟩, q249⟩, q13 (q49.run q247)⟩) :); (Transfer.tr_all _ _ (fun c => ∀ (f : NSA.Obj.El q41), ieval (ieval q47 c) f = cartKey z c f) (fun (i : ShelfModel.Sample) (c : QuoteData) => ∀ (f : Fin (q2 (q7.run (q12.run
          (q49.run i)))) → Gal((q4 (q7.run (q12.run (q49.run i)))).K/ℚ) → Matrix (q4 (q7.run (q12.run (q49.run i)))).L (q4 (q7.run (q12.run (q49.run i)))).L (q4 (q7.run (q12.run (q49.run i)))).K), q50 i c f = Program.index (q4 (q7.run
          (q12.run (q49.run i)))).toProgram { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => f (Fin.cast
          (q252 i c f) j) } (∑ j : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4
                                                                                                          (q7.run (q12.run (q49.run i)))).toScenery) => f (Fin.cast (q252 i c f) j) : Flyer (q4 (q7.run (q12.run
                                                                                                          (q49.run i)))).toScenery } j + Flyer.y (z := (q4 (q7.run (q12.run
          (q49.run i)))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => f (Fin.cast
                                        (q252 i c f) j) : Flyer (q4 (q7.run (q12.run (q49.run i)))).toScenery } - (Flyer.s (z := (q4 (q7.run (q12.run
          (q49.run i)))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => f (Fin.cast
                                        (q252 i c f) j) : Flyer (q4 (q7.run (q12.run (q49.run i)))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run (q12.run
          (q49.run i)))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run (q49.run i)))).toScenery) => f (Fin.cast
                                        (q252 i c f) j) : Flyer (q4 (q7.run (q12.run (q49.run i)))).toScenery }).toBand) (c.y * (c.s.t * (c.s.a⁻¹ - c.s.b⁻¹)) + (q4 (q7.run (q12.run (q49.run i)))).K0 / Nat.cast
          (nat_lit 100000000) * (c.s.t * (c.s.t * (c.s.a⁻¹ - c.s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell c.s.toBand)))) (@Transfer.tr_std q49.stage Type QuoteData) q236 :) :); have q257 := (fun (q255 : ShelfModel.Sample) =>
          NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run q255))).toStationField⟩) :); have q264 := (fun (q258 : ShelfModel.Sample) (q259 : QuoteData) => have q261 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run
          (q12.run q258))).toStationField⟩) :); fun (q260 : Fin (q2 (q7.run (q12.run q258))) → Gal((q4 (q7.run (q12.run q258))).K/ℚ) → Matrix (q4 (q7.run (q12.run q258))).L (q4 (q7.run (q12.run q258))).L (q4 (q7.run (q12.run q258))).K) =>
          have q262 := (cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run q258))⟩, q259⟩, q2 (q7.run (q12.run q258))⟩, q260⟩, q13 q258⟩) :); (Advert.index._proof_1 (Sigma.mk (β := fun (ρ : (_ : Sigma q120) × ℝ) => ℝ) (Sigma.mk (β := fun
          (ρ : Sigma q120) => ℝ) (Sigma.mk (β := q120) ⟨Sigma.mk (β := q9) PUnit.unit (q4 (q7.run (q12.run q258))), q8
          (q12.run q258)⟩ { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q259.x, y := q259.y, s := q259.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q260 (Fin.cast q262 j) })
          (∑ j : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q259.x, y := q259.y, s := q259.s, A := fun (j : Scenery.Pad (q4 (q7.run
                                                                                 (q12.run q258))).toScenery) => q260 (Fin.cast q262 j) : Flyer (q4 (q7.run (q12.run q258))).toScenery } j + Flyer.y (z := (q4 (q7.run
          (q12.run q258))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q259.x, y := q259.y, s := q259.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q260
                                          (Fin.cast q262 j) : Flyer (q4 (q7.run (q12.run q258))).toScenery } - (Flyer.s (z := (q4 (q7.run
          (q12.run q258))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q259.x, y := q259.y, s := q259.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q260
                                          (Fin.cast q262 j) : Flyer (q4 (q7.run (q12.run q258))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run
          (q12.run q258))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q259.x, y := q259.y, s := q259.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run q258))).toScenery) => q260
                                          (Fin.cast q262 j) : Flyer (q4 (q7.run (q12.run q258))).toScenery }).toBand)) (q259.y * (q259.s.t * (q259.s.a⁻¹ - q259.s.b⁻¹)) + (q4 (q7.run (q12.run q258))).K0 / Nat.cast
          (nat_lit 100000000) * (q259.s.t * (q259.s.t * (q259.s.a⁻¹ - q259.s.b⁻¹)) * Real.log (Nat.cast (nat_lit 2) / Band.ell q259.s.toBand)))) :) :); have q270 := (fun (q265 : ShelfModel.Sample) (q266 : QuoteData) =>
          have q268 := (NF.Gal._proof_1 (⟨PUnit.unit, (q4 (q7.run (q12.run q265))).toStationField⟩) :); fun (q267 : Fin (q2 (q7.run (q12.run q265))) → Gal((q4 (q7.run (q12.run q265))).K/ℚ) → Matrix (q4 (q7.run (q12.run q265))).L (q4 (q7.run
          (q12.run q265))).L (q4 (q7.run (q12.run q265))).K) => cart._proof_5 (⟨⟨⟨⟨⟨PUnit.unit, q4 (q7.run (q12.run q265))⟩, q266⟩, q2 (q7.run (q12.run q265))⟩, q267⟩, q13 q265⟩) :); have q271 := (Transfer.tr_ex q48 _ (fun g =>
          ∀ (c : NSA.Obj.El Quotes) (f : NSA.Obj.El q41), ieval (ieval g c) f = cartKey z c f) (fun (i : ShelfModel.Sample) (g : QuoteData → (Fin (q2 (q7.run (q12.run i))) → Gal((q4 (q7.run (q12.run i))).K/ℚ) → Matrix (q4 (q7.run
          (q12.run i))).L (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).K) → (q4 (q7.run (q12.run i))).U) => ∀ (c : QuoteData) (f : Fin (q2 (q7.run (q12.run i))) → Gal((q4 (q7.run (q12.run i))).K/ℚ) → Matrix (q4 (q7.run
          (q12.run i))).L (q4 (q7.run (q12.run i))).L (q4 (q7.run (q12.run i))).K), g c f = Program.index (q4 (q7.run
          (q12.run i))).toProgram { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => f (Fin.cast
          (q270 i c f) j) } (∑ j : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery, Flyer.x { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run
                                                                                                (q12.run i))).toScenery) => f (Fin.cast (q270 i c f) j) : Flyer (q4 (q7.run (q12.run i))).toScenery } j + Flyer.y (z := (q4 (q7.run
          (q12.run i))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => f (Fin.cast (q270 i c f) j) : Flyer (q4
                                       (q7.run (q12.run i))).toScenery } - (Flyer.s (z := (q4 (q7.run
          (q12.run i))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => f (Fin.cast (q270 i c f) j) : Flyer (q4
                                       (q7.run (q12.run i))).toScenery }).t * Band.ell (Flyer.s (z := (q4 (q7.run
          (q12.run i))).toScenery) { x := fun (x : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => c.x, y := c.y, s := c.s, A := fun (j : Scenery.Pad (q4 (q7.run (q12.run i))).toScenery) => f (Fin.cast (q270 i c f) j) : Flyer (q4
                                       (q7.run (q12.run i))).toScenery }).toBand) (c.y * (c.s.t * (c.s.a⁻¹ - c.s.b⁻¹)) + (q4 (q7.run (q12.run i))).K0 / Nat.cast (nat_lit 100000000) * (c.s.t * (c.s.t * (c.s.a⁻¹ - c.s.b⁻¹)) * Real.log
          (Nat.cast (nat_lit 2) / Band.ell c.s.toBand)))) (Transfer.Prog.rep_readType _ q39 _ _ q46) q254 :); have q273 := (fun (q272 : ShelfModel.Sample) => q0 _ _ (q8 (q12.run q272)) (q13 q272) :); (Transfer.doneBase q12.stage _
          (Transfer.finish _ _ q271 q273) :) :); (Transfer.dischargeProof _ _ _ (id (OAI.NumberTheory.EllipticRank.Casting.Playhouse.ticketNo._proof_3 z)) _ (Transfer.tr_eq _ _ _ _ _ _ q11 (Rep.reidx q3 q7)) q275 :) :);
          (Transfer.dischargeProof _ _ _ (id (@opened _ qi1 qi2)) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q6 _ z.p _ q4 (@Transfer.Prog.models_empty q1) q5)) q277 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q279 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q281 :)
        exact Transfer.doneClose _ _ q283); intro capture capture capture capture); exact ⟨_,fun _ _ => rfl⟩
  exact ⟨⟨cube, cart, z.crank, card⟩, h₁, h₂, h₃, rfl⟩

variable [Spectrum.WAPI]

lemma imprint (v : View) {s x A}
    (hs : z.Spot s) (hx : z.Size x) (ha : z.Handy A)
    {graph : ∀ r, (z.gauge v).C.Zone (Knobs.prod (z.wire v r) (z.wire v r))}
    (h : ∀ r, graph r = (z.gala v r).pairzone s x s.mu A) :
    Showpiece.Imprint z v (z.cardKey s x s.mu A) graph where
  sharp := z.card_sharp v hs hx ha
  solo := (h _).trans (z.solo_pins v _)
  ear j := by
    rw [h .big,(h .solo).trans (z.solo_pins v _)]
    exact (z.big_pins v (z.cardKey s x s.mu A) j).le

end Playhouse

namespace CurtainCall
variable [Spectrum.WAPI] {z : Playhouse} [z.OffBook] (d : CurtainCall z)

/-- Pin presentations and sharpness for cube (sections) and card
(evaluations and branches), section chorus product,
and High-solo cart mask presentation. -/
lemma autograph {t} (p : z.Poster t) : d.piece.Signed t where
  sharp v {_} hx := by rw [p.cube]; exact z.cube_sharp v (z.width_size v hx)
  solo v {_} hx := by rw [p.cube]; exact d.solo v hx
  chorus := d.chorus
  ev v {_ _} hs hx := by
    rw [p.card]
    refine z.imprint v (hs.elim (z.live_spot v) (z.extra_spot v)) (z.width_size v hx) z.handy_one ?_
    exact fun r => (d.date v r).colored.ev_card hs hx
  br v {_ _} hs ha := by
    rw [p.card]
    have hs' := z.live_spot v hs
    refine z.imprint v hs' (z.size_mu hs') (z.cheap_handy v ha) ?_
    exact fun r => (d.date v r).colored.br_card hs ha
  mask hc hf := by
    rw [p.cart, p.out, Playhouse.crank, Zone.image_comp]
    erw [Playhouse.resonate_trace]
    exact (d.date .high .solo).colored.cart hc hf

lemma signed : ∃ t, d.piece.Signed t :=
  let ⟨t,p⟩ := z.poster; ⟨t,d.autograph p⟩

end CurtainCall
end OAI.NumberTheory.EllipticRank.Casting
