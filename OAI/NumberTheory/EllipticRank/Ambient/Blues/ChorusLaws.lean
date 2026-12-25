-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Intermission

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
  Program.script Scenery.theater
namespace Run
variable (z : Run)
local instance : HFinite z.high.L := z.toPlayhouse.fin

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

lemma res_ev (hs : z.Lamp s) (le : t ≤ s) (hx : z.cfg.Strip x) :
    (z.res s t).comp (z.ev s x) = z.ev t x := by
  have ht := hs.mono le
  ext p
  rw [Hom.comp_apply]
  apply z.marked_ext ht
  filter_upwards [z.ev_mark hs hx p,z.ev_mark ht hx p,z.res_mark hs le (z.ev s x p)]
    with b h k e
  rw [e,k]
  exact b.echo_mono le h

lemma res_br (hs : z.Lamp s) (le : t ≤ s) (ha : z.Handy A) :
    (z.res s t).comp (z.br s A) = (z.br t A).comp (z.res s t) := by
  have ht := hs.mono le
  ext p
  rw [Hom.comp_apply,Hom.comp_apply]
  apply z.marked_ext ht
  filter_upwards [z.br_mark hs ha p,z.br_mark ht ha (z.res s t p),
      z.res_mark hs le (z.br s A p),z.res_mark hs le p] with b h k e l
  rw [e,k,l]
  exact b.echo_tint_mono le h

lemma br_one (hs : z.Lamp s) : z.br s 1 = Hom.id _ :=
  z.ev_self hs

lemma br_add {B} (hs : z.Lamp s)
    (ha : z.Handy A) (hb : z.Handy B) (hc : z.Handy (A+B)) :
    z.br s (A+B) = z.br s A + z.br s B := by
  ext p
  rw [Hom.add_apply]
  apply z.marked_ext hs
  filter_upwards [z.br_mark hs ha p,z.br_mark hs hb p,z.br_mark hs hc p,
    z.mark_add s (z.br s A p) (z.br s B p) hs.mu] with b h k e l
  rw [l,e,h,k,b.tint_add]

lemma br_mul {B} (hs : z.Lamp s)
    (ha : z.Handy A) (hb : z.Handy B) (hc : z.Handy (A*B)) :
    z.br s (A*B) = (z.br s A).comp (z.br s B) := by
  ext p
  rw [Hom.comp_apply]
  apply z.marked_ext hs
  filter_upwards [z.br_mark hs ha (z.br s B p),z.br_mark hs hb p,z.br_mark hs hc p]
    with b h k e
  rw [e,h,k,b.tint_mul]

/-- If full, use inverse on `Dye` (where all coefficients act) to check injectivity. -/
lemma br_full (hs : z.Lamp s) (ha : z.Handy A) (full : ∀ σ, z.cfg.Full (A σ)) :
    (z.br s A).Bijective := by
  obtain ⟨B,e⟩ : ∃ B : z.Col, B*A = 1 := by
    (suffices q0 : ∀ (P : Production), ∀ (capture : Finite P.L), ∀ {x13 : (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
                                                                      ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K}, (∀ (σ : @AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
       ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))), @Function.Injective (P.L → P.K) (P.L → P.K) (@Matrix.mulVec P.L P.L P.K _ (@Fintype.ofFinite P.L (NF.Full._proof_1
       ⟨⟨⟨⟨PUnit.unit, P.L⟩, P.toStationField⟩, capture⟩, x13 σ⟩)) (x13 σ))) → ∀ (x15 : Finite P.L), @Exists ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) (fun (B : (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) => @Eq ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) (@HMul.hMul ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) (@instHMul ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) (@Pi.instMul (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) (fun a => Matrix P.L P.L P.K) (fun (i : @AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
       ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid P.L P.K (@Fintype.ofFinite P.L (@NF.instMulElArrMatOfHFinite._proof_1
       (@Sigma.mk ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
       ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
       (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ P.K P.K _ _ _
       (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)))) P.L) P.toStationField) x15) B) x13))) _ _))) B x13)
       (@OfNat.ofNat ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K)
       (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
       ⟨PUnit.unit, P.toStationField⟩))) → Matrix P.L P.L P.K) (@Pi.instOne (@AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1
       ⟨PUnit.unit, P.toStationField⟩))) (fun a => Matrix P.L P.L P.K) (fun (i : @AlgEquiv ℚ P.K P.K _ _ _ (@DivisionRing.toRatAlgebra P.K _ (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩)) (@DivisionRing.toRatAlgebra P.K _
       (NF.Gal._proof_1 ⟨PUnit.unit, P.toStationField⟩))) => @Matrix.one P.L P.K (fun a b => Classical.propDecidable (a = b)) _ _))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := z.toPlayhouse
        let q5 := q4.p
        let q10 := fixed Scenery
        let q11 := sceneOf q5
        let q14 := GermKit.U.standard Type
        let q15 := (cfg z).L
        let q22 := fixed StationField
        let q23 := (Playhouse.high q4).k
        let q26 := NF.Gal q23
        let q28 := (Playhouse.high q4).L
        let q34 := Params.mat (Playhouse.high q4)
        let q55 := (cfg z).k
        have q68 := Params.Full._proof_1 (cfg z)
        let q111 := Arr q26 (NF.mat q23 q28 q28)
        have q117 := instHFiniteLHigh z
        have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q5 q2) => have q130 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q5 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
          (sceneOf._proof_1 q5) _ q8 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2 (q6.run i)).toScenery) (@Transfer.Prog.models_empty q6.stage) q9 :); have q13 := (Transfer.Prog.rep_readType _
          (fun ρ => ρ.2.L) _ _ q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q15 _ (fun i => (q2 (q6.run i)).L) (@Transfer.Prog.models_empty q6.stage) q13 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          Finite ρ.2) _ _ q16 :); have q128 := (fun (q18 : Reidx q6.stage) (q19 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run (q18.run i))).L) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2
          (q6.run (q18.run i))).toScenery) (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q18.stage)
          (@Rep.reidx _ _ _ _ _ (Rep.reidx q3 q6) q18))) :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q20 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q6.run
          (q18.run i))).toStationField) (@Transfer.Prog.models_empty q18.stage) q21 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q24 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q26 _
          (fun i => Gal((q2 (q6.run (q18.run i))).K/ℚ)) (@Transfer.Prog.models_empty q18.stage) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run i))).L)
          (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q20) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q20 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _
          (fun i => (q2 (q6.run (q18.run i))).L) q29 q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q6.run (q18.run i))).toStationField) q31 q21 :);
          have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q32 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q34 _ (fun i => Matrix (q2 (q6.run (q18.run i))).L (q2 (q6.run
          (q18.run i))).L (q2 (q6.run (q18.run i))).K) q27 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q35 :); have q126 := (fun (q37 : Reidx q18.stage) (q38 : (i : ShelfModel.Sample) → Gal((q2 (q6.run
          (q18.run (q37.run i)))).K/ℚ) → Matrix (q2 (q6.run (q18.run (q37.run i)))).L (q2 (q6.run (q18.run (q37.run i)))).L (q2 (q6.run (q18.run (q37.run i)))).K) (q39 : Rep q37.stage A q38) => have q40 := (Transfer.Prog.models_push _
          (fun ρ => Production) (fixed Production) _ q5 _ (fun i => q2 (q6.run (q18.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q18) q37) :);
          have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2 (q6.run (q18.run (q37.run i)))).toScenery)
          (@Transfer.Prog.models_empty q37.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q6.run
          (q18.run (q37.run i)))).toStationField) (@Transfer.Prog.models_empty q37.stage) q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q44 :); have q71 := (fun (q46 : NSA.Obj.El q26) (q47 : Reidx q37.stage)
          (q48 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q18.run (q37.run (q47.run i))))).K/ℚ)) (q49 : Rep q47.stage q46 q48) => have q51 := (fun (q50 : ShelfModel.Sample) => q19 (q37.run (q47.run q50)) :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2 (q6.run (q18.run (q37.run (q47.run i))))).toScenery) (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10
          (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q18) q37) q47))) :);
          have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q15 _ (fun i => (q2 (q6.run (q18.run (q37.run (q47.run i))))).L)
          (@Transfer.Prog.models_empty q47.stage) q53 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q55 _ (fun i => (q2 (q6.run (q18.run (q37.run (q47.run i))))).toStationField) q54
          (@Transfer.Prog.rep_read _ _ _ _ _ q22 (snapshot._proof_1 q11) _ q52) :); have q57 := (@Transfer.Prog.models_assumeProof q47.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
          ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q15) q55) (Params.Full._proof_1 (cfg z)) (fun i => ⟨⟨PUnit.unit, (q2 (q6.run (q18.run (q37.run
          (q47.run i))))).L⟩, (q2 (q6.run (q18.run (q37.run (q47.run i))))).toStationField⟩) q51 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q26 _ (fun i => Gal((q2 (q6.run (q18.run (q37.run (q47.run i))))).K/ℚ))
          (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q22 _ q23 _ _ (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q22
          (snapshot._proof_1 q11) _ q52))) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run (q37.run (q47.run i))))).L) (@Transfer.Prog.models_empty q47.stage) q53 :);
          have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run (q37.run (q47.run i))))).L) q59 q53 :); have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q52 :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q6.run (q18.run (q37.run (q47.run i))))).toStationField) q60 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q34 _ (fun i => Matrix (q2 (q6.run (q18.run (q37.run (q47.run i))))).L (q2 (q6.run (q18.run (q37.run (q47.run i))))).L (q2
          (q6.run (q18.run (q37.run (q47.run i))))).K) q58 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q26 q34) _ A _ (fun i => q38 (q47.run i)) q64 (@Rep.reidx _ _ _ A q38 q39 q47) :);
          have q66 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q26 _ q46 _ q48 q65 q49 :); have q67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q26 q34 A q46) _ q66 :); have q69 := (@Transfer.Prog.models_push q47.stage
          ({ ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (NF.mat q55 q15 q15) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Finite ρ.1.2)
          (HFinite q15) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q22 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q15) q55) q68) (ieval A q46) (fun i => ⟨⟨⟨PUnit.unit, (q2 (q6.run
          (q18.run (q37.run (q47.run i))))).L⟩, (q2 (q6.run (q18.run (q37.run (q47.run i))))).toStationField⟩, q19 (q37.run (q47.run i))⟩) (fun i => q38 (q47.run i) (q48 i)) q57 q67 :); (Transfer.Prog.tr_readProp _ (fun
          (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × StationField // Finite ρ.1.2 }) × Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) => @Function.Injective (ρ.1.1.1.2 → ρ.1.1.2.K) (ρ.1.1.1.2 → ρ.1.1.2.K)
          (@Matrix.mulVec ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K _ (@Fintype.ofFinite ρ.1.1.1.2 (NF.Full._proof_1 ρ)) ρ.2)) _ _ q69 :) :); have q72 := (@Transfer.tr_all q37.stage q26 (fun i => Gal((q2 (q6.run (q18.run (q37.run i)))).K/ℚ)) (fun σ =>
          Params.Full (cfg z) (ieval A σ)) (fun i σ => Function.Injective (Matrix.mulVec (q38 i σ))) q45 q71 :); have q125 := (fun (q73 : Reidx q37.stage) (q74 : ∀ (i : ShelfModel.Sample) (σ : Gal((q2 (q6.run (q18.run (q37.run
          (q73.run i))))).K/ℚ)), Function.Injective (Matrix.mulVec (q38 (q73.run i) σ))) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run i))))).toScenery)
          (@Transfer.Prog.models_empty q73.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q10 (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q73.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx
          (Rep.reidx (Rep.reidx q3 q6) q18) q37) q73))) :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run (q37.run
          (q73.run i))))).L) (@Transfer.Prog.models_empty q73.stage) q76 :); have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q77 :); have q123 := (fun (q79 : Reidx q73.stage) (q80 : ∀ (i : ShelfModel.Sample), Finite (q2
          (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L) => have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty q79.stage)
          (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q18) q37) q73) q79)) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run
          (q79.run i)))))).toScenery) (@Transfer.Prog.models_empty q79.stage) q81 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q22 _ q23 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).toStationField) (@Transfer.Prog.models_empty q79.stage) q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gal(ρ.2.K/ℚ)) _ _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q26 _ (fun i => Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ)) (@Transfer.Prog.models_empty q79.stage) q85 :);
          have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q82) :);
          have q88 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q82 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L) q87 q88 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).toStationField) q89 q83 :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q34 _ (fun i => Matrix (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run
          (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K) q86 q91 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q92 :); have q116 := (fun (q94 : NSA.Obj.El (Playhouse.Col q4))
          (q95 : Reidx q79.stage) (q96 : (i : ShelfModel.Sample) → Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).K/ℚ) → Matrix (q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).L (q2 (q6.run (q18.run
          (q37.run (q73.run (q79.run (q95.run i))))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).K) (q97 : Rep q95.stage q94 q96) => have q98 := (@NF.instMulElArrMatOfHFinite._proof_2 q23 q26 _
          (instHFiniteLHigh z) q94 A :); have q100 := (fun (q99 : ShelfModel.Sample) => q80 (q95.run q99) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q5 _ (fun i => q2 (q6.run (q18.run (q37.run
          (q73.run (q79.run (q95.run i))))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q18) q37) q73) q79) q95) :);
          have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q5) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Scenery) q10 _ q11 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run
          (q95.run i))))))).toScenery) (@Transfer.Prog.models_empty q95.stage) q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q11) _ q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q22 _ q23 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).toStationField) (@Transfer.Prog.models_empty q95.stage) q104 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Gal(ρ.2.K/ℚ)) _ _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q26 _ (fun i => Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).K/ℚ))
          (@Transfer.Prog.models_empty q95.stage) q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q14 _ q28 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).L) q107
          (@Transfer.Prog.rep_readType _ _ _ _ _ q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => StationField) q22 _ q23 _ (fun i => (q2 (q6.run (q18.run (q37.run (q73.run (q79.run
          (q95.run i))))))).toStationField) q108 q104 :); have q110 := (@Transfer.Prog.models_assumeProof q95.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q22 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q14 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q14 Transfer.Prog.empty q26) q28) q23)
          (instHFiniteLHigh z) (fun i => ⟨⟨⟨PUnit.unit, Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).K/ℚ)⟩, (q2 (q6.run (q18.run (q37.run (q73.run (q79.run (q95.run i))))))).L⟩, (q2 (q6.run (q18.run (q37.run
          (q73.run (q79.run (q95.run i))))))).toStationField⟩) q100 q109 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q111 _ q94 _ q96 q110 q97 :);
          have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q111 _ A _ (fun i => q38 (q73.run (q79.run (q95.run i)))) q112 (@Rep.reidx _ _ _ A _ (@Rep.reidx _ _ _ A _
          (@Rep.reidx _ _ _ A q38 q39 q73) q79) q95) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instOneElArrMat._proof_1 q23 q26 q28) _ q109 :); (Transfer.tr_eq _ _ _ _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q113) q114 :) :); have q118 := (@Transfer.tr_ex q79.stage (Playhouse.Col q4) (fun i => Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ) → Matrix (q2 (q6.run (q18.run (q37.run
          (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K) (fun B => B * A = 1) (fun (i : ShelfModel.Sample) => fun (B : Gal((q2 (q6.run
          (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ) → Matrix (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run
          (q79.run i)))))).K) => @Eq (Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ) → Matrix (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run
          (q18.run (q37.run (q73.run (q79.run i)))))).K) (B * q38 (q73.run (q79.run i))) (@OfNat.ofNat (Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ) → Matrix (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2
          (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K) (nat_lit 1) (@One.toOfNat1 (Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ) → Matrix (q2 (q6.run
          (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K) (@Pi.instOne (Gal((q2 (q6.run (q18.run (q37.run (q73.run
          (q79.run i)))))).K/ℚ)) (fun a => Matrix (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L (q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K) (fun
          (x87 : Gal((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K/ℚ)) => @Matrix.one ((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).L) ((q2 (q6.run (q18.run (q37.run (q73.run (q79.run i)))))).K) (fun a b =>
          Classical.propDecidable (a = b)) _ _))))) q93 q116 :); have q121 := (fun (q119 : ShelfModel.Sample) => q0 _ (q19 (q37.run (q73.run (q79.run q119)))) (q74 (q79.run q119)) (q80 q119) :); (Transfer.doneBase q79.stage _
          (Transfer.finish _ _ q118 q121) :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteLHigh z)) _ (Transfer.tr_fact (IsHFinite q28) _ q78) q123 :) :); (Transfer.dischargeProof _ _ _ full _ q72 q125 :) :); (Transfer.discharge _ _
          (Playhouse.Col q4) _ _ q36 q126 :) :); (Transfer.dischargeProof _ _ _ (id (Params.Full._proof_1 (cfg z))) _ (Transfer.tr_fact (IsHFinite q15) _ q17) q128 :) :); (Transfer.dischargeProof _ _ _ rfl _
          (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q132 :)
        exact Transfer.doneClose _ _ q134); clear A br_full ha full; intro P capture A full capture)
    classical
    let : Fintype P.L := Fintype.ofFinite _
    have u (σ) : IsUnit (A σ) := Matrix.mulVec_injective_iff_isUnit.mp (full σ)
    exact ⟨fun σ => ↑((u σ).unit⁻¹),funext fun σ => (u σ).unit.inv_mul⟩
  refine Hom.Injective.bijective (Hom.injective_iff_top.mpr ?_) le_rfl
  intro p q h
  apply z.marked_ext hs
  filter_upwards [z.br_mark hs ha p,z.br_mark hs ha q] with b k l
  rw [h] at k
  have eq := congrArg (b.tint s B) (k.symm.trans l)
  rwa [←b.tint_mul,←b.tint_mul,e,b.tint_one,b.tint_one] at eq
