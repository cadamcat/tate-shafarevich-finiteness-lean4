-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Tail
public import OAI.NumberTheory.RankCircuits.Rectangle.TensorLift
public import OAI.NumberTheory.RankCircuits.HX.Iso

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

set_option synthInstance.maxSize 4096

open Classical

/-- Divisibility against arbitrary units specializing to 1. -/
def UniversalOrder {L J : Type} [Finite L] (A B : Matrix L L ℤ) (label : L → J)
    (k : L → ℤ) (h : ℕ) : Prop :=
  letI := Fintype.ofFinite L
  ∀ (R : Type) [CommRing R] (I : Ideal R) (ξ : J → Rˣ), (∀ j, (ξ j - 1 : R) ∈ I) →
    ∀ i j, (A.map (Int.castRingHom R) *
      Matrix.diagonal (fun l => ((ξ (label l) ^ k l : Rˣ) : R)) *
      B.map (Int.castRingHom R)) i j ∈ I ^ h

def TensorUnit {K : Type} [Field K] [NumberField K] (p : Nat.Primes) (f : Gal(K/ℚ) → K) : Prop :=
  TensorLift p f ∧ ∀ σ (v : FinEmb K p), ‖v (f σ)‖ = 1

namespace NF

def TensorUnit (k : NF) (p : HPrime) (f : k.Gal ⟶ᵢ k.K) := Transfer.Prog.readProp ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × (Gal((delta% (delta% ρ.1).2).K/ℚ) → (delta% (delta% ρ.1).2).K)) (fun ρ => Square.TensorUnit
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Gal((delta% (delta% ρ.1).2).K/ℚ) → (delta% (delta% ρ.1).2).K) (Arr (Gal k) (K k)) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty k) p) f)

end NF

namespace Params
variable (z : Params)

def intSquare : NSA.Obj := Transfer.Prog.readType ((_ : PUnit.{1}) × Type) (fun ρ => Matrix (delta% ρ.2) (delta% ρ.2) ℤ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% z.toSettings.12))

def fromInt (A : z.intSquare) : z.mat :=
  Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) ℤ) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2).K) (fun ρ => Matrix.map (delta% ρ.2) (DFunLike.coe (Int.castRingHom (delta% (delta% ρ.1).2).K))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix (delta% (delta% ρ.1).2)
    (delta% (delta% ρ.1).2) ℤ) (intSquare z) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
    (delta% z.toSettings.12)) (delta% z.toAmbient.1)) A) (mat z) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 z.L q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run i)) (q2 (q4.run i)) ℤ)
         (q6 : Rep q4.stage A q5) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
         have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q13 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) (GermKit.U.standard Type) _ z.L _ (fun i => q2 (q4.run i)) q12 (Rep.reidx q3 q4) :); have q17 := (fun (q7 : ShelfModel.Sample → StationField) (q8 : Rep q4.stage z.k q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ =>
         StationField) (fixed StationField) _ z.k _ q7 q9 q8 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) _ A _ q5 q10 q6 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ z.k _ q7 q13 q8 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q14 :); have q16 := (@Transfer.Prog.fits q4.stage
         ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.map ρ.2 (DFunLike.coe (Int.castRingHom ρ.1.2.K))) (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty z.L) z.k) A) (mat z) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q7 i⟩, q5 i⟩) q11 q15 :); (Transfer.doneBase q4.stage _ q16 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q4.stage (Type 1) StationField) q17 :) :); (Transfer.discharge _ _ (intSquare z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
         (@Transfer.Prog.models_empty q1) q3)) q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q21 :)
       exact Transfer.doneClose _ _ q23))


theorem ok_fromInt (A : z.intSquare) : z.OK (z.fromInt A) := by
  (suffices q0 : ∀ (capture : StationField) (capture_1 : Type) (A : Matrix capture_1 capture_1 ℤ), Integral (Matrix.map A (DFunLike.coe (Int.castRingHom capture.K))) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q34 := fun (q12 : ShelfModel.Stage) => have q32 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q12 z.L q13) => have q30 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Matrix (q13 (q15.run i)) (q13 (q15.run i)) ℤ)
        (q17 : Rep q15.stage A q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ z.L _ (fun i => q13 (q15.run i)) q23 (Rep.reidx q14 q15) :); have q28 := (fun (q18 : ShelfModel.Sample → StationField) (q19 : Rep q15.stage z.k q18) => have q21 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ q18 q20 q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) _ A _ q16 q21 q17 :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ q18 q24 q19 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q25 :); have q27 := (@Transfer.Prog.fits q15.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × StationField) × Matrix ρ.1.2 ρ.1.2 ℤ) (fun ρ => Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (fun ρ => Matrix.map ρ.2 (DFunLike.coe (Int.castRingHom ρ.1.2.K))) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (intSquare z) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) (fixed StationField) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty z.L) z.k) A) (mat z) (fun i => ⟨⟨⟨PUnit.unit, q13 (q15.run i)⟩, q18 i⟩, q16 i⟩) q22 q26 :); (Transfer.doneBase q15.stage _ q27 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage (Type 1) StationField) q28 :) :); (Transfer.discharge _ _ (intSquare z) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ _ _ q13
        (@Transfer.Prog.models_empty q12) q14)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 1) Type) q32 :)
      have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q43 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 z.L q4) => have q41 := (fun (q6 : Reidx q1)
        (q7 : (i : ShelfModel.Sample) → Matrix (q4 (q6.run i)) (q4 (q6.run i)) ℤ) (q8 : Rep q6.stage A q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q6.run i))
        (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q6.run i)) q9 (Rep.reidx q5 q6) :);
        have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q4 (q6.run i)) q10 (Rep.reidx q5 q6) :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q34) _
        (@Transfer.Prog.models_push _ _ _ _ _ A _ q7 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q5 q6)) (Rep.reidx q3 q6)) q8) :);
        have q36 := (@Transfer.Prog.models_push q6.stage ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 ρ.1.1.2.K) (NF.mat z.k z.L z.L) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) (fromInt z A) (fun i => ⟨⟨⟨PUnit.unit, q2 (q6.run i)⟩, q4 (q6.run i)⟩, q4 (q6.run i)⟩) (fun i => Matrix.map (q7 i) (DFunLike.coe (Int.castRingHom (q2
        (q6.run i)).K))) q11 q35 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Integral ρ.2) _ _ q36 :); have q39 := (fun (q38 : ShelfModel.Sample) => q0 (q2 (q6.run q38)) (q4 (q6.run q38)) (q7 q38) :);
        (Transfer.doneBase q6.stage _ (Transfer.finish (OK z (fromInt z A)) _ q37 q39) :) :); (Transfer.discharge _ _ (intSquare z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q4
        (@Transfer.Prog.models_empty q1) q5)) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q45 :)
      exact Transfer.doneClose _ _ q47); clear A; intro capture capture A); exact fun _ _ => isIntegral_intCast _

variable {J : NSA.Obj.{0}}

def HasOrder (A B : z.intSquare) (label : z.L ⟶ᵢ J)
    (k : z.L ⟶ᵢ fixed ℤ) (h : ℕˢ) :=
  @Transfer.Prog.readProp ((_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → ℤ)) × ℕ)
    (fun (ρ : (_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix
    (delta% (delta% (delta% (delta% ρ.1).1).1).2)
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → ℤ)) × ℕ) =>
    @UniversalOrder (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
         Finite ρ.1.2) hpb0.fst.fst.fst.fst.fst))) : ∀ (ρ : (_ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → ℤ)) × ℕ), Finite (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2)) ρ) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → ℤ)) (fun (ρ : (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × ((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → ℤ)) => ℕ) (fixed ℕ) (Transfer.Prog.push ((ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun (ρ : (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) × ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2))) => (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2) → ℤ) (Arr z.L (fixed ℤ)) (Transfer.Prog.push ((ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) (fun (ρ : (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) × Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) => (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Arr z.L J) (Transfer.Prog.push ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) × Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) => Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) ℤ) (intSquare z) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Type) × Type // Finite (delta% (delta% ρ.1).2) }) => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) ℤ) (intSquare z) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => Finite (delta% (delta% ρ.1).2)) (HFinite z.L) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% z.toSettings.12)) J) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Settings.finite z.toSettings))) A) B) label) k) h)

set_option maxHeartbeats 4000000 in
def spin (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K)
    (label : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) : z.branch :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((delta% ρ.2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → (delta% (delta% (delta% ρ.1).1).2).K)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2))) × ((delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℤ))
    (fun ρ => Gal((delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K/ℚ) → Matrix (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K) (fun ρ σ => Matrix.diagonal fun l => (delta% (delta% (delta% ρ.1).1).2) ((delta% (delta% ρ.1).2) l) σ ^ (delta% ρ.2) l) (Transfer.Prog.push
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((delta% ρ.2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → (delta% (delta% (delta% ρ.1).1).2).K)) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)))
    (fun ρ => (delta% (delta% (delta% (delta% ρ.1).1).1).2) → ℤ) (Arr z.L (fixed ℤ)) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ((delta% ρ.2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → (delta% (delta% (delta% ρ.1).1).2).K)) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2)) (Arr z.L J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
    (delta% ρ.2) → Gal((delta% (delta% (delta% ρ.1).1).2).K/ℚ) → (delta% (delta% (delta% ρ.1).1).2).K) (Arr J (Arr (NF.Gal z.k) (NF.K z.k))) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty
    (delta% z.toAmbient.1)) (delta% z.toSettings.12)) J) f) label) k) (branch z) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q13 := Arr (NF.Gal z.k) (NF.K z.k)
       let q19 := Arr J q13
       let q22 := z.L
       have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 J q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q55 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4
         (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Gal(ρ.2.K/ℚ)) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _ (fun i =>
         Gal((q4 i).K/ℚ)) (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.K) _ _ q7 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.K z.k) _
         (fun i => (q4 i).K) q9 q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i =>
         Gal((q4 i).K/ℚ) → (q4 i).K) q6 q12 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q54 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → q2 (q16.run i) → Gal((q4 (q16.run i)).K/ℚ) → (q4
         (q16.run i)).K) (q18 : Rep q16.stage f q17) => have q52 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q16.stage q22 q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20
         (@Transfer.Prog.models_empty q16.stage) q21 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q16.run i)) q23 (Rep.reidx q3 q16) :); have q25 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q51 := (fun (q26 : Reidx q16.stage) (q27 : (i : ShelfModel.Sample) → q20 (q26.run i) → q2 (q16.run (q26.run i))) (q28 : Rep q26.stage label q27) => have q29 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run i)) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx q21 q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (fixed ℤ) _ (fun i => ℤ) q29 (@Transfer.tr_std q26.stage Type ℤ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q49 := (fun (q32 : Reidx q26.stage) (q33 : (i : ShelfModel.Sample) → q20
         (q26.run (q32.run i)) → ℤ) (q34 : Rep q32.stage k q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q16.run (q26.run (q32.run i))))
         (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q26) q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q20 (q26.run (q32.run i))) q35
         (Rep.reidx (Rep.reidx q21 q26) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ J _ (fun i => q2 (q16.run (q26.run (q32.run i)))) q36 (Rep.reidx (Rep.reidx
         (Rep.reidx q3 q16) q26) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q19 _ f _ (fun i => q17 (q26.run (q32.run i))) q37 (@Rep.reidx _ q19 _ f _
         (@Rep.reidx _ q19 _ f q17 q18 q26) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q22 J) _ label _ (fun i => q27 (q32.run i)) q38 (@Rep.reidx _ _ _ label q27 q28 q32) :);
         have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ℤ) (Arr q22 (fixed ℤ)) _ k _ q33 q39 q34 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run
         (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q21 q26) q32) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q26.run (q32.run i))) q41
         (Rep.reidx (Rep.reidx q21 q26) q32) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q16.run (q26.run (q32.run i)))) q42 (Rep.reidx (Rep.reidx
         (Rep.reidx q5 q16) q26) q32) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.Gal z.k) _
         (fun i => Gal((q4 (q16.run (q26.run (q32.run i)))).K/ℚ)) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q32.stage)
         (Rep.reidx (Rep.reidx (Rep.reidx q5 q16) q26) q32))) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (mat z) _ (fun i => Matrix (q20 (q26.run (q32.run i))) (q20 (q26.run (q32.run i))) (q4
         (q16.run (q26.run (q32.run i)))).K) q45 q44 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q32.stage
         ((ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ℤ)) (fun ρ =>
         Gal(ρ.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.1.1.2.K) ((fun ρ σ => Matrix.diagonal fun l => ρ.1.1.2
         (ρ.1.2 l) σ ^ ρ.2 l : ((ρ : (ρ : (ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) × (ρ.1.1.2 → ρ.1.2)) × (ρ.1.1.1.2 → ℤ)) → Gal(ρ.1.1.1.1.1.2.K/ℚ) → Matrix ρ.1.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.1.1.1.2.K)) :)
         (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) × (ρ.1.1.2 → ρ.1.2)) (fun ρ => ρ.1.1.1.2 → ℤ) (Arr q22 (fixed ℤ)) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × (ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K)) (fun ρ => ρ.1.1.2 → ρ.1.2) (Arr q22 J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
         ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q19 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
         (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) q22) J) f) label) k) (branch z) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q16.run (q26.run (q32.run i)))⟩, q20
         (q26.run (q32.run i))⟩, q2 (q16.run (q26.run (q32.run i)))⟩, q17 (q26.run (q32.run i))⟩, q27 (q32.run i)⟩, q33 i⟩) q40 q47 :); (Transfer.doneBase q32.stage _ q48 :) :); (Transfer.discharge _ _ (Arr q22 (fixed ℤ)) _ _ q31 q49 :) :);
         (Transfer.discharge _ _ (Arr q22 J) _ _ q25 q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q52 :) :); (Transfer.discharge _ _ q19 _ _ q15 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 (Type 1) StationField) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
       exact Transfer.doneClose _ _ q59))

end Params

open HX

/-- Gauge correction on a raw trial, by inverse powers of lifted units. -/
structure Gauges (z : Plates true) : Prop where
  correct {s : Slot} {p : HPrime} {J : NSA.Obj.{0}}
      (f : J ⟶ᵢ z.k.Gal ⟶ᵢ z.k.K)
      (label : z.L ⟶ᵢ J) (k : z.L ⟶ᵢ fixed ℤ) :
    z.Live s → z.Has p → (∀ j, z.k.TensorUnit p (f j)) →
    ∃ U : (z.Y s p .sep).Aut,
      U.hom.image (z.changeY s p .canon .sep).range =
        (z.changeY s p .canon .sep).range ∧
      ∀ {A B h}, z.HasOrder A B label k h → ∀ i,
      ((z.verY s p .sep .sep (z.fromInt A)).comp
        (U.hom.comp
        ((z.brY s p .sep .sep (z.spin f label k)).comp
        (z.verY s p .sep .sep (z.fromInt B))))).image
          (z.tailY s p .sep i) ≤ z.tailY s p .sep (i+h)

  sep_surj {s t p} :
    z.Live s → z.Has p → t ≤ s → (z.resY s t p .sep).Surjective

end OAI.NumberTheory.RankCircuits.Square
