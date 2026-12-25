-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

@[reducible] def Wind := ∀ c : A.Chip, c.P.Fˣ

variable {A} {I : Type}
namespace Wind

def mul (a b : A.Wind) : A.Wind := a*b
def one : A.Wind := 1
def inv (a : A.Wind) : A.Wind := a⁻¹

/-- Scalar pen. -/
def pen (a : A.Wind) : A.Rod I I :=
  fun c => (a c : c.P.F) • LinearMap.id

lemma comm (a : A.Wind) (r : A.Rod I I) : Rod.comp (pen a) r = Rod.comp r (pen a) := by
  funext c; apply LinearMap.ext; intro x
  exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
    (r c) (a c : c.P.F) x).symm

end Wind

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def winds (p : HPrime) := Transfer.Prog.readType ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)))
  (fun ρ => Atlas.Wind ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z))

abbrev Wind (p) := (z.winds p).El
variable {z}

namespace Wind
instance : One (z.Wind p) := ⟨(Transfer.Prog.read ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) (fun ρ => Atlas.Wind ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Atlas.Wind.one) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
  (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) (winds z p) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   rename_i qi1
                                   have q33 := fun (q1 : ShelfModel.Stage) => have q31 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                     (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q29 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q27 := (fun (q6 : ShelfModel.Sample → ℕ)
                                     (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q25 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :);
                                     have q24 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) =>
                                     have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
                                     have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                     (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :);
                                     have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                                     (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q23 := (@Transfer.Prog.fits q14.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                     (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind.one) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                     (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                     ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                     StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (winds z p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, q4 (q14.run i)⟩, q6 (q14.run i)⟩, q8
                                     (q14.run i)⟩, q15 i⟩) q21 q22 :); (Transfer.doneBase q14.stage _ q23 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q24 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                     (@Transfer.tr_std q1 Type ℝ) q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q29 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q31 :)
                                   exact Transfer.doneClose _ _ q33)))⟩
set_option maxHeartbeats 4000000 in
instance : Mul (z.Wind p) := ⟨fun a b => Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Wind ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × Atlas.Wind ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.Wind
  ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2))) (fun ρ => Atlas.Wind.mul (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Wind ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Atlas.Wind ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (winds z p) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Wind ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (winds z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ =>
  ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p)
  (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) a) b) (winds z p) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1
                                              have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q51 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q49 := (fun
                                                (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q47 := (fun (q8 : ShelfModel.Sample → ℝ)
                                                (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q46 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8
                                                (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                                (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :);
                                                have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                                (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q45 := (fun (q23 : Reidx q14.stage)
                                                (q24 : (i : ShelfModel.Sample) → Atlas.Wind (q15 (q23.run i) (q4 (q14.run (q23.run i))))) (q25 : Rep q23.stage a q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q14) q23) :); have q27 := (Transfer.Prog.models_push _
                                                (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q14) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                                (fun i => q6 (q14.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q28
                                                (Rep.reidx (Rep.reidx q9 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15
                                                (q23.run i)) q29 (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q30 :); have q44 := (fun (q32 : Reidx q23.stage)
                                                (q33 : (i : ShelfModel.Sample) → Atlas.Wind (q15 (q23.run (q32.run i)) (q4 (q14.run (q23.run (q32.run i)))))) (q34 : Rep q32.stage b q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                                                StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q23) q32) :);
                                                have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run (q32.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q23) q32) :);
                                                have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q23.run (q32.run i)))) q36 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q23) q32) :);
                                                have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run (q32.run i)))) q37 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q23) q32) :);
                                                have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q23.run (q32.run i))) q38 (@Rep.reidx _ _ _ _ _
                                                (@Rep.reidx _ _ _ _ q15 q16 q23) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) _ a _ (fun i => q24 (q32.run i)) q39
                                                (@Rep.reidx _ _ _ a q24 q25 q32) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) _ b _ q33 q40 q34 :);
                                                have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q39 :); have q43 := (@Transfer.Prog.fits q32.stage
                                                ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind
                                                (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                                                ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind
                                                (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
                                                Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
                                                (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes)
                                                (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) a) b) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q23.run (q32.run i)))⟩, q4 (q14.run (q23.run
                                                (q32.run i)))⟩, q6 (q14.run (q23.run (q32.run i)))⟩, q8 (q14.run (q23.run (q32.run i)))⟩, q15 (q23.run (q32.run i))⟩, q24 (q32.run i)⟩, q33 i⟩) q41 q42 :);
                                                (Transfer.doneBase q32.stage _ q43 :) :); (Transfer.discharge _ _ (winds z p) _ _ q31 q44 :) :); (Transfer.discharge _ _ (winds z p) _ _ q22 q45 :) :); (Transfer.discharge _ _
                                                (atlases z) _ _ q13 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q49 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q53 :)
                                              exact Transfer.doneClose _ _ q55))⟩
instance : Inv (z.Wind p) := ⟨fun a => Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × Atlas.Wind ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Atlas.Wind ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.Wind.inv (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Wind
  ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (winds z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) a) (winds z p) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q44 := fun (q1 : ShelfModel.Stage) => have q42 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q40 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q38 := (fun (q6 : ShelfModel.Sample → ℕ)
                                              (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q36 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q35 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8
                                              (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                              (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :);
                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                              (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                              (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q34 := (fun (q23 : Reidx q14.stage)
                                              (q24 : (i : ShelfModel.Sample) → Atlas.Wind (q15 (q23.run i) (q4 (q14.run (q23.run i))))) (q25 : Rep q23.stage a q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q14) q23) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
                                              (q14.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q28 (Rep.reidx
                                              (Rep.reidx q9 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q23.run i)) q29
                                              (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) _ a _ q24 q30 q25 :); have q32 := (Transfer.Prog.rep_readType _
                                              (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q30 :); have q33 := (@Transfer.Prog.fits q23.stage
                                              ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind
                                              (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Wind.inv ρ.2) (Transfer.Prog.push
                                              ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p)
                                              (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                              ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                              (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                              (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) a) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q23.run i))⟩, q4 (q14.run (q23.run i))⟩, q6 (q14.run
                                              (q23.run i))⟩, q8 (q14.run (q23.run i))⟩, q15 (q23.run i)⟩, q24 i⟩) q31 q32 :); (Transfer.doneBase q23.stage _ q33 :) :); (Transfer.discharge _ _ (winds z p) _ _ q22 q34 :) :);
                                              (Transfer.discharge _ _ (atlases z) _ _ q13 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 Type ℕ) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q40 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q42 :)
                                            exact Transfer.doneClose _ _ q44))⟩

instance : CommGroup (z.Wind p) where
  mul_one := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a : Atlas.Wind
                   (capture_3 p)), Atlas.Wind.mul a Atlas.Wind.one = a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q10 := fixed ℝ
                    let q18 := atlases z
                    let q19 := maps z
                    let q30 := winds z p
                    have q128 := fun (q96 : ShelfModel.Stage) => have q126 := (fun (q97 : ShelfModel.Sample → StationField) (q98 : Rep q96 z.k q97) => have q105 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                      (fixed StationField) _ z.k _ q97 (@Transfer.Prog.models_empty q96) q98 :); have q124 := (fun (q99 : ShelfModel.Sample → Nat.Primes) (q100 : Rep q96 p q99) => have q122 := (fun (q101 : ShelfModel.Sample → ℕ)
                      (q102 : Rep q96 z.n q101) => have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q101 q105 q102 :); have q120 := (fun (q103 : ShelfModel.Sample → ℝ) (q104 : Rep q96 z.bar q103) =>
                      have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q103 q106 q104 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q107 :); have q119 := (fun
                      (q109 : Reidx q96) (q110 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q97 (q109.run i)) p (q101 (q109.run i)) (q103 (q109.run i))) (q111 : Rep q109.stage q19 q110) => have q112 := (Transfer.Prog.models_push _
                      (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q97 (q109.run i)) (@Transfer.Prog.models_empty q109.stage) (Rep.reidx q98 q109) :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
                      Nat.Primes) hPrimes _ p _ (fun i => q99 (q109.run i)) q112 (Rep.reidx q100 q109) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q101 (q109.run i)) q113 (Rep.reidx q102 q109) :);
                      have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q103 (q109.run i)) q114 (Rep.reidx q104 q109) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q110 q115 q111 :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q116 :); have q118 := (@Transfer.Prog.fits q109.stage
                      ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind.one) (Transfer.Prog.push
                      ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                      (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q30 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q97 (q109.run i)⟩, q99 (q109.run i)⟩, q101 (q109.run i)⟩, q103
                      (q109.run i)⟩, q110 i⟩) q116 q117 :); (Transfer.doneBase q109.stage _ q118 :) :); (Transfer.discharge _ _ q18 _ _ q108 q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 Type ℝ) q120 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 Type ℕ) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 Type Nat.Primes) q124 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q96 (Type 1) StationField) q126 :)
                    have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                      (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q143 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q141 := (fun (q6 : ShelfModel.Sample → ℕ)
                      (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q139 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                      have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q138 := (fun
                      (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                      StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                      q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                      ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :);
                      have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q132 := (fun (q26 : Wind z p) (q27 : Reidx q15.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Wind (q16 (q27.run i) (q4
                      (q15.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q89 := (fun (q31 : ShelfModel.Stage) => have q87 := (fun (q32 : ShelfModel.Sample → StationField) (q33 : Rep q31 z.k q32) =>
                      have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q85 := (fun (q34 : ShelfModel.Sample → Nat.Primes)
                      (q35 : Rep q31 p q34) => have q83 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 z.n q36) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q36 q40 q37 :); have q81 := (fun
                      (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q31 z.bar q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q38 q41 q39 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q42 :); have q80 := (fun (q44 : Reidx q31) (q45 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q32 (q44.run i)) p (q36 (q44.run i)) (q38 (q44.run i)))
                      (q46 : Rep q44.stage q19 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q33 q44) :);
                      have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run i)) q47 (Rep.reidx q35 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36
                      (q44.run i)) q48 (Rep.reidx q37 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run i)) q49 (Rep.reidx q39 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q45 q50 q46 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q79 := (fun (q53 : Reidx q44.stage)
                      (q54 : (i : ShelfModel.Sample) → Atlas.Wind (q45 (q53.run i) (q34 (q44.run (q53.run i))))) (q55 : Rep q53.stage q26 q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
                      (fun i => q32 (q44.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q33 q44) q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run
                      (q53.run i))) q56 (Rep.reidx (Rep.reidx q35 q44) q53) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run (q53.run i))) q57 (Rep.reidx (Rep.reidx q37 q44) q53) :);
                      have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run i))) q58 (Rep.reidx (Rep.reidx q39 q44) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q45 (q53.run i)) q59 (@Rep.reidx _ q18 _ q19 q45 q46 q53) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                      (ρ.2 ρ.1.1.1.2)) _ _ q60 :); have q78 := (fun (q62 : Reidx q53.stage) (q63 : (i : ShelfModel.Sample) → Atlas.Wind (q45 (q53.run (q62.run i)) (q34 (q44.run (q53.run (q62.run i)))))) (q64 : @Rep q62.stage q30 (fun i =>
                      Atlas.Wind (q45 (q53.run (q62.run i)) (q34 (q44.run (q53.run (q62.run i)))))) 1 q63) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q44) q53) q62 :); have q66 := (Rep.reidx (Rep.reidx
                      (Rep.reidx q33 q44) q53) q62 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run (q53.run (q62.run i))))
                      (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q35 q44) q53) q62 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run
                      (q53.run (q62.run i)))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run (q53.run (q62.run i)))) q69 q65 :); have q71 := (Rep.reidx (Rep.reidx
                      (Rep.reidx q39 q44) q53) q62 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run (q62.run i)))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q45 (q53.run (q62.run i))) q72 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q45 q46 q53) q62) :); have q74 := (Transfer.Prog.models_push _
                      (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ q26 _ (fun i => q54 (q62.run i)) q73 (@Rep.reidx _ q30 _ q26 q54 q55 q62) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind
                      (ρ.1.2 ρ.1.1.1.1.2)) q30 _ 1 _ q63 q74 q64 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q73 :); have q77 := (@Transfer.Prog.fits q62.stage
                      ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                      Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                      ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30
                      (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 (Transfer.Prog.push
                      ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                      (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q26) 1) q30 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q32 (q44.run (q53.run (q62.run i)))⟩, q34 (q44.run
                      (q53.run (q62.run i)))⟩, q36 (q44.run (q53.run (q62.run i)))⟩, q38 (q44.run (q53.run (q62.run i)))⟩, q45 (q53.run (q62.run i))⟩, q54 (q62.run i)⟩, q63 i⟩) q75 q76 :); (Transfer.doneBase q62.stage _ q77 :) :);
                      (Transfer.discharge _ _ q30 _ _ q61 q78 :) :); (Transfer.discharge _ _ q30 _ _ q52 q79 :) :); (Transfer.discharge _ _ q18 _ _ q43 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℝ) q81 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Nat.Primes) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31
                      (Type 1) StationField) q87 :) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
                      (Rep.reidx q3 q15) q27) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q27.run i))) q90 (Rep.reidx (Rep.reidx q5 q15) q27) :);
                      have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q27.run i))) q91 (Rep.reidx (Rep.reidx q7 q15) q27) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
                      (fun i => q8 (q15.run (q27.run i))) q92 (Rep.reidx (Rep.reidx q9 q15) q27) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16
                      (q27.run i)) q93 (@Rep.reidx _ q18 _ q19 q16 q17 q27) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ q26 _ q28 q94 q29 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _
                      (Transfer.doneClose _ _ q128) _ q94 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ 1 _ (fun i => Atlas.Wind.one) q95 q129 :);
                      have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q130 :); (Transfer.tr_eq _ _ _ _ _ _ q131 q29 :) :); have q133 := (@Transfer.tr_all q15.stage q30 (fun i => Atlas.Wind (q16 i (q4
                      (q15.run i)))) (fun a => a * 1 = a) (fun i a => Atlas.Wind.mul a Atlas.Wind.one = a) q25 q132 :); have q136 := (fun (q134 : ShelfModel.Sample) => @q0 (q2 (q15.run q134)) (q4 (q15.run q134)) (q6 (q15.run q134)) (q8
                      (q15.run q134)) (q16 q134) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q133 q136) :) :); (Transfer.discharge _ _ q18 _ _ q14 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
                      (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
                    exact Transfer.doneClose _ _ q147); clear p instCommGroup; intro capture p capture capture capture); exact mul_one
  one_mul := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a : Atlas.Wind
                   (capture_3 p)), Atlas.Wind.mul Atlas.Wind.one a = a from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1
                    let q10 := fixed ℝ
                    let q18 := atlases z
                    let q19 := maps z
                    let q30 := winds z p
                    have q127 := fun (q95 : ShelfModel.Stage) => have q125 := (fun (q96 : ShelfModel.Sample → StationField) (q97 : Rep q95 z.k q96) => have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                      (fixed StationField) _ z.k _ q96 (@Transfer.Prog.models_empty q95) q97 :); have q123 := (fun (q98 : ShelfModel.Sample → Nat.Primes) (q99 : Rep q95 p q98) => have q121 := (fun (q100 : ShelfModel.Sample → ℕ)
                      (q101 : Rep q95 z.n q100) => have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q100 q104 q101 :); have q119 := (fun (q102 : ShelfModel.Sample → ℝ) (q103 : Rep q95 z.bar q102) =>
                      have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q102 q105 q103 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q106 :); have q118 := (fun
                      (q108 : Reidx q95) (q109 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q96 (q108.run i)) p (q100 (q108.run i)) (q102 (q108.run i))) (q110 : Rep q108.stage q19 q109) => have q111 := (Transfer.Prog.models_push _
                      (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q96 (q108.run i)) (@Transfer.Prog.models_empty q108.stage) (Rep.reidx q97 q108) :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
                      Nat.Primes) hPrimes _ p _ (fun i => q98 (q108.run i)) q111 (Rep.reidx q99 q108) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q100 (q108.run i)) q112 (Rep.reidx q101 q108) :);
                      have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q102 (q108.run i)) q113 (Rep.reidx q103 q108) :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q109 q114 q110 :); have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q115 :); have q117 := (@Transfer.Prog.fits q108.stage
                      ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind.one) (Transfer.Prog.push
                      ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                      (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q30 (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q96 (q108.run i)⟩, q98 (q108.run i)⟩, q100 (q108.run i)⟩, q102
                      (q108.run i)⟩, q109 i⟩) q115 q116 :); (Transfer.doneBase q108.stage _ q117 :) :); (Transfer.discharge _ _ q18 _ _ q107 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℝ) q119 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℕ) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type Nat.Primes) q123 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) StationField) q125 :)
                    have q147 := fun (q1 : ShelfModel.Stage) => have q145 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                      (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q143 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q141 := (fun (q6 : ShelfModel.Sample → ℕ)
                      (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q139 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                      have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q138 := (fun
                      (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                      StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                      q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
                      ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :);
                      have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q132 := (fun (q26 : Wind z p) (q27 : Reidx q15.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Wind (q16 (q27.run i) (q4
                      (q15.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q89 := (fun (q31 : ShelfModel.Stage) => have q87 := (fun (q32 : ShelfModel.Sample → StationField) (q33 : Rep q31 z.k q32) =>
                      have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q32 (@Transfer.Prog.models_empty q31) q33 :); have q85 := (fun (q34 : ShelfModel.Sample → Nat.Primes)
                      (q35 : Rep q31 p q34) => have q83 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 z.n q36) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q36 q40 q37 :); have q81 := (fun
                      (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q31 z.bar q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q38 q41 q39 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q42 :); have q80 := (fun (q44 : Reidx q31) (q45 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q32 (q44.run i)) p (q36 (q44.run i)) (q38 (q44.run i)))
                      (q46 : Rep q44.stage q19 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q33 q44) :);
                      have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run i)) q47 (Rep.reidx q35 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36
                      (q44.run i)) q48 (Rep.reidx q37 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run i)) q49 (Rep.reidx q39 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q45 q50 q46 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q79 := (fun (q53 : Reidx q44.stage)
                      (q54 : (i : ShelfModel.Sample) → Atlas.Wind (q45 (q53.run i) (q34 (q44.run (q53.run i))))) (q55 : @Rep q53.stage q30 (fun i => Atlas.Wind (q45 (q53.run i) (q34 (q44.run (q53.run i))))) 1 q54) =>
                      have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q33 q44) q53) :);
                      have q57 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run (q53.run i))) q56 (Rep.reidx (Rep.reidx q35 q44) q53) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                      (fixed ℕ) _ z.n _ (fun i => q36 (q44.run (q53.run i))) q57 (Rep.reidx (Rep.reidx q37 q44) q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run i))) q58 (Rep.reidx
                      (Rep.reidx q39 q44) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q45 (q53.run i)) q59 (@Rep.reidx _ q18 _ q19 q45 q46 q53) :);
                      have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q60 :); have q78 := (fun (q62 : Reidx q53.stage) (q63 : (i : ShelfModel.Sample) → Atlas.Wind (q45 (q53.run (q62.run i)) (q34 (q44.run
                      (q53.run (q62.run i)))))) (q64 : Rep q62.stage q26 q63) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q44) q53) q62 :); have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q44) q53) q62 :);
                      have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run (q53.run (q62.run i)))) (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Rep.reidx
                      (Rep.reidx (Rep.reidx q35 q44) q53) q62 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run (q53.run (q62.run i)))) q67 q68 :);
                      have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run (q53.run (q62.run i)))) q69 q65 :); have q71 := (Rep.reidx (Rep.reidx (Rep.reidx q39 q44) q53) q62 :);
                      have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run (q62.run i)))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                      (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q45 (q53.run (q62.run i))) q72 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q45 q46 q53) q62) :); have q74 := (Transfer.Prog.models_push _
                      (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ 1 _ (fun i => q54 (q62.run i)) q73 (@Rep.reidx _ q30 _ _ q54 q55 q62) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind
                      (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q26 _ q63 q74 q64 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q73 :); have q77 := (@Transfer.Prog.fits q62.stage
                      ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                      Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                      ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30
                      (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 (Transfer.Prog.push
                      ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                      (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                      (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) 1) q26) q30 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q32 (q44.run (q53.run (q62.run i)))⟩, q34 (q44.run
                      (q53.run (q62.run i)))⟩, q36 (q44.run (q53.run (q62.run i)))⟩, q38 (q44.run (q53.run (q62.run i)))⟩, q45 (q53.run (q62.run i))⟩, q54 (q62.run i)⟩, q63 i⟩) q75 q76 :); (Transfer.doneBase q62.stage _ q77 :) :);
                      (Transfer.discharge _ _ q30 _ _ q61 q78 :) :); (Transfer.discharge _ _ q30 _ _ q52 q79 :) :); (Transfer.discharge _ _ q18 _ _ q43 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℝ) q81 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Nat.Primes) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31
                      (Type 1) StationField) q87 :) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
                      (Rep.reidx q3 q15) q27) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q27.run i))) q90 (Rep.reidx (Rep.reidx q5 q15) q27) :);
                      have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q27.run i))) q91 (Rep.reidx (Rep.reidx q7 q15) q27) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
                      (fun i => q8 (q15.run (q27.run i))) q92 (Rep.reidx (Rep.reidx q9 q15) q27) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16
                      (q27.run i)) q93 (@Rep.reidx _ q18 _ q19 q16 q17 q27) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q127) _ q94 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind
                      (ρ.2 ρ.1.1.1.2)) q30 _ 1 _ (fun i => Atlas.Wind.one) q94 q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q26 _ q28 q129 q29 :);
                      have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q130 :); (Transfer.tr_eq _ _ _ _ _ _ q131 q29 :) :); have q133 := (@Transfer.tr_all q15.stage q30 (fun i => Atlas.Wind (q16 i (q4
                      (q15.run i)))) (fun a => 1 * a = a) (fun i a => Atlas.Wind.mul Atlas.Wind.one a = a) q25 q132 :); have q136 := (fun (q134 : ShelfModel.Sample) => @q0 (q2 (q15.run q134)) (q4 (q15.run q134)) (q6 (q15.run q134)) (q8
                      (q15.run q134)) (q16 q134) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q133 q136) :) :); (Transfer.discharge _ _ q18 _ _ q14 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
                      (@Transfer.tr_std q1 Type ℝ) q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q143 :) :);
                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q145 :)
                    exact Transfer.doneClose _ _ q147); clear p instCommGroup; intro capture p capture capture capture); exact one_mul
  mul_assoc := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a b c : Atlas.Wind (capture_3 p)), Atlas.Wind.mul
                     (Atlas.Wind.mul a b) c = Atlas.Wind.mul a (Atlas.Wind.mul b c) from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q4 := fixed StationField
                      let q11 := fixed ℝ
                      let q19 := atlases z
                      let q20 := maps z
                      let q31 := winds z p
                      have q325 := fun (q1 : ShelfModel.Stage) => have q323 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q321 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q319 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) =>
                        have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q317 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                        ℝ) q11 _ z.bar _ q9 q13 q10 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q316 := (fun (q16 : Reidx q1)
                        (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7 (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                        StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5
                        (q16.run i)) q21 (Rep.reidx q6 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q22 (Rep.reidx q8 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q23 (Rep.reidx q10 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q24 q18 :);
                        have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q25 :); have q310 := (fun (q27 : Wind z p) (q28 : Reidx q16.stage) (q29 : (i : ShelfModel.Sample) → Atlas.Wind (q17 (q28.run i) (q5
                        (q16.run (q28.run i))))) (q30 : Rep q28.stage q27 q29) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage)
                        (Rep.reidx (Rep.reidx q3 q16) q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q28.run i))) q32 (Rep.reidx (Rep.reidx q6 q16) q28) :);
                        have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q28.run i))) q33 (Rep.reidx (Rep.reidx q8 q16) q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ =>
                        ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q28.run i))) q34 (Rep.reidx (Rep.reidx q10 q16) q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _
                        (fun i => q17 (q28.run i)) q35 (@Rep.reidx _ q19 _ q20 q17 q18 q28) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q36 :); have q308 := (fun (q38 : Wind z p)
                        (q39 : Reidx q28.stage) (q40 : (i : ShelfModel.Sample) → Atlas.Wind (q17 (q28.run (q39.run i)) (q5 (q16.run (q28.run (q39.run i)))))) (q41 : Rep q39.stage q38 q40) => have q42 := (Transfer.Prog.models_push _
                        (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q28.run (q39.run i)))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q28) q39) :); have q43 := (Transfer.Prog.models_push _
                        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q28.run (q39.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q28) q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                        (fun i => q7 (q16.run (q28.run (q39.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q28) q39) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q28) q39 :); have q46 := (Transfer.Prog.models_push _
                        (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q28.run (q39.run i)))) q44 q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17
                        (q28.run (q39.run i))) q46 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q28) q39) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q47 :); have q178 := (fun
                        (q120 : ShelfModel.Stage) => have q176 := (fun (q121 : ShelfModel.Sample → StationField) (q122 : Rep q120 z.k q121) => have q129 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q121
                        (@Transfer.Prog.models_empty q120) q122 :); have q174 := (fun (q123 : ShelfModel.Sample → Nat.Primes) (q124 : Rep q120 p q123) => have q172 := (fun (q125 : ShelfModel.Sample → ℕ) (q126 : Rep q120 z.n q125) =>
                        have q130 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q125 q129 q126 :); have q170 := (fun (q127 : ShelfModel.Sample → ℝ) (q128 : Rep q120 z.bar q127) => have q131 := (Transfer.Prog.models_push _
                        (fun ρ => ℝ) q11 _ z.bar _ q127 q130 q128 :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q131 :); have q169 := (fun (q133 : Reidx q120)
                        (q134 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q121 (q133.run i)) p (q125 (q133.run i)) (q127 (q133.run i))) (q135 : Rep q133.stage q20 q134) => have q136 := (Transfer.Prog.models_push _ (fun ρ =>
                        StationField) q4 _ z.k _ (fun i => q121 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) (Rep.reidx q122 q133) :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q123
                        (q133.run i)) q136 (Rep.reidx q124 q133) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q125 (q133.run i)) q137 (Rep.reidx q126 q133) :);
                        have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q127 (q133.run i)) q138 (Rep.reidx q128 q133) :); have q140 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q134 q139 q135 :); have q141 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q140 :); have q168 := (fun (q142 : Reidx q133.stage)
                        (q143 : (i : ShelfModel.Sample) → Atlas.Wind (q134 (q142.run i) (q123 (q133.run (q142.run i))))) (q144 : Rep q142.stage q27 q143) => have q145 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
                        (fun i => q121 (q133.run (q142.run i))) (@Transfer.Prog.models_empty q142.stage) (Rep.reidx (Rep.reidx q122 q133) q142) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q123
                        (q133.run (q142.run i))) q145 (Rep.reidx (Rep.reidx q124 q133) q142) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q125 (q133.run (q142.run i))) q146 (Rep.reidx
                        (Rep.reidx q126 q133) q142) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q127 (q133.run (q142.run i))) q147 (Rep.reidx (Rep.reidx q128 q133) q142) :);
                        have q149 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q134 (q142.run i)) q148 (@Rep.reidx _ q19 _ q20 q134 q135 q142) :);
                        have q150 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q149 :); have q167 := (fun (q151 : Reidx q142.stage) (q152 : (i : ShelfModel.Sample) → Atlas.Wind (q134 (q142.run (q151.run i))
                        (q123 (q133.run (q142.run (q151.run i)))))) (q153 : Rep q151.stage q38 q152) => have q154 := (Rep.reidx (Rep.reidx (Rep.reidx q126 q133) q142) q151 :); have q155 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q122 q133) q142) q151 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q121 (q133.run (q142.run (q151.run i)))) (@Transfer.Prog.models_empty q151.stage) q155 :);
                        have q157 := (Rep.reidx (Rep.reidx (Rep.reidx q124 q133) q142) q151 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q123 (q133.run (q142.run (q151.run i)))) q156 q157 :);
                        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q125 (q133.run (q142.run (q151.run i)))) q158 q154 :); have q160 := (Rep.reidx (Rep.reidx (Rep.reidx q128 q133) q142) q151 :);
                        have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q127 (q133.run (q142.run (q151.run i)))) q159 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q134 (q142.run (q151.run i))) q161 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q134 q135 q142) q151) :);
                        have q163 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 _ q27 _ (fun i => q143 (q151.run i)) q162 (@Rep.reidx _ q31 _ q27 q143 q144 q151) :); have q164 := (Transfer.Prog.models_push _
                        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31 _ q38 _ q152 q163 q153 :); have q165 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q162 :); have q166 := (@Transfer.Prog.fits q151.stage
                        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                        Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31
                        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 (Transfer.Prog.push
                        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                        (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q27) q38) q31 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q121 (q133.run (q142.run (q151.run i)))⟩, q123 (q133.run (q142.run
                        (q151.run i)))⟩, q125 (q133.run (q142.run (q151.run i)))⟩, q127 (q133.run (q142.run (q151.run i)))⟩, q134 (q142.run (q151.run i))⟩, q143 (q151.run i)⟩, q152 i⟩) q164 q165 :);
                        (Transfer.doneBase q151.stage _ q166 :) :); (Transfer.discharge _ _ q31 _ _ q150 q167 :) :); (Transfer.discharge _ _ q31 _ _ q141 q168 :) :); (Transfer.discharge _ _ q19 _ _ q132 q169 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 Type ℝ) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 Type ℕ) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q120 Type Nat.Primes) q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 (Type 1) StationField) q176 :) :); have q306 := (fun (q49 : Wind z p) (q50 : Reidx q39.stage)
                        (q51 : (i : ShelfModel.Sample) → Atlas.Wind (q17 (q28.run (q39.run (q50.run i))) (q5 (q16.run (q28.run (q39.run (q50.run i))))))) (q52 : Rep q50.stage q49 q51) => have q111 := (fun (q53 : ShelfModel.Stage) =>
                        have q109 := (fun (q54 : ShelfModel.Sample → StationField) (q55 : Rep q53 z.k q54) => have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q54 (@Transfer.Prog.models_empty q53) q55 :);
                        have q107 := (fun (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q53 p q56) => have q105 := (fun (q58 : ShelfModel.Sample → ℕ) (q59 : Rep q53 z.n q58) => have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ z.n _ q58 q62 q59 :); have q103 := (fun (q60 : ShelfModel.Sample → ℝ) (q61 : Rep q53 z.bar q60) => have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q60 q63 q61 :);
                        have q65 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q64 :); have q102 := (fun (q66 : Reidx q53) (q67 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q54
                        (q66.run i)) p (q58 (q66.run i)) (q60 (q66.run i))) (q68 : Rep q66.stage q20 q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q54 (q66.run i))
                        (@Transfer.Prog.models_empty q66.stage) (Rep.reidx q55 q66) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run i)) q69 (Rep.reidx q57 q66) :);
                        have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q58 (q66.run i)) q70 (Rep.reidx q59 q66) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q60
                        (q66.run i)) q71 (Rep.reidx q61 q66) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q67 q72 q68 :); have q74 := (Transfer.Prog.rep_readType _
                        (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q73 :); have q101 := (fun (q75 : Reidx q66.stage) (q76 : (i : ShelfModel.Sample) → Atlas.Wind (q67 (q75.run i) (q56 (q66.run (q75.run i))))) (q77 : Rep q75.stage
                        (q27 * q38) q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q54 (q66.run (q75.run i))) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q55 q66) q75) :);
                        have q79 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run (q75.run i))) q78 (Rep.reidx (Rep.reidx q57 q66) q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ z.n _ (fun i => q58 (q66.run (q75.run i))) q79 (Rep.reidx (Rep.reidx q59 q66) q75) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q60 (q66.run (q75.run i))) q80
                        (Rep.reidx (Rep.reidx q61 q66) q75) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q67 (q75.run i)) q81
                        (@Rep.reidx _ q19 _ q20 q67 q68 q75) :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q82 :); have q100 := (fun (q84 : Reidx q75.stage)
                        (q85 : (i : ShelfModel.Sample) → Atlas.Wind (q67 (q75.run (q84.run i)) (q56 (q66.run (q75.run (q84.run i)))))) (q86 : Rep q84.stage q49 q85) => have q87 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q66) q75) q84 :);
                        have q88 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q66) q75) q84 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q54 (q66.run (q75.run (q84.run i))))
                        (@Transfer.Prog.models_empty q84.stage) q88 :); have q90 := (Rep.reidx (Rep.reidx (Rep.reidx q57 q66) q75) q84 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run
                        (q75.run (q84.run i)))) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q58 (q66.run (q75.run (q84.run i)))) q91 q87 :); have q93 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q61 q66) q75) q84 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q60 (q66.run (q75.run (q84.run i)))) q92 q93 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q67 (q75.run (q84.run i))) q94 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q67 q68 q75) q84) :); have q96 := (Transfer.Prog.models_push _
                        (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 _ (q27 * q38) _ (fun i => q76 (q84.run i)) q95 (@Rep.reidx _ q31 _ _ q76 q77 q84) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind
                        (ρ.1.2 ρ.1.1.1.1.2)) q31 _ q49 _ q85 q96 q86 :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q95 :); have q99 := (@Transfer.Prog.fits q84.stage
                        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                        Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31
                        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 (Transfer.Prog.push
                        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                        (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) (q27 * q38)) q49) q31 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q54 (q66.run (q75.run (q84.run i)))⟩, q56 (q66.run (q75.run
                        (q84.run i)))⟩, q58 (q66.run (q75.run (q84.run i)))⟩, q60 (q66.run (q75.run (q84.run i)))⟩, q67 (q75.run (q84.run i))⟩, q76 (q84.run i)⟩, q85 i⟩) q97 q98 :); (Transfer.doneBase q84.stage _ q99 :) :);
                        (Transfer.discharge _ _ q31 _ _ q83 q100 :) :); (Transfer.discharge _ _ q31 _ _ q74 q101 :) :); (Transfer.discharge _ _ q19 _ _ q65 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q53 Type ℝ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 Type Nat.Primes) q107 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53 (Type 1) StationField) q109 :) :); have q112 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q28) q39) q50 :); have q113 := (Rep.reidx (Rep.reidx
                        (Rep.reidx (Rep.reidx q6 q16) q28) q39) q50 :); have q114 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q28) q39) q50 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
                        (fun i => q2 (q16.run (q28.run (q39.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q28.run
                        (q39.run (q50.run i))))) q115 q113 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q28.run (q39.run (q50.run i))))) q116 q112 :);
                        have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q28.run (q39.run (q50.run i))))) q117 (Rep.reidx q45 q50) :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q28.run (q39.run (q50.run i)))) q118 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q28) q39) q50) :);
                        have q179 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 _ q27 _ (fun i => q29 (q39.run (q50.run i))) q119 (@Rep.reidx _ q31 _ q27 _ (@Rep.reidx _ q31 _ q27 q29 q30 q39) q50) :);
                        have q180 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31 _ q38 _ (fun i => q40 (q50.run i)) q179 (Rep.reidx q41 q50) :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q178) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 _ (q27 * q38) _ (fun i => Atlas.Wind.mul (q29 (q39.run (q50.run i))) (q40
                        (q50.run i))) q119 q181 :); have q183 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31 _ q49 _ q51 q182 q52 :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q111) _ q183 :); have q243 := (fun (q185 : ShelfModel.Stage) => have q241 := (fun (q186 : ShelfModel.Sample → StationField) (q187 : Rep q185 z.k q186) =>
                        have q194 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q186 (@Transfer.Prog.models_empty q185) q187 :); have q239 := (fun (q188 : ShelfModel.Sample → Nat.Primes) (q189 : Rep q185 p q188) =>
                        have q237 := (fun (q190 : ShelfModel.Sample → ℕ) (q191 : Rep q185 z.n q190) => have q195 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q190 q194 q191 :); have q235 := (fun
                        (q192 : ShelfModel.Sample → ℝ) (q193 : Rep q185 z.bar q192) => have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q192 q195 q193 :); have q197 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q196 :); have q234 := (fun (q198 : Reidx q185) (q199 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q186 (q198.run i)) p (q190 (q198.run i)) (q192
                        (q198.run i))) (q200 : Rep q198.stage q20 q199) => have q201 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q186 (q198.run i)) (@Transfer.Prog.models_empty q198.stage)
                        (Rep.reidx q187 q198) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q188 (q198.run i)) q201 (Rep.reidx q189 q198) :); have q203 := (Transfer.Prog.models_push _ (fun ρ =>
                        ℕ) (fixed ℕ) _ z.n _ (fun i => q190 (q198.run i)) q202 (Rep.reidx q191 q198) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q192 (q198.run i)) q203 (Rep.reidx q193 q198) :);
                        have q205 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q199 q204 q200 :); have q206 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                        (ρ.2 ρ.1.1.1.2)) _ _ q205 :); have q233 := (fun (q207 : Reidx q198.stage) (q208 : (i : ShelfModel.Sample) → Atlas.Wind (q199 (q207.run i) (q188 (q198.run (q207.run i))))) (q209 : Rep q207.stage q27 q208) =>
                        have q210 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q186 (q198.run (q207.run i))) (@Transfer.Prog.models_empty q207.stage) (Rep.reidx (Rep.reidx q187 q198) q207) :);
                        have q211 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q188 (q198.run (q207.run i))) q210 (Rep.reidx (Rep.reidx q189 q198) q207) :); have q212 := (Transfer.Prog.models_push _
                        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q190 (q198.run (q207.run i))) q211 (Rep.reidx (Rep.reidx q191 q198) q207) :); have q213 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q192 (q198.run
                        (q207.run i))) q212 (Rep.reidx (Rep.reidx q193 q198) q207) :); have q214 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q199 (q207.run i)) q213
                        (@Rep.reidx _ q19 _ q20 q199 q200 q207) :); have q215 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q214 :); have q232 := (fun (q216 : Reidx q207.stage)
                        (q217 : (i : ShelfModel.Sample) → Atlas.Wind (q199 (q207.run (q216.run i)) (q188 (q198.run (q207.run (q216.run i)))))) (q218 : Rep q216.stage (q38 * q49) q217) => have q219 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q191 q198) q207) q216 :); have q220 := (Rep.reidx (Rep.reidx (Rep.reidx q187 q198) q207) q216 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q186 (q198.run
                        (q207.run (q216.run i)))) (@Transfer.Prog.models_empty q216.stage) q220 :); have q222 := (Rep.reidx (Rep.reidx (Rep.reidx q189 q198) q207) q216 :); have q223 := (Transfer.Prog.models_push _ (fun ρ =>
                        Nat.Primes) hPrimes _ p _ (fun i => q188 (q198.run (q207.run (q216.run i)))) q221 q222 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q190 (q198.run (q207.run
                        (q216.run i)))) q223 q219 :); have q225 := (Rep.reidx (Rep.reidx (Rep.reidx q193 q198) q207) q216 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q192 (q198.run (q207.run
                        (q216.run i)))) q224 q225 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q199 (q207.run (q216.run i))) q226 (@Rep.reidx _ q19 _ q20 _
                        (@Rep.reidx _ q19 _ q20 q199 q200 q207) q216) :); have q228 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 _ q27 _ (fun i => q208 (q216.run i)) q227
                        (@Rep.reidx _ q31 _ q27 q208 q209 q216) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31 _ (q38 * q49) _ q217 q228 q218 :); have q230 := (Transfer.Prog.rep_readType _
                        (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q227 :); have q231 := (@Transfer.Prog.fits q216.stage
                        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                        Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31
                        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 (Transfer.Prog.push
                        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                        (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q27) (q38 * q49)) q31 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q186 (q198.run (q207.run (q216.run i)))⟩, q188 (q198.run
                        (q207.run (q216.run i)))⟩, q190 (q198.run (q207.run (q216.run i)))⟩, q192 (q198.run (q207.run (q216.run i)))⟩, q199 (q207.run (q216.run i))⟩, q208 (q216.run i)⟩, q217 i⟩) q229 q230 :);
                        (Transfer.doneBase q216.stage _ q231 :) :); (Transfer.discharge _ _ q31 _ _ q215 q232 :) :); (Transfer.discharge _ _ q31 _ _ q206 q233 :) :); (Transfer.discharge _ _ q19 _ _ q197 q234 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185 Type ℝ) q235 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185 Type ℕ) q237 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q185 Type Nat.Primes) q239 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q185 (Type 1) StationField) q241 :) :); have q302 := (fun (q244 : ShelfModel.Stage) => have q300 := (fun
                        (q245 : ShelfModel.Sample → StationField) (q246 : Rep q244 z.k q245) => have q253 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q245 (@Transfer.Prog.models_empty q244) q246 :); have q298 := (fun
                        (q247 : ShelfModel.Sample → Nat.Primes) (q248 : Rep q244 p q247) => have q296 := (fun (q249 : ShelfModel.Sample → ℕ) (q250 : Rep q244 z.n q249) => have q254 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ z.n _ q249 q253 q250 :); have q294 := (fun (q251 : ShelfModel.Sample → ℝ) (q252 : Rep q244 z.bar q251) => have q255 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q251 q254 q252 :);
                        have q256 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q255 :); have q293 := (fun (q257 : Reidx q244) (q258 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q245
                        (q257.run i)) p (q249 (q257.run i)) (q251 (q257.run i))) (q259 : Rep q257.stage q20 q258) => have q260 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q245 (q257.run i))
                        (@Transfer.Prog.models_empty q257.stage) (Rep.reidx q246 q257) :); have q261 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q247 (q257.run i)) q260 (Rep.reidx q248 q257) :);
                        have q262 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q249 (q257.run i)) q261 (Rep.reidx q250 q257) :); have q263 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q251
                        (q257.run i)) q262 (Rep.reidx q252 q257) :); have q264 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q258 q263 q259 :);
                        have q265 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q264 :); have q292 := (fun (q266 : Reidx q257.stage) (q267 : (i : ShelfModel.Sample) → Atlas.Wind (q258 (q266.run i) (q247
                        (q257.run (q266.run i))))) (q268 : Rep q266.stage q38 q267) => have q269 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q245 (q257.run (q266.run i)))
                        (@Transfer.Prog.models_empty q266.stage) (Rep.reidx (Rep.reidx q246 q257) q266) :); have q270 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q247 (q257.run (q266.run i))) q269
                        (Rep.reidx (Rep.reidx q248 q257) q266) :); have q271 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q249 (q257.run (q266.run i))) q270 (Rep.reidx (Rep.reidx q250 q257) q266) :);
                        have q272 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q251 (q257.run (q266.run i))) q271 (Rep.reidx (Rep.reidx q252 q257) q266) :); have q273 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q258 (q266.run i)) q272 (@Rep.reidx _ q19 _ q20 q258 q259 q266) :); have q274 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                        (ρ.2 ρ.1.1.1.2)) _ _ q273 :); have q291 := (fun (q275 : Reidx q266.stage) (q276 : (i : ShelfModel.Sample) → Atlas.Wind (q258 (q266.run (q275.run i)) (q247 (q257.run (q266.run (q275.run i))))))
                        (q277 : Rep q275.stage q49 q276) => have q278 := (Rep.reidx (Rep.reidx (Rep.reidx q250 q257) q266) q275 :); have q279 := (Rep.reidx (Rep.reidx (Rep.reidx q246 q257) q266) q275 :);
                        have q280 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q245 (q257.run (q266.run (q275.run i)))) (@Transfer.Prog.models_empty q275.stage) q279 :); have q281 := (Rep.reidx (Rep.reidx
                        (Rep.reidx q248 q257) q266) q275 :); have q282 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q247 (q257.run (q266.run (q275.run i)))) q280 q281 :);
                        have q283 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q249 (q257.run (q266.run (q275.run i)))) q282 q278 :); have q284 := (Rep.reidx (Rep.reidx (Rep.reidx q252 q257) q266) q275 :);
                        have q285 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q251 (q257.run (q266.run (q275.run i)))) q283 q284 :); have q286 := (Transfer.Prog.models_push _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q258 (q266.run (q275.run i))) q285 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q258 q259 q266) q275) :);
                        have q287 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 _ q38 _ (fun i => q267 (q275.run i)) q286 (@Rep.reidx _ q31 _ q38 q267 q268 q275) :); have q288 := (Transfer.Prog.models_push _
                        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31 _ q49 _ q276 q287 q277 :); have q289 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q286 :); have q290 := (@Transfer.Prog.fits q275.stage
                        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                        Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31
                        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q31 (Transfer.Prog.push
                        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                        (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q38) q49) q31 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q245 (q257.run (q266.run (q275.run i)))⟩, q247 (q257.run (q266.run
                        (q275.run i)))⟩, q249 (q257.run (q266.run (q275.run i)))⟩, q251 (q257.run (q266.run (q275.run i)))⟩, q258 (q266.run (q275.run i))⟩, q267 (q275.run i)⟩, q276 i⟩) q288 q289 :);
                        (Transfer.doneBase q275.stage _ q290 :) :); (Transfer.discharge _ _ q31 _ _ q274 q291 :) :); (Transfer.discharge _ _ q31 _ _ q265 q292 :) :); (Transfer.discharge _ _ q19 _ _ q256 q293 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q244 Type ℝ) q294 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q244 Type ℕ) q296 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q244 Type Nat.Primes) q298 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q244 (Type 1) StationField) q300 :) :); have q303 := (Transfer.Prog.rep_read _ _ _ _ _
                        (Transfer.doneClose _ _ q302) _ (@Transfer.Prog.models_push _ _ _ q31 _ q49 _ q51 (@Transfer.Prog.models_push _ _ _ q31 _ q38 _ _ q119 (Rep.reidx q41 q50)) q52) :); have q304 := (Transfer.Prog.models_push _ (fun ρ =>
                        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q31 _ (q38 * q49) _ (fun i => Atlas.Wind.mul (q40 (q50.run i)) (q51 i)) q179 q303 :); have q305 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q243) _ q304 :);
                        (Transfer.tr_eq _ _ _ _ _ _ q184 q305 :) :); (@Transfer.tr_all q39.stage q31 (fun i => Atlas.Wind (q17 (q28.run (q39.run i)) (q5 (q16.run (q28.run (q39.run i)))))) (fun c => q27 * q38 * c = q27 * (q38 * c))
                        (fun i c => Atlas.Wind.mul (Atlas.Wind.mul (q29 (q39.run i)) (q40 i)) c = Atlas.Wind.mul (q29 (q39.run i)) (Atlas.Wind.mul (q40 i) c)) q48 q306 :) :); (Transfer.tr_all q31 _ (fun b =>
                        ∀ (c : Wind z p), q27 * b * c = q27 * (b * c)) (fun i b => ∀ (c : Atlas.Wind (q17 (q28.run i) (q5 (q16.run (q28.run i))))), Atlas.Wind.mul (Atlas.Wind.mul (q29 i) b) c = Atlas.Wind.mul (q29 i)
                        (Atlas.Wind.mul b c)) q37 q308 :) :); have q311 := (Transfer.tr_all q31 _ (fun a => ∀ (b c : Wind z p), a * b * c = a * (b * c)) (fun i a => ∀ (b c : Atlas.Wind (q17 i (q5 (q16.run i)))), Atlas.Wind.mul
                        (Atlas.Wind.mul a b) c = Atlas.Wind.mul a (Atlas.Wind.mul b c)) q26 q310 :); have q314 := (fun (q312 : ShelfModel.Sample) => @q0 (q2 (q16.run q312)) (q5 (q16.run q312)) (q7 (q16.run q312)) (q9 (q16.run q312))
                        (q17 q312) :); (Transfer.doneBase q16.stage _ (Transfer.finish _ _ q311 q314) :) :); (Transfer.discharge _ _ q19 _ _ q15 q316 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q317 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q319 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q321 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q323 :)
                      exact Transfer.doneClose _ _ q325); clear p instCommGroup; intro capture p capture capture capture); exact mul_assoc
  mul_comm := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a b : Atlas.Wind
                    (capture_3 p)), Atlas.Wind.mul a b = Atlas.Wind.mul b a from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1
                     let q10 := fixed ℝ
                     let q18 := atlases z
                     let q19 := maps z
                     let q30 := winds z p
                     have q185 := fun (q1 : ShelfModel.Stage) => have q183 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                       (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q181 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q179 := (fun (q6 : ShelfModel.Sample → ℕ)
                       (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q177 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                       have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q176 := (fun
                       (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                       StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                       (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :);
                       have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q170 := (fun (q26 : Wind z p)
                       (q27 : Reidx q15.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Wind (q16 (q27.run i) (q4 (q15.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                       (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q15) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                       Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q27.run i))) q31 (Rep.reidx (Rep.reidx q5 q15) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q27.run i))) q32
                       (Rep.reidx (Rep.reidx q7 q15) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q27.run i))) q33 (Rep.reidx (Rep.reidx q9 q15) q27) :);
                       have q35 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q27.run i)) q34 (@Rep.reidx _ q18 _ q19 q16 q17 q27) :);
                       have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q35 :); have q168 := (fun (q37 : Wind z p) (q38 : Reidx q27.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Wind (q16 (q27.run
                       (q38.run i)) (q4 (q15.run (q27.run (q38.run i)))))) (q40 : Rep q38.stage q37 q39) => have q99 := (fun (q41 : ShelfModel.Stage) => have q97 := (fun (q42 : ShelfModel.Sample → StationField) (q43 : Rep q41 z.k q42) =>
                       have q50 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q42 (@Transfer.Prog.models_empty q41) q43 :); have q95 := (fun (q44 : ShelfModel.Sample → Nat.Primes)
                       (q45 : Rep q41 p q44) => have q93 := (fun (q46 : ShelfModel.Sample → ℕ) (q47 : Rep q41 z.n q46) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q46 q50 q47 :); have q91 := (fun
                       (q48 : ShelfModel.Sample → ℝ) (q49 : Rep q41 z.bar q48) => have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q48 q51 q49 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q52 :); have q90 := (fun (q54 : Reidx q41) (q55 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q42 (q54.run i)) p (q46 (q54.run i)) (q48 (q54.run i)))
                       (q56 : Rep q54.stage q19 q55) => have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q42 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q43 q54) :);
                       have q58 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q44 (q54.run i)) q57 (Rep.reidx q45 q54) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q46
                       (q54.run i)) q58 (Rep.reidx q47 q54) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q48 (q54.run i)) q59 (Rep.reidx q49 q54) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q55 q60 q56 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q61 :); have q89 := (fun (q63 : Reidx q54.stage)
                       (q64 : (i : ShelfModel.Sample) → Atlas.Wind (q55 (q63.run i) (q44 (q54.run (q63.run i))))) (q65 : Rep q63.stage q26 q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
                       (fun i => q42 (q54.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx (Rep.reidx q43 q54) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q44 (q54.run
                       (q63.run i))) q66 (Rep.reidx (Rep.reidx q45 q54) q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q46 (q54.run (q63.run i))) q67 (Rep.reidx (Rep.reidx q47 q54) q63) :);
                       have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q48 (q54.run (q63.run i))) q68 (Rep.reidx (Rep.reidx q49 q54) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q55 (q63.run i)) q69 (@Rep.reidx _ q18 _ q19 q55 q56 q63) :); have q71 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                       (ρ.2 ρ.1.1.1.2)) _ _ q70 :); have q88 := (fun (q72 : Reidx q63.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Wind (q55 (q63.run (q72.run i)) (q44 (q54.run (q63.run (q72.run i)))))) (q74 : Rep q72.stage q37 q73) =>
                       have q75 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q54) q63) q72 :); have q76 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q54) q63) q72 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                       (fixed StationField) _ z.k _ (fun i => q42 (q54.run (q63.run (q72.run i)))) (@Transfer.Prog.models_empty q72.stage) q76 :); have q78 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q54) q63) q72 :);
                       have q79 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q44 (q54.run (q63.run (q72.run i)))) q77 q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i =>
                       q46 (q54.run (q63.run (q72.run i)))) q79 q75 :); have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q49 q54) q63) q72 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q48 (q54.run (q63.run
                       (q72.run i)))) q80 q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q55 (q63.run (q72.run i))) q82 (@Rep.reidx _ q18 _ q19 _
                       (@Rep.reidx _ q18 _ q19 q55 q56 q63) q72) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ q26 _ (fun i => q64 (q72.run i)) q83 (@Rep.reidx _ q30 _ q26 q64 q65 q72) :);
                       have q85 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q37 _ q73 q84 q74 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q83 :);
                       have q87 := (@Transfer.Prog.fits q72.stage ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind
                       (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                       ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30
                       (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 (Transfer.Prog.push
                       ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                       (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                       (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q26) q37) q30 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q42 (q54.run (q63.run (q72.run i)))⟩, q44 (q54.run
                       (q63.run (q72.run i)))⟩, q46 (q54.run (q63.run (q72.run i)))⟩, q48 (q54.run (q63.run (q72.run i)))⟩, q55 (q63.run (q72.run i))⟩, q64 (q72.run i)⟩, q73 i⟩) q85 q86 :); (Transfer.doneBase q72.stage _ q87 :) :);
                       (Transfer.discharge _ _ q30 _ _ q71 q88 :) :); (Transfer.discharge _ _ q30 _ _ q62 q89 :) :); (Transfer.discharge _ _ q18 _ _ q53 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℝ) q91 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41 Type Nat.Primes) q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q41
                       (Type 1) StationField) q97 :) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q27.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage)
                       (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q27) q38) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q27.run (q38.run i)))) q100 (Rep.reidx (Rep.reidx
                       (Rep.reidx q5 q15) q27) q38) :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q27.run (q38.run i)))) q101 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q27) q38) :);
                       have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q27.run (q38.run i)))) q102 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q27) q38) :); have q104 := (Transfer.Prog.models_push _
                       (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q27.run (q38.run i))) q103 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q27) q38) :);
                       have q105 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ q26 _ (fun i => q28 (q38.run i)) q104 (@Rep.reidx _ q30 _ q26 q28 q29 q38) :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
                       Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q37 _ q39 q105 q40 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q106 :); have q166 := (fun (q108 : ShelfModel.Stage) => have q164 := (fun
                       (q109 : ShelfModel.Sample → StationField) (q110 : Rep q108 z.k q109) => have q117 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q109 (@Transfer.Prog.models_empty q108) q110 :);
                       have q162 := (fun (q111 : ShelfModel.Sample → Nat.Primes) (q112 : Rep q108 p q111) => have q160 := (fun (q113 : ShelfModel.Sample → ℕ) (q114 : Rep q108 z.n q113) => have q118 := (Transfer.Prog.models_push _ (fun ρ =>
                       ℕ) (fixed ℕ) _ z.n _ q113 q117 q114 :); have q158 := (fun (q115 : ShelfModel.Sample → ℝ) (q116 : Rep q108 z.bar q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q115 q118 q116 :);
                       have q120 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q119 :); have q157 := (fun (q121 : Reidx q108) (q122 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q109
                       (q121.run i)) p (q113 (q121.run i)) (q115 (q121.run i))) (q123 : Rep q121.stage q19 q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q109 (q121.run i))
                       (@Transfer.Prog.models_empty q121.stage) (Rep.reidx q110 q121) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q111 (q121.run i)) q124 (Rep.reidx q112 q121) :);
                       have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q113 (q121.run i)) q125 (Rep.reidx q114 q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q115
                       (q121.run i)) q126 (Rep.reidx q116 q121) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q122 q127 q123 :);
                       have q129 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q128 :); have q156 := (fun (q130 : Reidx q121.stage) (q131 : (i : ShelfModel.Sample) → Atlas.Wind (q122 (q130.run i) (q111 (q121.run
                       (q130.run i))))) (q132 : Rep q130.stage q37 q131) => have q133 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q109 (q121.run (q130.run i)))
                       (@Transfer.Prog.models_empty q130.stage) (Rep.reidx (Rep.reidx q110 q121) q130) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q111 (q121.run (q130.run i))) q133 (Rep.reidx
                       (Rep.reidx q112 q121) q130) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q113 (q121.run (q130.run i))) q134 (Rep.reidx (Rep.reidx q114 q121) q130) :);
                       have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q115 (q121.run (q130.run i))) q135 (Rep.reidx (Rep.reidx q116 q121) q130) :); have q137 := (Transfer.Prog.models_push _ (fun ρ =>
                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q122 (q130.run i)) q136 (@Rep.reidx _ q18 _ q19 q122 q123 q130) :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                       (ρ.2 ρ.1.1.1.2)) _ _ q137 :); have q155 := (fun (q139 : Reidx q130.stage) (q140 : (i : ShelfModel.Sample) → Atlas.Wind (q122 (q130.run (q139.run i)) (q111 (q121.run (q130.run (q139.run i))))))
                       (q141 : Rep q139.stage q26 q140) => have q142 := (Rep.reidx (Rep.reidx (Rep.reidx q114 q121) q130) q139 :); have q143 := (Rep.reidx (Rep.reidx (Rep.reidx q110 q121) q130) q139 :);
                       have q144 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q109 (q121.run (q130.run (q139.run i)))) (@Transfer.Prog.models_empty q139.stage) q143 :);
                       have q145 := (Rep.reidx (Rep.reidx (Rep.reidx q112 q121) q130) q139 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q111 (q121.run (q130.run (q139.run i)))) q144 q145 :);
                       have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q113 (q121.run (q130.run (q139.run i)))) q146 q142 :); have q148 := (Rep.reidx (Rep.reidx (Rep.reidx q116 q121) q130) q139 :);
                       have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q115 (q121.run (q130.run (q139.run i)))) q147 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ =>
                       (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q122 (q130.run (q139.run i))) q149 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q122 q123 q130) q139) :);
                       have q151 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ q37 _ (fun i => q131 (q139.run i)) q150 (@Rep.reidx _ q30 _ q37 q131 q132 q139) :); have q152 := (Transfer.Prog.models_push _
                       (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q26 _ q140 q151 q141 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q150 :); have q154 := (@Transfer.Prog.fits q139.stage
                       ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                       Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                       ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30
                       (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 (Transfer.Prog.push
                       ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
                       (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                       (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q37) q26) q30 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q109 (q121.run (q130.run (q139.run i)))⟩, q111
                       (q121.run (q130.run (q139.run i)))⟩, q113 (q121.run (q130.run (q139.run i)))⟩, q115 (q121.run (q130.run (q139.run i)))⟩, q122 (q130.run (q139.run i))⟩, q131 (q139.run i)⟩, q140 i⟩) q152 q153 :);
                       (Transfer.doneBase q139.stage _ q154 :) :); (Transfer.discharge _ _ q30 _ _ q138 q155 :) :); (Transfer.discharge _ _ q30 _ _ q129 q156 :) :); (Transfer.discharge _ _ q18 _ _ q120 q157 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type ℝ) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 Type ℕ) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _
                       (@Transfer.tr_std q108 Type Nat.Primes) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q108 (Type 1) StationField) q164 :) :); have q167 := (Transfer.Prog.rep_read _ _ _ _ _
                       (Transfer.doneClose _ _ q166) _ (@Transfer.Prog.models_push _ _ _ q30 _ q26 _ _ (@Transfer.Prog.models_push _ _ _ q30 _ q37 _ q39 q104 q40) (@Rep.reidx _ q30 _ q26 q28 q29 q38)) :);
                       (Transfer.tr_eq _ _ _ _ _ _ q107 q167 :) :); (@Transfer.tr_all q27.stage q30 (fun i => Atlas.Wind (q16 (q27.run i) (q4 (q15.run (q27.run i))))) (fun b => q26 * b = b * q26) (fun i b => Atlas.Wind.mul
                       (q28 i) b = Atlas.Wind.mul b (q28 i)) q36 q168 :) :); have q171 := (Transfer.tr_all q30 _ (fun a => ∀ (b : Wind z p), a * b = b * a) (fun i a => ∀ (b : Atlas.Wind (q16 i (q4
                       (q15.run i)))), Atlas.Wind.mul a b = Atlas.Wind.mul b a) q25 q170 :); have q174 := (fun (q172 : ShelfModel.Sample) => @q0 (q2 (q15.run q172)) (q4 (q15.run q172)) (q6 (q15.run q172)) (q8 (q15.run q172)) (q16 q172) :);
                       (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q171 q174) :) :); (Transfer.discharge _ _ q18 _ _ q14 q176 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q177 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q181 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q183 :)
                     exact Transfer.doneClose _ _ q185); clear p instCommGroup; intro capture p capture capture capture); exact mul_comm
  inv_mul_cancel := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a : Atlas.Wind (capture_3 p)), Atlas.Wind.mul
                          (Atlas.Wind.inv a) a = Atlas.Wind.one from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1
                           let q10 := fixed ℝ
                           let q18 := atlases z
                           let q19 := maps z
                           let q30 := winds z p
                           have q175 := fun (q143 : ShelfModel.Stage) => have q173 := (fun (q144 : ShelfModel.Sample → StationField) (q145 : Rep q143 z.k q144) => have q152 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                             (fixed StationField) _ z.k _ q144 (@Transfer.Prog.models_empty q143) q145 :); have q171 := (fun (q146 : ShelfModel.Sample → Nat.Primes) (q147 : Rep q143 p q146) => have q169 := (fun
                             (q148 : ShelfModel.Sample → ℕ) (q149 : Rep q143 z.n q148) => have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q148 q152 q149 :); have q167 := (fun (q150 : ShelfModel.Sample → ℝ)
                             (q151 : Rep q143 z.bar q150) => have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q150 q153 q151 :); have q155 := (Transfer.Prog.rep_readType _ (fun ρ =>
                             (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q154 :); have q166 := (fun (q156 : Reidx q143) (q157 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q144 (q156.run i)) p (q148 (q156.run i)) (q150
                             (q156.run i))) (q158 : Rep q156.stage q19 q157) => have q159 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q144 (q156.run i))
                             (@Transfer.Prog.models_empty q156.stage) (Rep.reidx q145 q156) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q146 (q156.run i)) q159 (Rep.reidx q147 q156) :);
                             have q161 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q148 (q156.run i)) q160 (Rep.reidx q149 q156) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i =>
                             q150 (q156.run i)) q161 (Rep.reidx q151 q156) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q157 q162 q158 :);
                             have q164 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q163 :); have q165 := (@Transfer.Prog.fits q156.stage
                             ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind.one)
                             (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                             ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q30 (fun i =>
                             ⟨⟨⟨⟨⟨PUnit.unit, q144 (q156.run i)⟩, q146 (q156.run i)⟩, q148 (q156.run i)⟩, q150 (q156.run i)⟩, q157 i⟩) q163 q164 :); (Transfer.doneBase q156.stage _ q165 :) :);
                             (Transfer.discharge _ _ q18 _ _ q155 q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143 Type ℝ) q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143 Type ℕ) q169 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143 Type Nat.Primes) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q143 (Type 1) StationField) q173 :)
                           have q192 := fun (q1 : ShelfModel.Stage) => have q190 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                             (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q188 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q186 := (fun (q6 : ShelfModel.Sample → ℕ)
                             (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q184 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                             have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q183 := (fun
                             (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _
                             (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ =>
                             Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :);
                             have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                             (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q177 := (fun (q26 : Wind z p)
                             (q27 : Reidx q15.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Wind (q16 (q27.run i) (q4 (q15.run (q27.run i))))) (q29 : Rep q27.stage q26 q28) => have q89 := (fun (q31 : ShelfModel.Stage) => have q87 := (fun
                             (q32 : ShelfModel.Sample → StationField) (q33 : Rep q31 z.k q32) => have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q32 (@Transfer.Prog.models_empty q31) q33 :);
                             have q85 := (fun (q34 : ShelfModel.Sample → Nat.Primes) (q35 : Rep q31 p q34) => have q83 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 z.n q36) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                             (fixed ℕ) _ z.n _ q36 q40 q37 :); have q81 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q31 z.bar q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q38 q41 q39 :);
                             have q43 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q42 :); have q80 := (fun (q44 : Reidx q31) (q45 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q32
                             (q44.run i)) p (q36 (q44.run i)) (q38 (q44.run i))) (q46 : Rep q44.stage q19 q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run i))
                             (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q33 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run i)) q47 (Rep.reidx q35 q44) :);
                             have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run i)) q48 (Rep.reidx q37 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38
                             (q44.run i)) q49 (Rep.reidx q39 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q45 q50 q46 :); have q52 := (Transfer.Prog.rep_readType _
                             (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q79 := (fun (q53 : Reidx q44.stage) (q54 : (i : ShelfModel.Sample) → Atlas.Wind (q45 (q53.run i) (q34 (q44.run (q53.run i)))))
                             (q55 : Rep q53.stage q26⁻¹ q54) => have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage)
                             (Rep.reidx (Rep.reidx q33 q44) q53) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run (q53.run i))) q56 (Rep.reidx (Rep.reidx q35 q44) q53) :);
                             have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run (q53.run i))) q57 (Rep.reidx (Rep.reidx q37 q44) q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
                             ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run i))) q58 (Rep.reidx (Rep.reidx q39 q44) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _
                             (fun i => q45 (q53.run i)) q59 (@Rep.reidx _ q18 _ q19 q45 q46 q53) :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q60 :); have q78 := (fun (q62 : Reidx q53.stage)
                             (q63 : (i : ShelfModel.Sample) → Atlas.Wind (q45 (q53.run (q62.run i)) (q34 (q44.run (q53.run (q62.run i)))))) (q64 : Rep q62.stage q26 q63) => have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q37 q44) q53) q62 :);
                             have q66 := (Rep.reidx (Rep.reidx (Rep.reidx q33 q44) q53) q62 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run (q53.run (q62.run i))))
                             (@Transfer.Prog.models_empty q62.stage) q66 :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q35 q44) q53) q62 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34
                             (q44.run (q53.run (q62.run i)))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run (q53.run (q62.run i)))) q69 q65 :); have q71 := (Rep.reidx (Rep.reidx
                             (Rep.reidx q39 q44) q53) q62 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run (q62.run i)))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                             (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q45 (q53.run (q62.run i))) q72 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q45 q46 q53) q62) :);
                             have q74 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ (q26⁻¹) _ (fun i => q54 (q62.run i)) q73 (@Rep.reidx _ q30 _ _ q54 q55 q62) :); have q75 := (Transfer.Prog.models_push _
                             (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q26 _ q63 q74 q64 :); have q76 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q73 :); have q77 := (@Transfer.Prog.fits q62.stage
                             ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
                             (fun ρ => Atlas.Wind (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push
                             ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30
                             (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 (Transfer.Prog.push
                             ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                             ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q26⁻¹) q26) q30 (fun i =>
                             ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q32 (q44.run (q53.run (q62.run i)))⟩, q34 (q44.run (q53.run (q62.run i)))⟩, q36 (q44.run (q53.run (q62.run i)))⟩, q38 (q44.run (q53.run (q62.run i)))⟩, q45 (q53.run (q62.run i))⟩, q54
                             (q62.run i)⟩, q63 i⟩) q75 q76 :); (Transfer.doneBase q62.stage _ q77 :) :); (Transfer.discharge _ _ q30 _ _ q61 q78 :) :); (Transfer.discharge _ _ q30 _ _ q52 q79 :) :);
                             (Transfer.discharge _ _ q18 _ _ q43 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℝ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q83 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Nat.Primes) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) StationField) q87 :) :);
                             have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q15) q27) :);
                             have q91 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q27.run i))) q90 (Rep.reidx (Rep.reidx q5 q15) q27) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                             (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q27.run i))) q91 (Rep.reidx (Rep.reidx q7 q15) q27) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q27.run i))) q92
                             (Rep.reidx (Rep.reidx q9 q15) q27) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q27.run i)) q93
                             (@Rep.reidx _ q18 _ q19 q16 q17 q27) :); have q138 := (fun (q95 : ShelfModel.Stage) => have q136 := (fun (q96 : ShelfModel.Sample → StationField) (q97 : Rep q95 z.k q96) =>
                             have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q96 (@Transfer.Prog.models_empty q95) q97 :); have q134 := (fun (q98 : ShelfModel.Sample → Nat.Primes)
                             (q99 : Rep q95 p q98) => have q132 := (fun (q100 : ShelfModel.Sample → ℕ) (q101 : Rep q95 z.n q100) => have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q100 q104 q101 :);
                             have q130 := (fun (q102 : ShelfModel.Sample → ℝ) (q103 : Rep q95 z.bar q102) => have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q102 q105 q103 :); have q107 := (Transfer.Prog.rep_readType _
                             (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q106 :); have q129 := (fun (q108 : Reidx q95) (q109 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q96 (q108.run i)) p (q100 (q108.run i)) (q102
                             (q108.run i))) (q110 : Rep q108.stage q19 q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q96 (q108.run i))
                             (@Transfer.Prog.models_empty q108.stage) (Rep.reidx q97 q108) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q98 (q108.run i)) q111 (Rep.reidx q99 q108) :);
                             have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q100 (q108.run i)) q112 (Rep.reidx q101 q108) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i =>
                             q102 (q108.run i)) q113 (Rep.reidx q103 q108) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q109 q114 q110 :);
                             have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q115 :); have q128 := (fun (q117 : Reidx q108.stage) (q118 : (i : ShelfModel.Sample) → Atlas.Wind (q109 (q117.run i) (q98
                             (q108.run (q117.run i))))) (q119 : Rep q117.stage q26 q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q96 (q108.run (q117.run i)))
                             (@Transfer.Prog.models_empty q117.stage) (Rep.reidx (Rep.reidx q97 q108) q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q98 (q108.run (q117.run i))) q120
                             (Rep.reidx (Rep.reidx q99 q108) q117) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q100 (q108.run (q117.run i))) q121 (Rep.reidx (Rep.reidx q101 q108) q117) :);
                             have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q102 (q108.run (q117.run i))) q122 (Rep.reidx (Rep.reidx q103 q108) q117) :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
                             (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q109 (q117.run i)) q123 (@Rep.reidx _ q18 _ q19 q109 q110 q117) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind
                             (ρ.2 ρ.1.1.1.2)) q30 _ q26 _ q118 q124 q119 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q124 :); have q127 := (@Transfer.Prog.fits q117.stage
                             ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
                             (fun ρ => Atlas.Wind.inv ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind
                             (ρ.2 ρ.1.1.1.2)) q30 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
                             ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q26) q30 (fun i =>
                             ⟨⟨⟨⟨⟨⟨PUnit.unit, q96 (q108.run (q117.run i))⟩, q98 (q108.run (q117.run i))⟩, q100 (q108.run (q117.run i))⟩, q102 (q108.run (q117.run i))⟩, q109 (q117.run i)⟩, q118 i⟩) q125 q126 :);
                             (Transfer.doneBase q117.stage _ q127 :) :); (Transfer.discharge _ _ q30 _ _ q116 q128 :) :); (Transfer.discharge _ _ q18 _ _ q107 q129 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q95 Type ℝ) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℕ) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type Nat.Primes) q134 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) StationField) q136 :) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q138) _
                             (@Transfer.Prog.models_push _ _ _ q30 _ q26 _ q28 q94 q29) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) q30 _ (q26⁻¹) _ (fun i => Atlas.Wind.inv (q28 i)) q94 q139 :);
                             have q141 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q26 _ q28 q140 q29 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q89) _ q141 :);
                             have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q175) _ q94 :); (Transfer.tr_eq _ _ _ _ _ _ q142 q176 :) :); have q178 := (@Transfer.tr_all q15.stage q30 (fun i => Atlas.Wind (q16 i (q4
                             (q15.run i)))) (fun a => a⁻¹ * a = 1) (fun i a => Atlas.Wind.mul (Atlas.Wind.inv a) a = Atlas.Wind.one) q25 q177 :); have q181 := (fun (q179 : ShelfModel.Sample) => @q0 (q2 (q15.run q179)) (q4 (q15.run q179))
                             (q6 (q15.run q179)) (q8 (q15.run q179)) (q16 q179) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q178 q181) :) :); (Transfer.discharge _ _ q18 _ _ q14 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _
                             (@Transfer.tr_std q1 Type ℝ) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q188 :) :);
                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q190 :)
                           exact Transfer.doneClose _ _ q192); clear p instCommGroup; intro capture p capture capture capture); exact inv_mul_cancel

def pen (a : z.Wind p) : z.Pen p := Transfer.Prog.read ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Atlas.Wind ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.Rod ((delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2)) (fun ρ => Atlas.Wind.pen (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Atlas.Wind
  ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
  (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) (delta% z.toSettings.12)) a) (rods z p z.L z.L) (by
                                        (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1
                                         have q51 := fun (q1 : ShelfModel.Stage) => have q49 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                           (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q47 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q45 := (fun (q6 : ShelfModel.Sample → ℕ)
                                           (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q43 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                           have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :);
                                           have q42 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) =>
                                           have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
                                           have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                           (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :);
                                           have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q41 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Atlas.Wind (q15 (q23.run i) (q4 (q14.run (q23.run i)))))
                                           (q25 : Rep q23.stage a q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i)))
                                           (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q28
                                           (Rep.reidx (Rep.reidx q5 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q23.run i))) q29 (Rep.reidx (Rep.reidx q7 q14) q23) :);
                                           have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q30 (Rep.reidx (Rep.reidx q9 q14) q23) :); have q32 := (Transfer.Prog.models_push _
                                           (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q23.run i)) q31 (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q39 := (fun
                                           (q26 : ShelfModel.Sample → Type) (q27 : Rep q23.stage z.L q26) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q26 q32 q27 :);
                                           have q34 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) _ a _ q24 q33 q25 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ z.L _ q26 q32 q27 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q26 q35 q27 :);
                                           have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q36 :); have q38 := (@Transfer.Prog.fits q23.stage
                                           ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                                           Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.Wind.pen ρ.2) (Transfer.Prog.push
                                           ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p)
                                           (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
                                           (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                           ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                           (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar)
                                           (maps z)) z.L) a) (rods z p z.L z.L) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q23.run i))⟩, q4 (q14.run (q23.run i))⟩, q6 (q14.run (q23.run i))⟩, q8 (q14.run (q23.run i))⟩, q15
                                           (q23.run i)⟩, q26 i⟩, q24 i⟩) q34 q37 :); (Transfer.doneBase q23.stage _ q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage (Type 1) Type) q39 :) :); (Transfer.discharge _ _
                                           (winds z p) _ _ q22 q41 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q43 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                           (@Transfer.tr_std q1 Type ℕ) q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q47 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q49 :)
                                         exact Transfer.doneClose _ _ q51))


variable (a b : z.Wind p)

lemma pen_mul : (a*b).pen = a.pen*b.pen := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (a b : Atlas.Wind (capture_3 p)), Eq (α := Atlas.Rod
     (capture_3 p) capture_4 capture_4) (Atlas.Wind.pen (Atlas.Wind.mul a b)) (Atlas.Rod.comp (Atlas.Wind.pen a) (Atlas.Wind.pen b)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q23 := z.L
      let q33 := winds z p
      let q77 := rods z p q23 q23
      have q94 := fun (q43 : ShelfModel.Stage) => have q92 := (fun (q44 : ShelfModel.Sample → StationField) (q45 : Rep q43 z.k q44) => have q52 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q44
        (@Transfer.Prog.models_empty q43) q45 :); have q90 := (fun (q46 : ShelfModel.Sample → Nat.Primes) (q47 : Rep q43 p q46) => have q88 := (fun (q48 : ShelfModel.Sample → ℕ) (q49 : Rep q43 z.n q48) =>
        have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q48 q52 q49 :); have q86 := (fun (q50 : ShelfModel.Sample → ℝ) (q51 : Rep q43 z.bar q50) => have q54 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q50 q53 q51 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q54 :); have q85 := (fun (q56 : Reidx q43)
        (q57 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q44 (q56.run i)) p (q48 (q56.run i)) (q50 (q56.run i))) (q58 : Rep q56.stage q20 q57) => have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q44 (q56.run i)) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q45 q56) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q46 (q56.run i)) q59 (Rep.reidx q47 q56) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q48 (q56.run i)) q60 (Rep.reidx q49 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q50 (q56.run i)) q61
        (Rep.reidx q51 q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q57 q62 q58 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
        (ρ.2 ρ.1.1.1.2)) _ _ q63 :); have q84 := (fun (q65 : Reidx q56.stage) (q66 : (i : ShelfModel.Sample) → Atlas.Wind (q57 (q65.run i) (q46 (q56.run (q65.run i))))) (q67 : Rep q65.stage (a * b) q66) =>
        have q70 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q44 (q56.run (q65.run i))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx q45 q56) q65) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q46 (q56.run (q65.run i))) q70 (Rep.reidx (Rep.reidx q47 q56) q65) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q48 (q56.run (q65.run i))) q71 (Rep.reidx (Rep.reidx q49 q56) q65) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q50 (q56.run (q65.run i))) q72 (Rep.reidx (Rep.reidx q51 q56) q65) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q57 (q65.run i)) q73 (@Rep.reidx _ q19 _ q20 q57 q58 q65) :); have q82 := (fun (q68 : ShelfModel.Sample → Type)
        (q69 : Rep q65.stage q23 q68) => have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q68 q74 q69 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 _
        (a * b) _ q66 q75 q67 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q68 q74 q69 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q68 q78 q69 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q79 :); have q81 := (@Transfer.Prog.fits q65.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.Wind.pen ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q23) (a * b)) q77 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q44 (q56.run (q65.run i))⟩, q46 (q56.run
        (q65.run i))⟩, q48 (q56.run (q65.run i))⟩, q50 (q56.run (q65.run i))⟩, q57 (q65.run i)⟩, q68 i⟩, q66 i⟩) q76 q80 :); (Transfer.doneBase q65.stage _ q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage
        (Type 1) Type) q82 :) :); (Transfer.discharge _ _ q33 _ _ q64 q84 :) :); (Transfer.discharge _ _ q19 _ _ q55 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type ℝ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q43 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 Type Nat.Primes) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q43 (Type 1) StationField) q92 :)
      have q160 := fun (q102 : ShelfModel.Stage) => have q158 := (fun (q103 : ShelfModel.Sample → StationField) (q104 : Rep q102 z.k q103) => have q111 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q103
        (@Transfer.Prog.models_empty q102) q104 :); have q156 := (fun (q105 : ShelfModel.Sample → Nat.Primes) (q106 : Rep q102 p q105) => have q154 := (fun (q107 : ShelfModel.Sample → ℕ) (q108 : Rep q102 z.n q107) =>
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q107 q111 q108 :); have q152 := (fun (q109 : ShelfModel.Sample → ℝ) (q110 : Rep q102 z.bar q109) => have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q109 q112 q110 :); have q114 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q113 :); have q151 := (fun (q115 : Reidx q102)
        (q116 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q103 (q115.run i)) p (q107 (q115.run i)) (q109 (q115.run i))) (q117 : Rep q115.stage q20 q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q103 (q115.run i)) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q104 q115) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q115.run i)) q118
        (Rep.reidx q106 q115) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q107 (q115.run i)) q119 (Rep.reidx q108 q115) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q109 (q115.run i)) q120 (Rep.reidx q110 q115) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q116 q121 q117 :);
        have q123 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q122 :); have q150 := (fun (q124 : Reidx q115.stage) (q125 : (i : ShelfModel.Sample) → Atlas.Wind (q116 (q124.run i) (q105 (q115.run
        (q124.run i))))) (q126 : Rep q124.stage a q125) => have q127 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q103 (q115.run (q124.run i))) (@Transfer.Prog.models_empty q124.stage) (Rep.reidx
        (Rep.reidx q104 q115) q124) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q115.run (q124.run i))) q127 (Rep.reidx (Rep.reidx q106 q115) q124) :);
        have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q107 (q115.run (q124.run i))) q128 (Rep.reidx (Rep.reidx q108 q115) q124) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q109 (q115.run (q124.run i))) q129 (Rep.reidx (Rep.reidx q110 q115) q124) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q116
        (q124.run i)) q130 (@Rep.reidx _ q19 _ q20 q116 q117 q124) :); have q132 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q131 :); have q149 := (fun (q133 : Reidx q124.stage)
        (q134 : (i : ShelfModel.Sample) → Atlas.Wind (q116 (q124.run (q133.run i)) (q105 (q115.run (q124.run (q133.run i)))))) (q135 : Rep q133.stage b q134) => have q136 := (Rep.reidx (Rep.reidx (Rep.reidx q108 q115) q124) q133 :);
        have q137 := (Rep.reidx (Rep.reidx (Rep.reidx q104 q115) q124) q133 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q103 (q115.run (q124.run (q133.run i))))
        (@Transfer.Prog.models_empty q133.stage) q137 :); have q139 := (Rep.reidx (Rep.reidx (Rep.reidx q106 q115) q124) q133 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q115.run
        (q124.run (q133.run i)))) q138 q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q107 (q115.run (q124.run (q133.run i)))) q140 q136 :); have q142 := (Rep.reidx (Rep.reidx
        (Rep.reidx q110 q115) q124) q133 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q109 (q115.run (q124.run (q133.run i)))) q141 q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q116 (q124.run (q133.run i))) q143 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q116 q117 q124) q133) :); have q145 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Wind (ρ.2 ρ.1.1.1.2)) q33 _ a _ (fun i => q125 (q133.run i)) q144 (@Rep.reidx _ q33 _ a q125 q126 q133) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 _ b _ q134 q145 q135 :);
        have q147 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q144 :); have q148 := (@Transfer.Prog.fits q133.stage
        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Wind
        (ρ.1.1.2 ρ.1.1.1.1.1.2)) (fun ρ => Atlas.Wind.mul ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind
        (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind
        (ρ.2 ρ.1.1.1.2)) q33 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) a) b) q33 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q103 (q115.run (q124.run (q133.run i)))⟩, q105 (q115.run
        (q124.run (q133.run i)))⟩, q107 (q115.run (q124.run (q133.run i)))⟩, q109 (q115.run (q124.run (q133.run i)))⟩, q116 (q124.run (q133.run i))⟩, q125 (q133.run i)⟩, q134 i⟩) q146 q147 :); (Transfer.doneBase q133.stage _ q148 :) :);
        (Transfer.discharge _ _ q33 _ _ q132 q149 :) :); (Transfer.discharge _ _ q33 _ _ q123 q150 :) :); (Transfer.discharge _ _ q19 _ _ q114 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 Type ℝ) q152 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 Type ℕ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 Type Nat.Primes) q156 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q102 (Type 1) StationField) q158 :)
      have q164 := @Rod.comp._proof_1 qi1 z p q23 q23 q23 (pen a) (pen b)
      have q215 := fun (q165 : ShelfModel.Stage) => have q213 := (fun (q166 : ShelfModel.Sample → StationField) (q167 : Rep q165 z.k q166) => have q174 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q166
        (@Transfer.Prog.models_empty q165) q167 :); have q211 := (fun (q168 : ShelfModel.Sample → Nat.Primes) (q169 : Rep q165 p q168) => have q209 := (fun (q170 : ShelfModel.Sample → ℕ) (q171 : Rep q165 z.n q170) =>
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q170 q174 q171 :); have q207 := (fun (q172 : ShelfModel.Sample → ℝ) (q173 : Rep q165 z.bar q172) => have q176 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q172 q175 q173 :); have q177 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q176 :); have q206 := (fun (q178 : Reidx q165)
        (q179 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q166 (q178.run i)) p (q170 (q178.run i)) (q172 (q178.run i))) (q180 : Rep q178.stage q20 q179) => have q181 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q166 (q178.run i)) (@Transfer.Prog.models_empty q178.stage) (Rep.reidx q167 q178) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q168 (q178.run i)) q181
        (Rep.reidx q169 q178) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q170 (q178.run i)) q182 (Rep.reidx q171 q178) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q172 (q178.run i)) q183 (Rep.reidx q173 q178) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q179 q184 q180 :);
        have q186 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q185 :); have q205 := (fun (q187 : Reidx q178.stage) (q188 : (i : ShelfModel.Sample) → Atlas.Wind (q179 (q187.run i) (q168 (q178.run
        (q187.run i))))) (q189 : Rep q187.stage a q188) => have q192 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q166 (q178.run (q187.run i))) (@Transfer.Prog.models_empty q187.stage) (Rep.reidx
        (Rep.reidx q167 q178) q187) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q168 (q178.run (q187.run i))) q192 (Rep.reidx (Rep.reidx q169 q178) q187) :);
        have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q170 (q178.run (q187.run i))) q193 (Rep.reidx (Rep.reidx q171 q178) q187) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q172 (q178.run (q187.run i))) q194 (Rep.reidx (Rep.reidx q173 q178) q187) :); have q196 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q179
        (q187.run i)) q195 (@Rep.reidx _ q19 _ q20 q179 q180 q187) :); have q203 := (fun (q190 : ShelfModel.Sample → Type) (q191 : Rep q187.stage q23 q190) => have q197 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q190 q196 q191 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 _ a _ q188 q197 q189 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q190 q196 q191 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q190 q199 q191 :); have q201 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q200 :); have q202 := (@Transfer.Prog.fits q187.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.Wind.pen ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q23) a) q77 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q166 (q178.run (q187.run i))⟩, q168 (q178.run
        (q187.run i))⟩, q170 (q178.run (q187.run i))⟩, q172 (q178.run (q187.run i))⟩, q179 (q187.run i)⟩, q190 i⟩, q188 i⟩) q198 q201 :); (Transfer.doneBase q187.stage _ q202 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q187.stage (Type 1) Type) q203 :) :); (Transfer.discharge _ _ q33 _ _ q186 q205 :) :); (Transfer.discharge _ _ q19 _ _ q177 q206 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 Type ℝ) q207 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 Type ℕ) q209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 Type Nat.Primes) q211 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 (Type 1) StationField) q213 :)
      have q271 := fun (q221 : ShelfModel.Stage) => have q269 := (fun (q222 : ShelfModel.Sample → StationField) (q223 : Rep q221 z.k q222) => have q230 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q222
        (@Transfer.Prog.models_empty q221) q223 :); have q267 := (fun (q224 : ShelfModel.Sample → Nat.Primes) (q225 : Rep q221 p q224) => have q265 := (fun (q226 : ShelfModel.Sample → ℕ) (q227 : Rep q221 z.n q226) =>
        have q231 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q226 q230 q227 :); have q263 := (fun (q228 : ShelfModel.Sample → ℝ) (q229 : Rep q221 z.bar q228) => have q232 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q228 q231 q229 :); have q233 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q232 :); have q262 := (fun (q234 : Reidx q221)
        (q235 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q222 (q234.run i)) p (q226 (q234.run i)) (q228 (q234.run i))) (q236 : Rep q234.stage q20 q235) => have q237 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q222 (q234.run i)) (@Transfer.Prog.models_empty q234.stage) (Rep.reidx q223 q234) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q224 (q234.run i)) q237
        (Rep.reidx q225 q234) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q226 (q234.run i)) q238 (Rep.reidx q227 q234) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q228 (q234.run i)) q239 (Rep.reidx q229 q234) :); have q241 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q235 q240 q236 :);
        have q242 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q241 :); have q261 := (fun (q243 : Reidx q234.stage) (q244 : (i : ShelfModel.Sample) → Atlas.Wind (q235 (q243.run i) (q224 (q234.run
        (q243.run i))))) (q245 : Rep q243.stage b q244) => have q248 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q222 (q234.run (q243.run i))) (@Transfer.Prog.models_empty q243.stage) (Rep.reidx
        (Rep.reidx q223 q234) q243) :); have q249 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q224 (q234.run (q243.run i))) q248 (Rep.reidx (Rep.reidx q225 q234) q243) :);
        have q250 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q226 (q234.run (q243.run i))) q249 (Rep.reidx (Rep.reidx q227 q234) q243) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q228 (q234.run (q243.run i))) q250 (Rep.reidx (Rep.reidx q229 q234) q243) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q235
        (q243.run i)) q251 (@Rep.reidx _ q19 _ q20 q235 q236 q243) :); have q259 := (fun (q246 : ShelfModel.Sample → Type) (q247 : Rep q243.stage q23 q246) => have q253 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q246 q252 q247 :); have q254 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 _ b _ q244 q253 q245 :); have q255 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q246 q252 q247 :); have q256 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q246 q255 q247 :); have q257 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q256 :); have q258 := (@Transfer.Prog.fits q243.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.Wind.pen ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) q33 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q23) b) q77 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q222 (q234.run (q243.run i))⟩, q224 (q234.run
        (q243.run i))⟩, q226 (q234.run (q243.run i))⟩, q228 (q234.run (q243.run i))⟩, q235 (q243.run i)⟩, q246 i⟩, q244 i⟩) q254 q257 :); (Transfer.doneBase q243.stage _ q258 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q243.stage (Type 1) Type) q259 :) :); (Transfer.discharge _ _ q33 _ _ q242 q261 :) :); (Transfer.discharge _ _ q19 _ _ q233 q262 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 Type ℝ) q263 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 Type ℕ) q265 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 Type Nat.Primes) q267 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 (Type 1) StationField) q269 :)
      have q293 := fun (q1 : ShelfModel.Stage) => have q291 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q289 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q287 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q285 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q284 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q24 (Rep.reidx q6 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q25
        (Rep.reidx q8 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q26 (Rep.reidx q10 q16) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q27 q18 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q28 :); have q282 := (fun (q21 : ShelfModel.Sample → Type)
        (q22 : Rep q16.stage q23 q21) => have q281 := (fun (q30 : Reidx q16.stage) (q31 : (i : ShelfModel.Sample) → Atlas.Wind (q17 (q30.run i) (q5 (q16.run (q30.run i))))) (q32 : Rep q30.stage a q31) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q16) q30) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q30.run i))) q34 (Rep.reidx (Rep.reidx q6 q16) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q30.run i))) q35
        (Rep.reidx (Rep.reidx q8 q16) q30) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q10 q16) q30) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q30.run i)) q37 (@Rep.reidx _ q19 _ q20 q17 q18 q30) :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
        (ρ.2 ρ.1.1.1.2)) _ _ q38 :); have q280 := (fun (q40 : Reidx q30.stage) (q41 : (i : ShelfModel.Sample) → Atlas.Wind (q17 (q30.run (q40.run i)) (q5 (q16.run (q30.run (q40.run i)))))) (q42 : Rep q40.stage b q41) =>
        have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q30.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q30) q40) :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q30.run (q40.run i)))) q95 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q30) q40) :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q30.run (q40.run i)))) q96 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q30) q40) :); have q98 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q30) q40 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q30.run (q40.run i)))) q97 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q30.run (q40.run i))) q99 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q30) q40) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ (fun i => q21 (q30.run (q40.run i))) q100 (Rep.reidx (Rep.reidx q22 q30) q40) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q160) _
        (@Transfer.Prog.models_push _ _ _ q33 _ b _ q41 (@Transfer.Prog.models_push _ _ _ q33 _ a _ _ q100 (@Rep.reidx _ q33 _ a q31 q32 q40)) q42) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind
        (ρ.1.2 ρ.1.1.1.1.2)) q33 _ (a * b) _ (fun i => Atlas.Wind.mul (q31 (q40.run i)) (q41 i)) q101 q161 :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _ q162 :);
        have q216 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q215) _ (@Transfer.Prog.models_push _ _ _ q33 _ a _ _ q101 (@Rep.reidx _ q33 _ a q31 q32 q40)) :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q30.run (q40.run i))) q100 (Rep.reidx (Rep.reidx q22 q30) q40) :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q30.run
        (q40.run i))) q217 (Rep.reidx (Rep.reidx q22 q30) q40) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q30.run (q40.run i))) q218 (Rep.reidx (Rep.reidx q22 q30) q40) :);
        have q220 := (@Transfer.Prog.models_push q40.stage ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Type) (fun ρ =>
        Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) q77 (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type)
        (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q23) q23) q23) (pen a) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q30.run (q40.run i)))⟩, q5
        (q16.run (q30.run (q40.run i)))⟩, q7 (q16.run (q30.run (q40.run i)))⟩, q9 (q16.run (q30.run (q40.run i)))⟩, q17 (q30.run (q40.run i))⟩, q21 (q30.run (q40.run i))⟩, q21 (q30.run (q40.run i))⟩, q21 (q30.run (q40.run i))⟩) (fun i =>
        Atlas.Wind.pen (q31 (q40.run i))) q219 q216 :); have q272 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q271) _ (@Transfer.Prog.models_push _ _ _ q33 _ b _ q41 q101 q42) :);
        have q273 := (@Transfer.Prog.models_push q40.stage
        ((ρ : (_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Type) × Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2)
        (fun ρ => Atlas.Rod (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) q77 (Transfer.Prog.push
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) q77
        (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) q23) q23) q23) (pen a)) (pen b) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q30.run (q40.run i)))⟩, q5 (q16.run (q30.run (q40.run i)))⟩, q7 (q16.run (q30.run
        (q40.run i)))⟩, q9 (q16.run (q30.run (q40.run i)))⟩, q17 (q30.run (q40.run i))⟩, q21 (q30.run (q40.run i))⟩, q21 (q30.run (q40.run i))⟩, q21 (q30.run (q40.run i))⟩, Atlas.Wind.pen (q31 (q40.run i))⟩) (fun i => Atlas.Wind.pen
        (q41 i)) q220 q272 :); have q274 := (Transfer.tr_eq _ _ (pen (a * b)) (pen a * pen b) _ _ q163 (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q273) :);
        have q278 : (∀ (q275 : ShelfModel.Sample), Eq (α := Atlas.Rod (k₀ := q2 (q16.run (q30.run (q40.run q275)))) (p := q5 (q16.run (q30.run (q40.run q275)))) (q17 (q30.run (q40.run q275)) (q5 (q16.run (q30.run (q40.run q275))))) (q21
          (q30.run (q40.run q275))) (q21 (q30.run (q40.run q275)))) (Atlas.Wind.pen (Atlas.Wind.mul (q31 (q40.run q275)) (q41 q275))) (Atlas.Rod.comp (Atlas.Wind.pen (q31 (q40.run q275))) (Atlas.Wind.pen (q41 q275)))) := (fun
        (q275 : ShelfModel.Sample) => let q276 := (q16.run (q30.run (q40.run q275)) :); (@q0 (q2 q276) (q5 q276) (q7 q276) (q9 q276) (q17 (q30.run (q40.run q275))) (q21 (q30.run (q40.run q275))) (q31 (q40.run q275)) (q41 q275) :) :);
        (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q274 q278) :) :); (Transfer.discharge _ _ q33 _ _ q39 q280 :) :); (Transfer.discharge _ _ q33 _ _ q29 q281 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage
        (Type 1) Type) q282 :) :); (Transfer.discharge _ _ q19 _ _ q15 q284 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q285 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q287 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q289 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q291 :)
      exact Transfer.doneClose _ _ q293); clear p a b pen_mul; intro capture p capture capture capture capture a b)
  funext c; apply LinearMap.ext; intro x
  exact mul_smul (a c : c.P.F) (b c : c.P.F) x
lemma pen_one : (1 : z.Wind p).pen = 1 := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type), Eq (α := Atlas.Rod (capture_3 p) capture_4 capture_4)
     (Atlas.Wind.pen Atlas.Wind.one) Atlas.Rod.id from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      have q70 := fun (q20 : ShelfModel.Stage) => have q68 := (fun (q21 : ShelfModel.Sample → StationField) (q22 : Rep q20 z.k q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q21
        (@Transfer.Prog.models_empty q20) q22 :); have q66 := (fun (q23 : ShelfModel.Sample → Nat.Primes) (q24 : Rep q20 p q23) => have q64 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q20 z.n q25) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q25 q29 q26 :); have q62 := (fun (q27 : ShelfModel.Sample → ℝ) (q28 : Rep q20 z.bar q27) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q27 q30 q28 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q31 :); have q61 := (fun (q33 : Reidx q20)
        (q34 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q21 (q33.run i)) p (q25 (q33.run i)) (q27 (q33.run i))) (q35 : Rep q33.stage (maps z) q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q21 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q22 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q23 (q33.run i)) q36
        (Rep.reidx q24 q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q25 (q33.run i)) q37 (Rep.reidx q26 q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q27 (q33.run i)) q38 (Rep.reidx q28 q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q34 q39 q35 :); have q41 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q60 := (fun (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Wind (q34 (q42.run i) (q23 (q33.run (q42.run i))))) (q44 : @Rep q42.stage (winds z p) (fun i =>
        Atlas.Wind (q34 (q42.run i) (q23 (q33.run (q42.run i))))) 1 q43) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q21 (q33.run (q42.run i)))
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q22 q33) q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q23 (q33.run (q42.run i))) q47 (Rep.reidx
        (Rep.reidx q24 q33) q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q25 (q33.run (q42.run i))) q48 (Rep.reidx (Rep.reidx q26 q33) q42) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ z.bar _ (fun i => q27 (q33.run (q42.run i))) q49 (Rep.reidx (Rep.reidx q28 q33) q42) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i =>
        q34 (q42.run i)) q50 (@Rep.reidx _ q17 _ _ q34 q35 q42) :); have q58 := (fun (q45 : ShelfModel.Sample → Type) (q46 : Rep q42.stage z.L q45) => have q52 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q45 q51 q46 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) _ 1 _ q43 q52 q44 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q45 q51 q46 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q45 q54 q46 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q55 :); have q57 := (@Transfer.Prog.fits q42.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.Wind.pen ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) z.L) 1) (rods z p z.L z.L) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q21 (q33.run
        (q42.run i))⟩, q23 (q33.run (q42.run i))⟩, q25 (q33.run (q42.run i))⟩, q27 (q33.run (q42.run i))⟩, q34 (q42.run i)⟩, q45 i⟩, q43 i⟩) q53 q56 :); (Transfer.doneBase q42.stage _ q57 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q42.stage (Type 1) Type) q58 :) :); (Transfer.discharge _ _ (winds z p) _ _ q41 q60 :) :); (Transfer.discharge _ _ q17 _ _ q32 q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q62 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℕ) q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Nat.Primes) q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) StationField) q68 :)
      have q109 := fun (q77 : ShelfModel.Stage) => have q107 := (fun (q78 : ShelfModel.Sample → StationField) (q79 : Rep q77 z.k q78) => have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q78
        (@Transfer.Prog.models_empty q77) q79 :); have q105 := (fun (q80 : ShelfModel.Sample → Nat.Primes) (q81 : Rep q77 p q80) => have q103 := (fun (q82 : ShelfModel.Sample → ℕ) (q83 : Rep q77 z.n q82) =>
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q82 q86 q83 :); have q101 := (fun (q84 : ShelfModel.Sample → ℝ) (q85 : Rep q77 z.bar q84) => have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q84 q87 q85 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q88 :); have q100 := (fun (q90 : Reidx q77)
        (q91 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q78 (q90.run i)) p (q82 (q90.run i)) (q84 (q90.run i))) (q92 : Rep q90.stage (maps z) q91) => have q93 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q78 (q90.run i)) (@Transfer.Prog.models_empty q90.stage) (Rep.reidx q79 q90) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q80 (q90.run i)) q93
        (Rep.reidx q81 q90) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q82 (q90.run i)) q94 (Rep.reidx q83 q90) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q84 (q90.run i)) q95 (Rep.reidx q85 q90) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q91 q96 q92 :); have q98 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q97 :); have q99 := (@Transfer.Prog.fits q90.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
        Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind.one) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (winds z p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q78 (q90.run i)⟩, q80
        (q90.run i)⟩, q82 (q90.run i)⟩, q84 (q90.run i)⟩, q91 i⟩) q97 q98 :); (Transfer.doneBase q90.stage _ q99 :) :); (Transfer.discharge _ _ q17 _ _ q89 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q77 Type ℝ) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 Type Nat.Primes) q105 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q77 (Type 1) StationField) q107 :)
      have q129 := fun (q1 : ShelfModel.Stage) => have q127 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q125 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q123 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q121 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q120 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q71 (Rep.reidx q5 q14) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q72 (Rep.reidx q7 q14) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q73 (Rep.reidx q9 q14) :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q74 q16 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q109) _ q75 :); have q118 := (fun (q18 : ShelfModel.Sample → Type)
        (q19 : Rep q14.stage z.L q18) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q18 q75 q19 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
        (winds z p) _ 1 _ (fun i => Atlas.Wind.one) q76 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q111 :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.id._proof_1 qi1 z p z.L) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ q18 q75 q19) :); have q116 := (fun (q114 : ShelfModel.Sample) => @q0 (q2 (q14.run q114)) (q4 (q14.run q114)) (q6 (q14.run q114)) (q8 (q14.run q114)) (q15 q114) (q18 q114) :);
        have q117 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (pen 1) 1 _ _ q112 q113) q116 :); (Transfer.doneBase q14.stage _ q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q118 :) :);
        (Transfer.discharge _ _ q17 _ _ q13 q120 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q123 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q127 :)
      exact Transfer.doneClose _ _ q129); clear p pen_one; intro capture p capture capture capture capture)
  funext c; apply LinearMap.ext; intro x
  exact one_smul c.P.F x

lemma comm (r : z.Pen p) : a.pen*r = r*a.pen := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (a : Atlas.Wind (capture_3 p)) (r : Atlas.Rod
     (capture_3 p) capture_4 capture_4), Atlas.Rod.comp (Atlas.Wind.pen a) r = Atlas.Rod.comp r (Atlas.Wind.pen a) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      let q20 := z.L
      let q41 := rods z p q20 q20
      have q100 := fun (q50 : ShelfModel.Stage) => have q98 := (fun (q51 : ShelfModel.Sample → StationField) (q52 : Rep q50 z.k q51) => have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q51
        (@Transfer.Prog.models_empty q50) q52 :); have q96 := (fun (q53 : ShelfModel.Sample → Nat.Primes) (q54 : Rep q50 p q53) => have q94 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q50 z.n q55) =>
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q55 q59 q56 :); have q92 := (fun (q57 : ShelfModel.Sample → ℝ) (q58 : Rep q50 z.bar q57) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q57 q60 q58 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q61 :); have q91 := (fun (q63 : Reidx q50)
        (q64 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q51 (q63.run i)) p (q55 (q63.run i)) (q57 (q63.run i))) (q65 : Rep q63.stage (maps z) q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q51 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q52 q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q53 (q63.run i)) q66
        (Rep.reidx q54 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q55 (q63.run i)) q67 (Rep.reidx q56 q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q57 (q63.run i)) q68 (Rep.reidx q58 q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q64 q69 q65 :); have q71 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q70 :); have q90 := (fun (q72 : Reidx q63.stage) (q73 : (i : ShelfModel.Sample) → Atlas.Wind (q64 (q72.run i) (q53 (q63.run (q72.run i))))) (q74 : Rep q72.stage a q73) =>
        have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q51 (q63.run (q72.run i))) (@Transfer.Prog.models_empty q72.stage) (Rep.reidx (Rep.reidx q52 q63) q72) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q53 (q63.run (q72.run i))) q77 (Rep.reidx (Rep.reidx q54 q63) q72) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q55 (q63.run (q72.run i))) q78 (Rep.reidx (Rep.reidx q56 q63) q72) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q57 (q63.run (q72.run i))) q79 (Rep.reidx
        (Rep.reidx q58 q63) q72) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q64 (q72.run i)) q80 (@Rep.reidx _ q17 _ _ q64 q65 q72) :); have q88 := (fun
        (q75 : ShelfModel.Sample → Type) (q76 : Rep q72.stage q20 q75) => have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q75 q81 q76 :); have q83 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) _ a _ q73 q82 q74 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ q75 q81 q76 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ q75 q84 q76 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q85 :); have q87 := (@Transfer.Prog.fits q72.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.Wind.pen ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
        (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q20) a) q41 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q51 (q63.run (q72.run i))⟩, q53
        (q63.run (q72.run i))⟩, q55 (q63.run (q72.run i))⟩, q57 (q63.run (q72.run i))⟩, q64 (q72.run i)⟩, q75 i⟩, q73 i⟩) q83 q86 :); (Transfer.doneBase q72.stage _ q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q72.stage
        (Type 1) Type) q88 :) :); (Transfer.discharge _ _ (winds z p) _ _ q71 q90 :) :); (Transfer.discharge _ _ q17 _ _ q62 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℝ) q92 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type ℕ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 Type Nat.Primes) q96 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) StationField) q98 :)
      have q125 := fun (q1 : ShelfModel.Stage) => have q123 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q121 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q119 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q117 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q116 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q21 (Rep.reidx q5 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q22 (Rep.reidx q7 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q23 (Rep.reidx q9 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q24 q16 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q25 :); have q114 := (fun (q18 : ShelfModel.Sample → Type)
        (q19 : Rep q14.stage q20 q18) => have q113 := (fun (q27 : Reidx q14.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Wind (q15 (q27.run i) (q4 (q14.run (q27.run i))))) (q29 : Rep q27.stage a q28) =>
        have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx (Rep.reidx q3 q14) q27) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q27.run i))) q30 (Rep.reidx (Rep.reidx q5 q14) q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run (q27.run i))) q31 (Rep.reidx (Rep.reidx q7 q14) q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run i))) q32 (Rep.reidx (Rep.reidx q9 q14) q27) :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q27.run i)) q33 (@Rep.reidx _ q17 _ _ q15 q16 q27) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run i)) q34 (Rep.reidx q19 q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run i)) q35
        (Rep.reidx q19 q27) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q36 :); have q112 := (fun (q38 : Reidx q27.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Rod (q15 (q27.run
        (q38.run i)) (q4 (q14.run (q27.run (q38.run i))))) (q18 (q27.run (q38.run i))) (q18 (q27.run (q38.run i)))) (q40 : Rep q38.stage r q39) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
        (fun i => q2 (q14.run (q27.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q27) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
        (q14.run (q27.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q27) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q27.run (q38.run i)))) q43 (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q14) q27) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q27.run (q38.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q27) q38) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q27.run (q38.run i))) q45 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q27) q38) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run (q38.run i))) q46 (Rep.reidx (Rep.reidx q19 q27) q38) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run (q38.run i))) q47 (Rep.reidx (Rep.reidx q19 q27) q38) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q27.run
        (q38.run i))) q48 (Rep.reidx (Rep.reidx q19 q27) q38) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q100) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q46
        (Rep.reidx (Rep.reidx q19 q27) q38)) (@Rep.reidx _ _ _ a q28 q29 q38)) :); have q102 := (@Transfer.Prog.models_push q38.stage
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) q41
        (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q20) q20) q20) (pen a) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q27.run (q38.run i)))⟩, q4 (q14.run (q27.run (q38.run i)))⟩, q6 (q14.run (q27.run
        (q38.run i)))⟩, q8 (q14.run (q27.run (q38.run i)))⟩, q15 (q27.run (q38.run i))⟩, q18 (q27.run (q38.run i))⟩, q18 (q27.run (q38.run i))⟩, q18 (q27.run (q38.run i))⟩) (fun i => Atlas.Wind.pen (q28 (q38.run i))) q49 q101 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) q41 _ r _ q39 q102 q40 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.comp._proof_1 qi1 z p q20 q20 q20
        (pen a) r) _ q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.comp._proof_1 qi1 z p q20 q20 q20 r (pen a)) _ (@Transfer.Prog.models_push _ _ _ q41 _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q41 _ r _ q39 q49 q40) q101) :); have q106 := (Transfer.tr_eq _ _ (pen a * r) (r * pen a) _ _ q104 q105 :);
        have q110 : (∀ (q107 : ShelfModel.Sample), Atlas.Rod.comp (Atlas.Wind.pen (q28 (q38.run q107))) (q39 q107) = Atlas.Rod.comp (q39 q107) (Atlas.Wind.pen (q28 (q38.run q107)))) := (fun (q107 : ShelfModel.Sample) => let q108 := (q14.run
        (q27.run (q38.run q107)) :); (@q0 (q2 q108) (q4 q108) (q6 q108) (q8 q108) (q15 (q27.run (q38.run q107))) (q18 (q27.run (q38.run q107))) (q28 (q38.run q107)) (q39 q107) :) :); (Transfer.doneBase q38.stage _
        (Transfer.finish _ _ q106 q110) :) :); (Transfer.discharge _ _ q41 _ _ q37 q112 :) :); (Transfer.discharge _ _ (winds z p) _ _ q26 q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q114 :) :);
        (Transfer.discharge _ _ q17 _ _ q13 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q123 :)
      exact Transfer.doneClose _ _ q125); clear p a comm r; intro capture p capture capture capture capture a r); exact Atlas.Wind.comm ..

end Wind

abbrev Wind.blow (a : z.Wind p) (K : z.soil p) := a.pen.send K

scoped infixr:73 " ◃ " => Wind.blow

namespace Wind
variable (a b : z.Wind p) (K L : z.soil p) (r : z.Pen p)

lemma send (K) : a.pen.send K = a ◃ K := rfl
lemma mul : (a*b) ◃ K = a ◃ b ◃ K := by rw [blow,pen_mul,Rod.mul_send]
lemma one : 1 ◃ K = K := by rw [blow,pen_one,Rod.one_send]
lemma inv : a⁻¹ ◃ a ◃ K = K := by rw [← mul,inv_mul_cancel,one]
lemma inv' : a ◃ a⁻¹ ◃ K = K := by rw [← mul,mul_inv_cancel,one]

lemma mono : Monotone (blow a) := a.pen.send_mono
lemma le_iff : a ◃ K ≤ a ◃ L ↔ K ≤ L := by
  exact ⟨fun h => by simpa [inv] using (a⁻¹).mono h, fun h => a.mono h⟩


lemma le_left : a ◃ K ≤ L ↔ K ≤ a⁻¹ ◃ L := by rw [← a.le_iff K,a.inv']
lemma le_right : K ≤ a ◃ L ↔ a⁻¹ ◃ K ≤ L := by rw [← a.le_iff (a⁻¹ ◃ _),a.inv']

lemma pull : a.pen.pull K = a⁻¹ ◃ K := by
  apply eq_of_forall_le_iff; intro; rw [← le_left, ← send,Rod.adjoint]

lemma sup : a ◃ (K ⊔ L) = a ◃ K ⊔ a ◃ L := a.pen.send_sup ..
lemma inf : a ◃ (K ⊓ L) = a ◃ K ⊓ a ◃ L := by
  apply eq_of_forall_le_iff; intro; simp only [_root_.le_inf_iff,a.le_right]

lemma swap : a ◃ b ◃ K = b ◃ a ◃ K := by rw [← mul,mul_comm,mul]

lemma send_blow : r.send (a ◃ K) = a ◃ r.send K := by
  rw [← send, ← Rod.mul_send, ← comm,Rod.mul_send]
lemma pull_blow : r.pull (a ◃ K) = a ◃ r.pull K := by
  apply eq_of_forall_le_iff; intro; rw [← Rod.adjoint,le_right, ← send_blow,Rod.adjoint,
    ← le_right]
lemma sends : r.Sends (a ◃ K) (a ◃ L) ↔ r.Sends K L := by
  rw [← Rod.send_iff,send_blow,le_iff,Rod.send_iff]

lemma vol : z.vol (a ◃ K) (a ◃ L) = z.vol K L := by
  rw [← a.send L, ← Rod.vol,pull,inv]

end Wind

end Params
end OAI.NumberTheory.RankCircuits.Square
