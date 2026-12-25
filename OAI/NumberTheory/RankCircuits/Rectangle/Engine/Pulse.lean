-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Land
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Measure
public import OAI.NumberTheory.RankCircuits.Rectangle.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

namespace Cell
variable {z} (c : z.Cell p)

set_option maxHeartbeats 4000000 in
def lo := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip
  ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => ℝ) (fun ρ => (Atlas.Chip.cell (delta% ρ.2)).a) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ =>
  ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p)
  (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) (fixed ℝ) (by
              (set_option backward.isDefEq.respectTransparency false in
               rename_i qi1
               have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q37 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
                 have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q35 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                 (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q34 := (fun (q14 : Reidx q1)
                 (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                 (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                 (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :);
                 have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q33 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q23.run i) (q4 (q14.run (q23.run i)))))
                 (q25 : Rep q23.stage c q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                 (Rep.reidx q3 q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q14) q23) :);
                 have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                 (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q9 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _
                 (fun i => q15 (q23.run i)) q29 (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q24 q30 q25 :); have q32 := (Transfer.Prog.fits _ (fun ρ =>
                 ℝ) (fun ρ => (Atlas.Chip.cell ρ.2).a) _ (fixed ℝ) _ q31 (@Transfer.tr_std q23.stage Type ℝ) :); (Transfer.doneBase q23.stage _ q32 :) :); (Transfer.discharge _ _ (chip z p) _ _ q22 q33 :) :); (Transfer.discharge _ _
                 (atlases z) _ _ q13 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _
                 (@Transfer.tr_std q1 Type Nat.Primes) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q41 :)
               exact Transfer.doneClose _ _ q43))
def freq := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip
  ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => ℝ) (fun ρ => (Atlas.Chip.cell (delta% ρ.2)).b) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ =>
  ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p)
  (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q39 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q37 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q35 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q34 := (fun (q14 : Reidx q1)
                   (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                   (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                   (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :);
                   have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q33 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q23.run i) (q4 (q14.run
                   (q23.run i))))) (q25 : Rep q23.stage c q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
                   (Rep.reidx (Rep.reidx q3 q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q14) q23) :);
                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q9 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                   (maps z) _ (fun i => q15 (q23.run i)) q29 (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q24 q30 q25 :);
                   have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.Chip.cell ρ.2).b) _ (fixed ℝ) _ q31 (@Transfer.tr_std q23.stage Type ℝ) :); (Transfer.doneBase q23.stage _ q32 :) :); (Transfer.discharge _ _
                   (chip z p) _ _ q22 q33 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q41 :)
                 exact Transfer.doneClose _ _ q43))
def tick := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip
  ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => ℝ) (fun ρ => (Atlas.Chip.P (delta% ρ.2)).μ) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ =>
  ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p)
  (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) (fixed ℝ) (by
                (set_option backward.isDefEq.respectTransparency false in
                 rename_i qi1
                 have q43 := fun (q1 : ShelfModel.Stage) => have q41 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q39 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q37 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
                   have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q35 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q34 := (fun (q14 : Reidx q1)
                   (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                   (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                   (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :);
                   have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q33 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q23.run i) (q4 (q14.run
                   (q23.run i))))) (q25 : Rep q23.stage c q24) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage)
                   (Rep.reidx (Rep.reidx q3 q14) q23) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q26 (Rep.reidx (Rep.reidx q5 q14) q23) :);
                   have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q23.run i))) q27 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q9 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                   (maps z) _ (fun i => q15 (q23.run i)) q29 (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q24 q30 q25 :);
                   have q32 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.Chip.P ρ.2).μ) _ (fixed ℝ) _ q31 (@Transfer.tr_std q23.stage Type ℝ) :); (Transfer.doneBase q23.stage _ q32 :) :); (Transfer.discharge _ _
                   (chip z p) _ _ q22 q33 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q1 Type ℕ) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q41 :)
                 exact Transfer.doneClose _ _ q43))
def height (d : ℕˢ) : ℝˢ := d * c.tick / c.freq / z.n

lemma frequencies :
    1 ≤ c.lo ∧ c.lo ≤ c.freq ∧ c.freq = (1+z.dust p) * c.lo := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (c : Atlas.Chip (maps p)), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he;
     1 ≤ (Atlas.Chip.cell c).a ∧ (Atlas.Chip.cell c).a ≤ (Atlas.Chip.cell c).b ∧ (Atlas.Chip.cell c).b = (1 + Mesh.err (maps p).g) * (Atlas.Chip.cell c).a from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q27 := fixed ℝ
      let q53 := atlases z
      let q54 := maps z
      let q79 := chip z p
      have q123 := fun (q81 : ShelfModel.Stage) => have q121 := (fun (q82 : ShelfModel.Sample → StationField) (q83 : Rep q81 z.k q82) => have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q82
        (@Transfer.Prog.models_empty q81) q83 :); have q119 := (fun (q84 : ShelfModel.Sample → Nat.Primes) (q85 : Rep q81 p q84) => have q117 := (fun (q86 : ShelfModel.Sample → ℕ) (q87 : Rep q81 z.n q86) =>
        have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q86 q90 q87 :); have q115 := (fun (q88 : ShelfModel.Sample → ℝ) (q89 : Rep q81 z.bar q88) => have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ z.bar _ q88 q91 q89 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q92 :); have q114 := (fun (q94 : Reidx q81)
        (q95 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q82 (q94.run i)) p (q86 (q94.run i)) (q88 (q94.run i))) (q96 : Rep q94.stage q54 q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q82 (q94.run i)) (@Transfer.Prog.models_empty q94.stage) (Rep.reidx q83 q94) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q84 (q94.run i)) q97 (Rep.reidx q85 q94) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q86 (q94.run i)) q98 (Rep.reidx q87 q94) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q88 (q94.run i)) q99
        (Rep.reidx q89 q94) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q95 q100 q96 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) _ _ q101 :); have q113 := (fun (q103 : Reidx q94.stage) (q104 : (i : ShelfModel.Sample) → Atlas.Chip (q95 (q103.run i) (q84 (q94.run (q103.run i))))) (q105 : Rep q103.stage c q104) =>
        have q106 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q82 (q94.run (q103.run i))) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx (Rep.reidx q83 q94) q103) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q84 (q94.run (q103.run i))) q106 (Rep.reidx (Rep.reidx q85 q94) q103) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q86 (q94.run (q103.run i))) q107 (Rep.reidx (Rep.reidx q87 q94) q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q88 (q94.run (q103.run i))) q108 (Rep.reidx
        (Rep.reidx q89 q94) q103) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q95 (q103.run i)) q109 (@Rep.reidx _ q53 _ q54 q95 q96 q103) :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q79 _ c _ q104 q110 q105 :); have q112 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.Chip.cell ρ.2).a) _ q27 _ q111
        (@Transfer.tr_std q103.stage Type ℝ) :); (Transfer.doneBase q103.stage _ q112 :) :); (Transfer.discharge _ _ q79 _ _ q102 q113 :) :); (Transfer.discharge _ _ q53 _ _ q93 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q81 Type ℝ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type ℕ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 Type Nat.Primes) q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q81 (Type 1) StationField) q121 :)
      have q177 := fun (q135 : ShelfModel.Stage) => have q175 := (fun (q136 : ShelfModel.Sample → StationField) (q137 : Rep q135 z.k q136) => have q144 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q136
        (@Transfer.Prog.models_empty q135) q137 :); have q173 := (fun (q138 : ShelfModel.Sample → Nat.Primes) (q139 : Rep q135 p q138) => have q171 := (fun (q140 : ShelfModel.Sample → ℕ) (q141 : Rep q135 z.n q140) =>
        have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q140 q144 q141 :); have q169 := (fun (q142 : ShelfModel.Sample → ℝ) (q143 : Rep q135 z.bar q142) => have q146 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q27 _ z.bar _ q142 q145 q143 :); have q147 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q146 :); have q168 := (fun (q148 : Reidx q135)
        (q149 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q136 (q148.run i)) p (q140 (q148.run i)) (q142 (q148.run i))) (q150 : Rep q148.stage q54 q149) => have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q136 (q148.run i)) (@Transfer.Prog.models_empty q148.stage) (Rep.reidx q137 q148) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q138 (q148.run i)) q151
        (Rep.reidx q139 q148) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q140 (q148.run i)) q152 (Rep.reidx q141 q148) :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _
        (fun i => q142 (q148.run i)) q153 (Rep.reidx q143 q148) :); have q155 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q149 q154 q150 :);
        have q156 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q155 :); have q167 := (fun (q157 : Reidx q148.stage) (q158 : (i : ShelfModel.Sample) → Atlas.Chip (q149 (q157.run i) (q138 (q148.run
        (q157.run i))))) (q159 : Rep q157.stage c q158) => have q160 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q136 (q148.run (q157.run i))) (@Transfer.Prog.models_empty q157.stage) (Rep.reidx
        (Rep.reidx q137 q148) q157) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q138 (q148.run (q157.run i))) q160 (Rep.reidx (Rep.reidx q139 q148) q157) :);
        have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q140 (q148.run (q157.run i))) q161 (Rep.reidx (Rep.reidx q141 q148) q157) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _
        (fun i => q142 (q148.run (q157.run i))) q162 (Rep.reidx (Rep.reidx q143 q148) q157) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q149
        (q157.run i)) q163 (@Rep.reidx _ q53 _ q54 q149 q150 q157) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q79 _ c _ q158 q164 q159 :); have q166 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Atlas.Chip.cell ρ.2).b) _ q27 _ q165 (@Transfer.tr_std q157.stage Type ℝ) :); (Transfer.doneBase q157.stage _ q166 :) :); (Transfer.discharge _ _ q79 _ _ q156 q167 :) :); (Transfer.discharge _ _ q53 _ _ q147 q168 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q135 Type ℝ) q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q135 Type ℕ) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q135 Type Nat.Primes) q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q135 (Type 1) StationField) q175 :)
      have q181 := @instMulHy._proof_1 ℝ Real.instMul (1 + dust z p) (lo c)
      have q237 := fun (q1 : ShelfModel.Stage) => have q235 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q233 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q231 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q229 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q227 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q225 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) =>
        have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q223 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q221 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q219 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q18) q23 :); have q217 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q215 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25 (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q18) q23) q28 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run i)))))))) (@Transfer.Prog.models_empty q28.stage) q31 :);
        have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q28 :); have q213 := (fun (q34 : Reidx q28.stage)
        (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q12 (q14.run (q18.run (q23.run (q28.run (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q37 :);
        have q211 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q28) q34) q39 :);
        have q209 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))) => have q43 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46 (Rep.reidx q47 q41) :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q208 := (fun (q50 : Reidx q41.stage) (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run
        (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run (q41.run
        (q50.run i))))))) (q52 : Rep q50.stage q54 q51) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q206 := (fun (q55 : Reidx q50.stage)
        (q56 : ∀ (i : ShelfModel.Sample), q51 (q55.run i) = q51 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run
        (q39.run (q41.run (q50.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run
        (q41.run (q50.run (q55.run i))))))) q61 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _
        (fun i => q51 (q55.run i)) q62 (@Rep.reidx _ q53 _ q54 q51 q52 q55) :); have q204 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :); have q66 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q65 q65 :); have q203 := (fun
        (q67 : Reidx q55.stage) (q68 : ∀ (i : ShelfModel.Sample), q51 (q55.run (q67.run i)) (q57 (q67.run i)) = q51 (q55.run (q67.run i)) (q57 (q67.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run i)))))))))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _
        (Rep.reidx q59 q55) q67) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run i)) q69 (Rep.reidx q58 q67) :); have q71 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q45 q50) q55) q67 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run
        (q67.run i)))))))))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run i)))))))) q72 (@Rep.reidx _ q27 _ _ _
        (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run
        (q67.run i))) q73 (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q202 := (fun (q76 : Reidx q67.stage)
        (q77 : (i : ShelfModel.Sample) → Atlas.Chip (q51 (q55.run (q67.run (q76.run i))) (q57 (q67.run (q76.run i))))) (q78 : Rep q76.stage c q77) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q76.stage) (@Transfer.tr_std q76.stage ℝ 1) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run i))) q124 (Rep.reidx (Rep.reidx q58 q67) q76) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))))) q125 (@Rep.reidx _ _ _ _ _ q71 q76) :); have q127 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _
        (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) q76 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run
        (q76.run i))))))))) q126 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run (q76.run i)))) q128 (@Rep.reidx _ q53 _ q54 _
        (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q79 _ c _ q77 q129 q78 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q123) _ q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (lo c) _ (fun i => (Atlas.Chip.cell (q77 i)).a) q80 q131 :); have q133 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (lo c) _ (fun i => (Atlas.Chip.cell (q77 i)).a) (@Transfer.Prog.models_empty q76.stage) q131 :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q177) _ q130 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (freq c) _ (fun i => (Atlas.Chip.cell (q77 i)).b) q134 q178 :); have q180 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q179 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q58 q67) q76) :);
        have q183 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run
        (q76.run i))))))))))))))) q182 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run
        (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))))) q183 (Rep.reidx q71 q76) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run
        (q55.run (q67.run (q76.run i))))))))) q184 q127 :); have q186 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run (q76.run i)))) q185
        (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (@dust._proof_1 qi1 z p) _ q186 :); have q188 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q27 _ (dust z p) _ (fun i => Mesh.err (q51 (q55.run (q67.run (q76.run i))) (q57 (q67.run (q76.run i)))).g) q80 q187 :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 1
        (dust z p)) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (1 + dust z p) _ (fun i => 1 + Mesh.err (q51 (q55.run (q67.run (q76.run i))) (q57 (q67.run (q76.run i)))).g)
        (@Transfer.Prog.models_empty q76.stage) q189 :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (lo c) _ (fun i => (Atlas.Chip.cell (q77 i)).a) q190 q131 :); have q192 := (Transfer.tr_eq _ _ (freq c) _ _ _ q178
        (Transfer.Prog.rep_read _ _ _ _ _ q181 _ q191) :); have q193 := (Transfer.tr_and _ _ _ _ q133 (Transfer.tr_and _ _ _ _ q180 q192) :);
        have q200 : (∀ (q194 : ShelfModel.Sample), let a₀ := q51 (q55.run (q67.run (q76.run q194))) (q57 (q67.run (q76.run q194))); let this := q35 (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run q194)))))); let this := q40 (q41.run
          (q50.run (q55.run (q67.run (q76.run q194))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run q194)))))))))))); let this := q42 (q50.run
          (q55.run (q67.run (q76.run q194)))); 1 ≤ (Atlas.Chip.cell (q77 q194)).a ∧ (Atlas.Chip.cell (q77 q194)).a ≤ (Atlas.Chip.cell (q77 q194)).b ∧ (Atlas.Chip.cell (q77 q194)).b = (1 + Mesh.err (q51 (q55.run (q67.run (q76.run q194)))
          (q57 (q67.run (q76.run q194)))).g) * (Atlas.Chip.cell (q77 q194)).a) := (fun (q194 : ShelfModel.Sample) => let q195 := (q55.run (q67.run (q76.run q194)) :); let q196 := (q41.run (q50.run q195) :); let q197 := (q39.run q196 :);
        let q198 := (q28.run (q34.run q197) :); (@q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q198))))) _ _ (q24 q198) (q25 q198) (q35 q197) (q40 q196) (q42 (q50.run q195)) (q51 q195) (q57 (q67.run (q76.run q194))) (q77 q194) :) :);
        (Transfer.doneBase q76.stage _ (Transfer.finish _ _ q193 q200) :) :); (Transfer.discharge _ _ q79 _ _ q75 q202 :) :); (Transfer.dischargeProof _ _ _ rfl _ q66 q203 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q55.stage Type Nat.Primes) q204 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q53 _ q54 q54 q51 q51 q52 q52) q206 :) :); (Transfer.discharge _ _ q53 _ _ q49 q208 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q209 :) :); (Transfer.dischargeProof _ _ _
        (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q38) q211 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q33 q213 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q215 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q217 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q219 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q221 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q223 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q225 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q227 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q229 :) :);
        (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q231 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q233 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q235 :)
      exact Transfer.doneClose _ _ q237); clear p c frequencies; intro fld kit L n hn bar _ _ _ maps p c a₀ _ _ _ _)
  exact ⟨a₀.g.cell_a _,c.cell.lt.le,by simpa [Mesh.err] using a₀.g.cell_step c.i⟩

lemma tick_bounds :
    0 < c.tick ∧ c.tick ≤ (z.n:ℝˢ)⁻¹ := by
  have le : c.tick ≤ hexp (-z.n) := by (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ)
                                          (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (c : Atlas.Chip (maps p)), let a₀ := maps p; let this := hl;
                                          let this := hf; let this := Fintype.ofFinite L; let this := he; (Atlas.Chip.P c).μ ≤ Real.exp (-Nat.cast n) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           let q4 := fixed StationField
                                           let q14 := z.toSettings
                                           let q28 := fixed ℝ
                                           let q54 := atlases z
                                           have q121 := fun (q79 : ShelfModel.Stage) => have q119 := (fun (q80 : ShelfModel.Sample → StationField) (q81 : Rep q79 z.k q80) => have q88 := (Transfer.Prog.models_push _ (fun ρ =>
                                             StationField) q4 _ z.k _ q80 (@Transfer.Prog.models_empty q79) q81 :); have q117 := (fun (q82 : ShelfModel.Sample → Nat.Primes) (q83 : Rep q79 p q82) => have q115 := (fun
                                             (q84 : ShelfModel.Sample → ℕ) (q85 : Rep q79 q14.n q84) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ q84 q88 q85 :); have q113 := (fun
                                             (q86 : ShelfModel.Sample → ℝ) (q87 : Rep q79 q14.bar q86) => have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ q86 q89 q87 :); have q91 := (Transfer.Prog.rep_readType _
                                             (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q90 :); have q112 := (fun (q92 : Reidx q79) (q93 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q80 (q92.run i)) p (q84
                                             (q92.run i)) (q86 (q92.run i))) (q94 : Rep q92.stage (maps z) q93) => have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q80 (q92.run i))
                                             (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q81 q92) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q82 (q92.run i)) q95 (Rep.reidx q83 q92) :);
                                             have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q84 (q92.run i)) q96 (Rep.reidx q85 q92) :); have q98 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ℝ) q28 _ q14.bar _ (fun i => q86 (q92.run i)) q97 (Rep.reidx q87 q92) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _
                                             (maps z) _ q93 q98 q94 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q99 :); have q111 := (fun (q101 : Reidx q92.stage)
                                             (q102 : (i : ShelfModel.Sample) → Atlas.Chip (q93 (q101.run i) (q82 (q92.run (q101.run i))))) (q103 : Rep q101.stage c q102) => have q104 := (Transfer.Prog.models_push _ (fun ρ =>
                                             StationField) q4 _ z.k _ (fun i => q80 (q92.run (q101.run i))) (@Transfer.Prog.models_empty q101.stage) (Rep.reidx (Rep.reidx q81 q92) q101) :); have q105 := (Transfer.Prog.models_push _
                                             (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q82 (q92.run (q101.run i))) q104 (Rep.reidx (Rep.reidx q83 q92) q101) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _
                                             (fun i => q84 (q92.run (q101.run i))) q105 (Rep.reidx (Rep.reidx q85 q92) q101) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q86 (q92.run
                                             (q101.run i))) q106 (Rep.reidx (Rep.reidx q87 q92) q101) :); have q108 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q93
                                             (q101.run i)) q107 (@Rep.reidx _ q54 _ _ q93 q94 q101) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q102 q108 q103 :);
                                             have q110 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.Chip.P ρ.2).μ) _ q28 _ q109 (@Transfer.tr_std q101.stage Type ℝ) :); (Transfer.doneBase q101.stage _ q110 :) :);
                                             (Transfer.discharge _ _ (chip z p) _ _ q100 q111 :) :); (Transfer.discharge _ _ q54 _ _ q91 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 Type ℝ) q113 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 Type ℕ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 Type Nat.Primes) q117 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79 (Type 1) StationField) q119 :)
                                           let q131 : (Hy ℝ) := hnatCast q14.n
                                           let q132 := -q131
                                           have q183 := fun (q1 : ShelfModel.Stage) => have q181 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q179 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2
                                             (q5.run i) = q2 (q5.run i)) => have q177 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q175 := (fun
                                             (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8 (q10.run i)) => have q173 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14.L q12) =>
                                             have q171 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :);
                                             have q169 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage q14.n q17) => have q167 := (fun (q19 : Reidx q15.stage) (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17
                                             (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ 0) :);
                                             have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                             ρ.1.2 < ρ.2) _ _ q22 :); have q165 := (fun (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q37 := (Rep.reidx (Rep.reidx
                                             (Rep.reidx q13 q15) q19) q24 :); have q163 := (fun (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q24.stage q14.bar q26) => have q161 := (fun (q29 : Reidx q24.stage)
                                             (q30 : ∀ (i : ShelfModel.Sample), q26 (q29.run i) = q26 (q29.run i)) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q19) q24) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                             StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run i)))))))) (@Transfer.Prog.models_empty q29.stage) q32 :);
                                             have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q33 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q29 :); have q159 := (fun (q35 : Reidx q29.stage)
                                             (q36 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run i))))))))).K) => have q38 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Type) (GermKit.U.standard Type) _ q14.L _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q37 q29) q35) :);
                                             have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q38 :); have q157 := (fun (q40 : Reidx q35.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run
                                             (q29.run (q35.run (q40.run i)))))))) => have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q29) q35) q40 :); have q155 := (fun (q42 : Reidx q40.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty
                                             (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run
                                             (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
                                             (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q35) q40) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _
                                             (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))) q44 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run
                                             (q40.run (q42.run i))))) q47 (Rep.reidx q48 q42) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q154 := (fun
                                             (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run
                                             (q51.run i)))))))))))) p (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))) (q26 (q29.run (q35.run (q40.run (q42.run (q51.run i))))))) (q53 : Rep q51.stage
                                             (maps z) q52) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) q51 :); have q152 := (fun (q55 : Reidx q51.stage)
                                             (q56 : ∀ (i : ShelfModel.Sample), q52 (q55.run i) = q52 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run
                                             (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :); have q61 := (Transfer.Prog.models_push _
                                             (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q55) :);
                                             have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run i))))))) q61 (@Rep.reidx _ q28 _ _ _
                                             (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q52
                                             (q55.run i)) q62 (@Rep.reidx _ q54 _ _ q52 q53 q55) :); have q150 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) => have q64 := (Transfer.Prog.models_push _ (fun ρ =>
                                             Nat.Primes) hPrimes _ p _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :); have q66 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q65 q65 :);
                                             have q149 := (fun (q67 : Reidx q55.stage) (q68 : ∀ (i : ShelfModel.Sample), q52 (q55.run (q67.run i)) (q57 (q67.run i)) = q52 (q55.run (q67.run i)) (q57 (q67.run i))) =>
                                             have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run
                                             (q67.run i)))))))))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                             (fun i => q57 (q67.run i)) q69 (Rep.reidx q58 q67) :); have q71 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q55) q67 :); have q72 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run i)))))))))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run i)))))))) q72 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _
                                             (Rep.reidx q48 q42) q51) q55) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q52 (q55.run (q67.run i))) q73
                                             (@Rep.reidx _ q54 _ _ _ (@Rep.reidx _ q54 _ _ q52 q53 q55) q67) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q148 := (fun
                                             (q76 : Reidx q67.stage) (q77 : (i : ShelfModel.Sample) → Atlas.Chip (q52 (q55.run (q67.run (q76.run i))) (q57 (q67.run (q76.run i))))) (q78 : Rep q76.stage c q77) =>
                                             have q122 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run
                                             (q67.run (q76.run i))))))))))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) :);
                                             have q123 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run i))) q122 (Rep.reidx (Rep.reidx q58 q67) q76) :);
                                             have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run
                                             (q76.run i))))))))))) q123 (@Rep.reidx _ _ _ _ _ q71 q76) :); have q125 := (Rep.reidx (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _
                                             (Rep.reidx q48 q42) q51) q55) q67) q76 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run
                                             (q76.run i))))))))) q124 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q52 (q55.run (q67.run
                                             (q76.run i)))) q126 (@Rep.reidx _ q54 _ _ _ (@Rep.reidx _ q54 _ _ _ (@Rep.reidx _ q54 _ _ q52 q53 q55) q67) q76) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
                                             (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q77 q127 q78 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q121) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
                                             ℝ) q28 _ (tick c) _ (fun i => (Atlas.Chip.P (q77 i)).μ) (@Transfer.Prog.models_empty q76.stage) q129 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@hnatCast._proof_1 ℝ Real.instNatCast q14.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ _ _ _ _ q71 q76)) :);
                                             have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q131 _ (fun i => Nat.cast (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i))))))))))))
                                             (@Transfer.Prog.models_empty q76.stage) q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg q131) _ q134 :); have q136 := (Transfer.Prog.models_push _
                                             (fun ρ => ℝ) q28 _ q132 _ (fun i => -Nat.cast (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i))))))))))))
                                             (@Transfer.Prog.models_empty q76.stage) q135 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (hexp._proof_1 q132) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _
                                             (hexp q132) _ (fun i => Real.exp (-Nat.cast (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i))))))))))))) q130 q137 :);
                                             have q139 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q138 :);
                                             have q146 : (∀ (q140 : ShelfModel.Sample), let a₀ := q52 (q55.run (q67.run (q76.run q140))) (q57 (q67.run (q76.run q140))); let this := q36 (q40.run (q42.run (q51.run (q55.run (q67.run
                                               (q76.run q140)))))); let this := q41 (q42.run (q51.run (q55.run (q67.run (q76.run q140))))); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run
                                               (q51.run (q55.run (q67.run (q76.run q140)))))))))))); let this := q43 (q51.run (q55.run (q67.run (q76.run q140)))); (Atlas.Chip.P (q77 q140)).μ ≤ Real.exp (-Nat.cast (q17 (q19.run (q24.run
                                               (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run q140))))))))))))) := (fun (q140 : ShelfModel.Sample) => let q141 := (q55.run (q67.run (q76.run q140)) :);
                                             let q142 := (q42.run (q51.run q141) :); let q143 := (q40.run q142 :); let q144 := (q29.run (q35.run q143) :); (@q0 _ (q8 (q10.run (q15.run (q19.run (q24.run q144))))) _ _ (q25 q144) (q26 q144)
                                             (q36 q143) (q41 q142) (q43 (q51.run q141)) (q52 q141) (q57 (q67.run (q76.run q140))) (q77 q140) :) :); (Transfer.doneBase q76.stage _ (Transfer.finish _ _ q139 q146) :) :);
                                             (Transfer.discharge _ _ (chip z p) _ _ q75 q148 :) :); (Transfer.dischargeProof _ _ _ rfl _ q66 q149 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                             (@Transfer.tr_std q55.stage Type Nat.Primes) q150 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q54 _ _ _ q52 q52 q53 q53) q152 :) :);
                                             (Transfer.discharge _ _ q54 _ _ q50 q154 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q14) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
                                             (Rep.reidx q37 q29) q35) q40)) q155 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q14) _ (Transfer.tr_fact (IsHFinite q14.L) _ q39) q157 :) :); (Transfer.dischargeProof _ _ _
                                             (Ambient.complex z.toAmbient) _ q34 q159 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                             (@Transfer.tr_std q24.stage Type ℝ) q163 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos q14) _ q23 q165 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                             (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q167 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q169 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                             (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q173 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                             (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q175 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                             (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q177 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q179 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q181 :)
                                           exact Transfer.doneClose _ _ q183); clear p c tick_bounds; intro fld kit L n hn bar _ _ _ maps p c a₀ _ _ _ _); exact a₀.tiny _
  exact ⟨by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (c : Atlas.Chip (capture_3 p)), 0 < (Atlas.Chip.P c).μ from (by
                set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                let q10 := fixed ℝ
                let q18 := atlases z
                have q71 := fun (q29 : ShelfModel.Stage) => have q69 := (fun (q30 : ShelfModel.Sample → StationField) (q31 : Rep q29 z.k q30) => have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                  (fixed StationField) _ z.k _ q30 (@Transfer.Prog.models_empty q29) q31 :); have q67 := (fun (q32 : ShelfModel.Sample → Nat.Primes) (q33 : Rep q29 p q32) => have q65 := (fun (q34 : ShelfModel.Sample → ℕ)
                  (q35 : Rep q29 z.n q34) => have q39 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q34 q38 q35 :); have q63 := (fun (q36 : ShelfModel.Sample → ℝ) (q37 : Rep q29 z.bar q36) =>
                  have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q36 q39 q37 :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q40 :); have q62 := (fun
                  (q42 : Reidx q29) (q43 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q30 (q42.run i)) p (q34 (q42.run i)) (q36 (q42.run i))) (q44 : Rep q42.stage (maps z) q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                  StationField) (fixed StationField) _ z.k _ (fun i => q30 (q42.run i)) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx q31 q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
                  q32 (q42.run i)) q45 (Rep.reidx q33 q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q34 (q42.run i)) q46 (Rep.reidx q35 q42) :); have q48 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q10 _ z.bar _ (fun i => q36 (q42.run i)) q47 (Rep.reidx q37 q42) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q43 q48 q44 :);
                  have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q49 :); have q61 := (fun (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → Atlas.Chip (q43 (q51.run i) (q32 (q42.run
                  (q51.run i))))) (q53 : Rep q51.stage c q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q30 (q42.run (q51.run i))) (@Transfer.Prog.models_empty q51.stage)
                  (Rep.reidx (Rep.reidx q31 q42) q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q32 (q42.run (q51.run i))) q54 (Rep.reidx (Rep.reidx q33 q42) q51) :);
                  have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q34 (q42.run (q51.run i))) q55 (Rep.reidx (Rep.reidx q35 q42) q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
                  (fun i => q36 (q42.run (q51.run i))) q56 (Rep.reidx (Rep.reidx q37 q42) q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q43
                  (q51.run i)) q57 (@Rep.reidx _ q18 _ _ q43 q44 q51) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q52 q58 q53 :); have q60 := (Transfer.Prog.fits _ (fun ρ => ℝ)
                  (fun ρ => (Atlas.Chip.P ρ.2).μ) _ q10 _ q59 (@Transfer.tr_std q51.stage Type ℝ) :); (Transfer.doneBase q51.stage _ q60 :) :); (Transfer.discharge _ _ (chip z p) _ _ q50 q61 :) :);
                  (Transfer.discharge _ _ q18 _ _ q41 q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℝ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type ℕ) q65 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 Type Nat.Primes) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q29 (Type 1) StationField) q69 :)
                have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
                  (@Transfer.Prog.models_empty q1) q3 :); have q92 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q90 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) =>
                  have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q88 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q87 := (fun (q15 : Reidx q1)
                  (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                  (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4
                  (q15.run i)) q19 (Rep.reidx q5 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q20 (Rep.reidx q7 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
                  ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q21 (Rep.reidx q9 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q16 q22 q17 :);
                  have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q86 := (fun (q25 : Reidx q15.stage) (q26 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q25.run i) (q4 (q15.run (q25.run i)))))
                  (q27 : Rep q25.stage c q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ 0) :);
                  have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q15) q25) :);
                  have q73 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q25.run i))) q72 (Rep.reidx (Rep.reidx q5 q15) q25) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                  (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q25.run i))) q73 (Rep.reidx (Rep.reidx q7 q15) q25) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q25.run i))) q74 (Rep.reidx
                  (Rep.reidx q9 q15) q25) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16 (q25.run i)) q75 (@Rep.reidx _ q18 _ _ q16 q17 q25) :);
                  have q77 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q26 q76 q27 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q71) _ q77 :);
                  have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (tick c) _ (fun i => (Atlas.Chip.P (q26 i)).μ) q28 q78 :); have q80 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q79 :);
                  have q84 : (∀ (q81 : ShelfModel.Sample), 0 < (Atlas.Chip.P (q26 q81)).μ) := (fun (q81 : ShelfModel.Sample) => let q82 := (q15.run (q25.run q81) :); (@q0 (q2 q82) (q4 q82) (q6 q82) (q8 q82) (q16 (q25.run q81))
                  (q26 q81) :) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q80 q84) :) :); (Transfer.discharge _ _ (chip z p) _ _ q24 q86 :) :); (Transfer.discharge _ _ q18 _ _ q14 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
                  (@Transfer.tr_std q1 Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q92 :) :);
                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q94 :)
                exact Transfer.doneClose _ _ q96); clear p c tick_bounds le; intro capture p capture capture capture c); exact c.P.μ_pos, le.trans (z.dust_fine p).2.2⟩

lemma height_nonneg (d) : 0 ≤ c.height d :=
  div_nonneg (div_nonneg (mul_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := fun (q1 : @Not (@LE.le (Obj.El (fixed ℝ)) _ 0 (hnatCast d))) => q1 (trop_hnatCast d)
                                          exact Classical.byContradiction q2)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1
                                                                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                    have q5 := Tropic.Op.ltNot q4 (Tropic.Step.zero q4) (tick c)
                                                                                    have q7 := fun (q2 : ¬Tropic.Good q4 true false (tick c)) => @Iff.mp (0 < tick c) (¬Tropic.Good q4 true true (tick c)) q5 (@And.left _ _
                                                                                      (@tick_bounds qi1 z p c)) (Tropic.Step.sign_cover _ _ q2)
                                                                                    have q8 := fun (q1 : ¬0 ≤ tick c) => q1 (Classical.byContradiction q7)
                                                                                    exact Classical.byContradiction q8))) (by 
                                                              (set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1
                                                               have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                               let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                               let q4 := Tropic.Step.one q3
                                                               have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4)
                                                                 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 0 (Tropic.Op.sub q3 q4 (lo c)) 11 rfl rfl
                                                               have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4)
                                                                 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 1 (lo c) 11 rfl rfl
                                                               have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4)
                                                                 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 2 q4 11 rfl rfl
                                                               have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (lo c))
                                                               have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 (lo c) (freq c))
                                                               have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                               have q11 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4)
                                                                 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 4 (freq c) 11 rfl rfl
                                                               have q14 := @Iff.mp (1 ≤ lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (lo c))) (Tropic.Op.leSub q3 q4 (lo c)) (@And.left _ _ (@frequencies qi1 z p c))
                                                               have q15 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (lo c) (freq c))) (Tropic.Op.leSub q3 (lo c) (freq c)) (@And.left _ _ (@And.right _ _
                                                                 (@frequencies qi1 z p c)))
                                                               have q16 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4)
                                                                 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 3 (Tropic.Op.sub q3 (lo c) (freq c)) 11 rfl rfl
                                                               have q17 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q14) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q15)
                                                               have q19 := fun (q1 : ¬0 ≤ freq c) => have q12 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q11 (Tropic.Step.sign_cover q3 (freq c) q1) :);
                                                                 have q13 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q12 :);
                                                                 (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4)
                                                                    (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl)
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                    (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q17) 0 (@Tropic.checked q3 _ _ 11 rfl rfl)
                                                                    (Tropic.Step.pos_one q3) :)
                                                               exact Classical.byContradiction q19))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                           let q2 : (Hy ℝ) := hnatCast z.n
                                                                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                           let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                           have q7 := fun (q3 : ¬Tropic.Good q5 true false q2) => @Iff.mp (q2 > 0) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5
                                                                                                             (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q3)
                                                                                                           have q8 := fun (q1 : ¬0 ≤ q2) => q1 (Classical.byContradiction q7)
                                                                                                           exact Classical.byContradiction q8))

lemma height_mono {d e} : c.height d ≤ c.height e ↔ d ≤ e := by
  rw [height,height, div_le_div_iff_of_pos_right (by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Hy ℝ) := hnatCast z.n
                                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                      have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _
                                                        (@Settings.on_n _)))
                                                      exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))),
    div_le_div_iff_of_pos_right (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                     let q4 := Tropic.Step.one q3
                                     have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                       Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 0 (Tropic.Op.sub q3 q4 (lo c)) 11 rfl rfl
                                     have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                       Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 1 (lo c) 11 rfl rfl
                                     have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                       Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 2 q4 11 rfl rfl
                                     have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (lo c))
                                     have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 (lo c) (freq c))
                                     have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                     have q13 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                       Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 4 (freq c) 11 rfl rfl
                                     have q16 := @Iff.mp (1 ≤ lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (lo c))) (Tropic.Op.leSub q3 q4 (lo c)) (@And.left _ _ (@frequencies qi1 z p c))
                                     have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (lo c) (freq c))) (Tropic.Op.leSub q3 (lo c) (freq c)) (@And.left _ _ (@And.right _ _ (@frequencies qi1 z p c)))
                                     have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                       Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) 3 (Tropic.Op.sub q3 (lo c) (freq c)) 11 rfl rfl
                                     have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                       (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                                     have q21 := fun (q1 : ¬0 < freq c) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (freq c)) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                                       (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q14 :);
                                       (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (lo c)) fun h => lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h =>
                                          Tropic.Op.sub q3 (lo c) (freq c)) fun h => freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl)
                                          (Tropic.Step.pos_one q3) :)
                                     exact Classical.byContradiction q21)), mul_le_mul_iff_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      rename_i qi1
                                                                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                      let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                      have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (tick c)
                                                                                                      have q5 := @Iff.mpr (0 < tick c) (¬Tropic.Good q3 true true (tick c)) q4 (@Iff.mp _ _ q4 (@And.left _ _ (@tick_bounds qi1 z p c)))
                                                                                                      exact Classical.byContradiction (fun (q1 : ¬0 < tick c) => q1 q5)))]
  (suffices q0 : ∀ {x7 : ℕ}, ∀ {x8 : ℕ}, @Iff (@LE.le ℝ Real.instPreorder.toLE (Nat.cast x7) (Nat.cast x8)) (x7 ≤ x8) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast d) _ (fun i => Nat.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q18 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 e q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast e) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast e) _ (fun i => Nat.cast (q4 i)) q8 q10 :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q4 q6 q5 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => @q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q12 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
      exact Transfer.doneClose _ _ q22); clear d e; intro d e); exact_mod_cast Iff.rfl


lemma height_add (d e) : c.height (d+e) = c.height d + c.height e := by
  (suffices q0 : ∀ (d e : ℕ) (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (c : Atlas.Chip (capture_3 p)), Nat.cast
     (d + e) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1 = Nat.cast d * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1 + Nat.cast e * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q14 := fixed ℝ
      let q22 := atlases z
      let q23 := maps z
      let q33 := chip z p
      let q34 := d + e
      let q35 := hnatCast q34 * tick c
      let q36 := q35 / freq c
      let q37 : (Hy ℝ) := hnatCast z.n
      have q38 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q36 q37
      have q39 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q35 (freq c)
      have q40 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast q34) (tick c)
      have q89 := fun (q47 : ShelfModel.Stage) => have q87 := (fun (q48 : ShelfModel.Sample → StationField) (q49 : Rep q47 z.k q48) => have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q48
        (@Transfer.Prog.models_empty q47) q49 :); have q85 := (fun (q50 : ShelfModel.Sample → Nat.Primes) (q51 : Rep q47 p q50) => have q83 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q47 z.n q52) =>
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q52 q56 q53 :); have q81 := (fun (q54 : ShelfModel.Sample → ℝ) (q55 : Rep q47 z.bar q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ z.bar _ q54 q57 q55 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q58 :); have q80 := (fun (q60 : Reidx q47)
        (q61 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q48 (q60.run i)) p (q52 (q60.run i)) (q54 (q60.run i))) (q62 : Rep q60.stage q23 q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q48 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q49 q60) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q50 (q60.run i)) q63
        (Rep.reidx q51 q60) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q52 (q60.run i)) q64 (Rep.reidx q53 q60) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ z.bar _ (fun i => q54
        (q60.run i)) q65 (Rep.reidx q55 q60) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ q61 q66 q62 :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) _ _ q67 :); have q79 := (fun (q69 : Reidx q60.stage) (q70 : (i : ShelfModel.Sample) → Atlas.Chip (q61 (q69.run i) (q50 (q60.run (q69.run i))))) (q71 : Rep q69.stage c q70) => have q72 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q48 (q60.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q49 q60) q69) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q50 (q60.run (q69.run i))) q72 (Rep.reidx (Rep.reidx q51 q60) q69) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q52 (q60.run (q69.run i))) q73 (Rep.reidx
        (Rep.reidx q53 q60) q69) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ z.bar _ (fun i => q54 (q60.run (q69.run i))) q74 (Rep.reidx (Rep.reidx q55 q60) q69) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q61 (q69.run i)) q75 (@Rep.reidx _ q22 _ q23 q61 q62 q69) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) q33 _ c _ q70 q76 q71 :); have q78 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => (Atlas.Chip.P ρ.2).μ) _ q14 _ q77 (@Transfer.tr_std q69.stage Type ℝ) :); (Transfer.doneBase q69.stage _ q78 :) :);
        (Transfer.discharge _ _ q33 _ _ q68 q79 :) :); (Transfer.discharge _ _ q22 _ _ q59 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type ℝ) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q47 Type ℕ) q83 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 Type Nat.Primes) q85 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q47 (Type 1) StationField) q87 :)
      have q141 := fun (q99 : ShelfModel.Stage) => have q139 := (fun (q100 : ShelfModel.Sample → StationField) (q101 : Rep q99 z.k q100) => have q108 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q100
        (@Transfer.Prog.models_empty q99) q101 :); have q137 := (fun (q102 : ShelfModel.Sample → Nat.Primes) (q103 : Rep q99 p q102) => have q135 := (fun (q104 : ShelfModel.Sample → ℕ) (q105 : Rep q99 z.n q104) =>
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q104 q108 q105 :); have q133 := (fun (q106 : ShelfModel.Sample → ℝ) (q107 : Rep q99 z.bar q106) => have q110 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ z.bar _ q106 q109 q107 :); have q111 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q110 :); have q132 := (fun (q112 : Reidx q99)
        (q113 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q100 (q112.run i)) p (q104 (q112.run i)) (q106 (q112.run i))) (q114 : Rep q112.stage q23 q113) => have q115 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q100 (q112.run i)) (@Transfer.Prog.models_empty q112.stage) (Rep.reidx q101 q112) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q102
        (q112.run i)) q115 (Rep.reidx q103 q112) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q104 (q112.run i)) q116 (Rep.reidx q105 q112) :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ z.bar _ (fun i => q106 (q112.run i)) q117 (Rep.reidx q107 q112) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ q113 q118 q114 :);
        have q120 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q119 :); have q131 := (fun (q121 : Reidx q112.stage) (q122 : (i : ShelfModel.Sample) → Atlas.Chip (q113 (q121.run i) (q102 (q112.run
        (q121.run i))))) (q123 : Rep q121.stage c q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q100 (q112.run (q121.run i))) (@Transfer.Prog.models_empty q121.stage)
        (Rep.reidx (Rep.reidx q101 q112) q121) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q102 (q112.run (q121.run i))) q124 (Rep.reidx (Rep.reidx q103 q112) q121) :);
        have q126 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q104 (q112.run (q121.run i))) q125 (Rep.reidx (Rep.reidx q105 q112) q121) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ z.bar _
        (fun i => q106 (q112.run (q121.run i))) q126 (Rep.reidx (Rep.reidx q107 q112) q121) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q113
        (q121.run i)) q127 (@Rep.reidx _ q22 _ q23 q113 q114 q121) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q33 _ c _ q122 q128 q123 :); have q130 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Atlas.Chip.cell ρ.2).b) _ q14 _ q129 (@Transfer.tr_std q121.stage Type ℝ) :); (Transfer.doneBase q121.stage _ q130 :) :); (Transfer.discharge _ _ q33 _ _ q120 q131 :) :); (Transfer.discharge _ _ q22 _ _ q111 q132 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 Type ℝ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 Type ℕ) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q99 Type Nat.Primes) q137 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q99 (Type 1) StationField) q139 :)
      have q148 := @instAddHy._proof_1 ℝ Real.instAdd (height c d) (height c e)
      let q149 := hnatCast d * tick c
      have q150 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q149 / freq c) q37
      have q151 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q149 (freq c)
      have q152 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast d) (tick c)
      let q161 := hnatCast e * tick c
      have q162 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q161 / freq c) q37
      have q163 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q161 (freq c)
      have q164 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast e) (tick c)
      have q194 := fun (q1 : ShelfModel.Stage) => have q192 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 d q2) => have q190 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 e q4) => have q188 := (fun
        (q6 : ShelfModel.Sample → StationField) (q7 : Rep q1 z.k q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q186 := (fun
        (q8 : ShelfModel.Sample → Nat.Primes) (q9 : Rep q1 p q8) => have q184 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q1 z.n q10) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q10 q15 q11 :);
        have q182 := (fun (q12 : ShelfModel.Sample → ℝ) (q13 : Rep q1 z.bar q12) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ z.bar _ q12 q16 q13 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q17 :); have q181 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q6 (q19.run i)) p (q10 (q19.run i)) (q12 (q19.run i)))
        (q21 : Rep q19.stage q23 q20) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q6 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q7 q19) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q19.run i)) q24 (Rep.reidx q9 q19) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q10 (q19.run i)) q25
        (Rep.reidx q11 q19) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ z.bar _ (fun i => q12 (q19.run i)) q26 (Rep.reidx q13 q19) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ q20 q27 q21 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q28 :); have q180 := (fun (q30 : Reidx q19.stage)
        (q31 : (i : ShelfModel.Sample) → Atlas.Chip (q20 (q30.run i) (q8 (q19.run (q30.run i))))) (q32 : Rep q30.stage c q31) => have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ (fun i => q2 (q19.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q19) q30) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ (fun i => q4 (q19.run (q30.run i))) q41 (Rep.reidx (Rep.reidx q5 q19) q30) :);
        have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat d e) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q34 _ (fun i => q2 (q19.run (q30.run i)) + q4 (q19.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) q43 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q34) _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (hnatCast q34) _
        (fun i => Nat.cast (q2 (q19.run (q30.run i)) + q4 (q19.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q45 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q6
        (q19.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q7 q19) q30) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q19.run (q30.run i))) q90 (Rep.reidx
        (Rep.reidx q9 q19) q30) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q10 (q19.run (q30.run i))) q91 (Rep.reidx (Rep.reidx q11 q19) q30) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ z.bar _ (fun i => q12 (q19.run (q30.run i))) q92 (Rep.reidx (Rep.reidx q13 q19) q30) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q22 _ q23 _ (fun i => q20
        (q30.run i)) q93 (@Rep.reidx _ q22 _ q23 q20 q21 q30) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q33 _ c _ q31 q94 q32 :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q89) _ q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (tick c) _ (fun i => (Atlas.Chip.P (q31 i)).μ) q46 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q35 _
        (fun i => Nat.cast (q2 (q19.run (q30.run i)) + q4 (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ) (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q97) :);
        have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q141) _ q95 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (freq c) _ (fun i => (Atlas.Chip.cell (q31 i)).b) q98 q142 :);
        have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q36 _ (fun i => Nat.cast (q2 (q19.run (q30.run i)) + q4 (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ / (Atlas.Chip.cell (q31 i)).b)
        (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q143) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q10 (q19.run (q30.run i)))
        (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q11 q19) q30) :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q145 :); have q147 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q14 _ q37 _ (fun i => Nat.cast (q10 (q19.run (q30.run i)))) q144 q146 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q41 :); have q154 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q14 _ (hnatCast d) _ (fun i => Nat.cast (q2 (q19.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q153 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (tick c) _ (fun i => (Atlas.Chip.P
        (q31 i)).μ) q154 q96 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q149 _ (fun i => Nat.cast (q2 (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ) (@Transfer.Prog.models_empty q30.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q152 _ q155) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (freq c) _ (fun i => (Atlas.Chip.cell (q31 i)).b) q156 q142 :); have q158 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q14 _ (q149 / freq c) _ (fun i => Nat.cast (q2 (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ / (Atlas.Chip.cell (q31 i)).b) (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q151 _ q157) :);
        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q37 _ (fun i => Nat.cast (q10 (q19.run (q30.run i)))) q158 q146 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (height c d) _ (fun i => Nat.cast (q2
        (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ / (Atlas.Chip.cell (q31 i)).b / Nat.cast (q10 (q19.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q150 _ q159) :);
        have q165 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ (fun i => q4 (q19.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q5 q19) q30) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast e) _ q165 :); have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (hnatCast e) _ (fun i => Nat.cast (q4 (q19.run (q30.run i)))) (@Transfer.Prog.models_empty q30.stage) q166 :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (tick c) _ (fun i => (Atlas.Chip.P (q31 i)).μ) q167 q96 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q161 _ (fun i => Nat.cast (q4 (q19.run
        (q30.run i))) * (Atlas.Chip.P (q31 i)).μ) (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q164 _ q168) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (freq c) _ (fun i => (Atlas.Chip.cell
        (q31 i)).b) q169 q142 :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (q161 / freq c) _ (fun i => Nat.cast (q4 (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ / (Atlas.Chip.cell (q31 i)).b)
        (@Transfer.Prog.models_empty q30.stage) (Transfer.Prog.rep_read _ _ _ _ _ q163 _ q170) :); have q172 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ q37 _ (fun i => Nat.cast (q10 (q19.run (q30.run i)))) q171 q146 :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q14 _ (height c e) _ (fun i => Nat.cast (q4 (q19.run (q30.run i))) * (Atlas.Chip.P (q31 i)).μ / (Atlas.Chip.cell (q31 i)).b / Nat.cast (q10 (q19.run (q30.run i)))) q160
        (Transfer.Prog.rep_read _ _ _ _ _ q162 _ q172) :); have q174 := (Transfer.tr_eq _ _ (height c q34) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q147) (Transfer.Prog.rep_read _ _ _ _ _ q148 _ q173) :);
        have q178 : (∀ (q175 : ShelfModel.Sample), Nat.cast (q2 (q19.run (q30.run q175)) + q4 (q19.run (q30.run q175))) * (Atlas.Chip.P (q31 q175)).μ / (Atlas.Chip.cell (q31 q175)).b / Nat.cast (q10 (q19.run (q30.run q175))) = Nat.cast (q2
          (q19.run (q30.run q175))) * (Atlas.Chip.P (q31 q175)).μ / (Atlas.Chip.cell (q31 q175)).b / Nat.cast (q10 (q19.run (q30.run q175))) + Nat.cast (q4 (q19.run (q30.run q175))) * (Atlas.Chip.P (q31 q175)).μ / (Atlas.Chip.cell
          (q31 q175)).b / Nat.cast (q10 (q19.run (q30.run q175)))) := (fun (q175 : ShelfModel.Sample) => let q176 := (q19.run (q30.run q175) :); (@q0 (q2 q176) (q4 q176) (q6 q176) (q8 q176) (q10 q176) (q12 q176) (q20 (q30.run q175))
        (q31 q175) :) :); (Transfer.doneBase q30.stage _ (Transfer.finish _ _ q174 q178) :) :); (Transfer.discharge _ _ q33 _ _ q29 q180 :) :); (Transfer.discharge _ _ q22 _ _ q18 q181 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q186 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q188 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q190 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q192 :)
      exact Transfer.doneClose _ _ q194); clear p c height_add d e; intro d e capture p capture capture capture c); push_cast; ring

end Cell

abbrev Pulse (p : HPrime) := z.chip p ⟶ᵢ ℕˢ

/-- d has the indicated height (as an exponent for u). -/
def Beats (d : z.Pulse p) (h : ℝˢ) : Prop :=
  ∀ c : z.Cell p, c.height (d c) =ₐ[z.G.v] h

def pulse (p) (h : ℝˢ) : z.Pulse p :=
  @Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × ℝ) (fun ρ =>
    Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → ℕ) (fun (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × ℝ) => fun (c : Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) => @Mesh.depth
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K _ (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact StationField.nf hpb0.fst.fst.fst.fst.fst.snd))) : ∀ (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × ℝ), NumberField (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2).K) ρ) c.v (((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).J) (((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)).g) (Atlas.Chip.P c) ((delta% ρ.2) * Nat.cast (delta% (delta% (delta% (delta% ρ.1).1).1).2)) c.i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) h) (Pulse z p) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _
       have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q36 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q34 := (fun
         (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q33 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage
         (maps z) q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q31 := (fun
         (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q19 q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q20 (Rep.reidx q5 q12) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q21 (Rep.reidx q7 q12) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q22 q14 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (chip z p) _ (fun i => Atlas.Chip (q13 i (q15 i))) (@Transfer.Prog.models_empty q12.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
         (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q12.stage Type ℕ) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q29 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q12.stage h q17) =>
         have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ h _ q17 q23 q18 :); have q28 := (@Transfer.Prog.fits q12.stage
         ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (fun ρ c => Mesh.depth (ρ.1.2 ρ.1.1.1.1.2).g
         (Atlas.Chip.P c) (ρ.2 * Nat.cast ρ.1.1.1.2) c.i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) (fixed ℝ)
         (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) h) (Pulse z p) (fun i =>
         ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q15 i⟩, q4 (q12.run i)⟩, q6 (q12.run i)⟩, q13 i⟩, q17 i⟩) q24 q27 :); (Transfer.doneBase q12.stage _ q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type ℝ) q29 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Nat.Primes) q31 :) :); (Transfer.discharge _ _ (atlases z) _ _ q11 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q34 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q38 :)
       exact Transfer.doneClose _ _ q40))

lemma pulse_le {c : z.Cell p} {h d} : z.pulse p h c ≤ d ↔ h ≤ c.height d := by
  rw [Cell.height, le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast z.n
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                    exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))), le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                      rename_i qi1
                                                                                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                      let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                      let q4 := Tropic.Step.one q3
                                                                                                                      have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                        (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 0
                                                                                                                        (Tropic.Op.sub q3 q4 (Cell.lo c)) 11 rfl rfl
                                                                                                                      have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                        (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 1
                                                                                                                        (Cell.lo c) 11 rfl rfl
                                                                                                                      have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                        (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h =>
                                                                                                                        Cell.freq c)) }) 2 q4 11 rfl rfl
                                                                                                                      have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (Cell.lo c))
                                                                                                                      have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _
                                                                                                                        (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                                                                                                                      have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                                      have q13 := Tropic.spot_intro q3
                                                                                                                        ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c)
                                                                                                                             (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h =>
                                                                                                                        Cell.freq c)) }) 4 (Cell.freq c) 11 rfl rfl
                                                                                                                      have q16 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Cell.lo c))) (Tropic.Op.leSub q3 q4
                                                                                                                        (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                                                                                                                      have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q3
                                                                                                                        (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                                                                                                                      have q18 := Tropic.spot_intro q3
                                                                                                                        ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c)
                                                                                                                             (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h =>
                                                                                                                        Cell.freq c)) }) 3 (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) 11 rfl rfl
                                                                                                                      have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                                                                        (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                                        (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                                                                                                                      have q21 := fun (q1 : ¬0 < Cell.freq c) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (Cell.freq c)) => q1
                                                                                                                        (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                                                                                                                        (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 11 4))) q14 :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                                                    (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))
                                                                                                                                                    fun h => Cell.freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                                                    (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                                                                    (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap
                                                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                                    (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl)
                                                                                                                                                    (Tropic.Step.pos_one q3) :)
                                                                                                                      exact Classical.byContradiction q21)), mul_comm (h*_)]
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {h : ℝ} {c : Atlas.Chip (capture_3 p)} {d : ℕ}, (fun c => Mesh.depth
     (capture_3 p).g (Atlas.Chip.P c) (h * Nat.cast capture_1) c.i) c ≤ d ↔ (Atlas.Chip.cell c).b * (h * Nat.cast capture_1) ≤ Nat.cast d * (Atlas.Chip.P c).μ from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      let q31 := chip z p
      have q81 := fun (q42 : ShelfModel.Stage) => have q79 := (fun (q43 : ShelfModel.Sample → StationField) (q44 : Rep q42 z.k q43) => have q49 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q43
        (@Transfer.Prog.models_empty q42) q44 :); have q77 := (fun (q45 : ShelfModel.Sample → ℕ) (q46 : Rep q42 z.n q45) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q45 q49 q46 :); have q75 := (fun
        (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q42 z.bar q47) => have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q47 q50 q48 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q51 :); have q74 := (fun (q53 : Reidx q42) (q54 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q43 (q53.run i)) p (q45 (q53.run i)) (q47 (q53.run i)))
        (q55 : Rep q53.stage q19 q54) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q43 (q53.run i)) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q44 q53) :);
        have q72 := (fun (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q53.stage p q56) => have q61 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q56 q60 q57 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q45 (q53.run i)) q61 (Rep.reidx q46 q53) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q47 (q53.run i)) q62 (Rep.reidx q48 q53) :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q54 q63 q55 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i =>
        Atlas.Chip (q54 i (q56 i))) (@Transfer.Prog.models_empty q53.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q64) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q66
        (@Transfer.tr_std q53.stage Type ℕ) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q70 := (fun (q58 : ShelfModel.Sample → ℝ) (q59 : Rep q53.stage h q58) =>
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ h _ q58 q64 q59 :); have q69 := (@Transfer.Prog.fits q53.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (fun ρ c => Mesh.depth (ρ.1.2 ρ.1.1.1.1.2).g
        (Atlas.Chip.P c) (ρ.2 * Nat.cast ρ.1.1.1.2) c.i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) h) (Pulse z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q43 (q53.run i)⟩, q56 i⟩, q45
        (q53.run i)⟩, q47 (q53.run i)⟩, q54 i⟩, q58 i⟩) q65 q68 :); (Transfer.doneBase q53.stage _ q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type ℝ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q53.stage Type Nat.Primes) q72 :) :); (Transfer.discharge _ _ q18 _ _ q52 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 Type ℝ) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q42 Type ℕ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q42 (Type 1) StationField) q79 :)
      let q89 : (Hy ℝ) := hnatCast z.n
      let q90 := h * q89
      have q91 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul (Cell.freq c) q90
      have q134 := fun (q92 : ShelfModel.Stage) => have q132 := (fun (q93 : ShelfModel.Sample → StationField) (q94 : Rep q92 z.k q93) => have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q93
        (@Transfer.Prog.models_empty q92) q94 :); have q130 := (fun (q95 : ShelfModel.Sample → Nat.Primes) (q96 : Rep q92 p q95) => have q128 := (fun (q97 : ShelfModel.Sample → ℕ) (q98 : Rep q92 z.n q97) =>
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q97 q101 q98 :); have q126 := (fun (q99 : ShelfModel.Sample → ℝ) (q100 : Rep q92 z.bar q99) => have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q99 q102 q100 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q103 :); have q125 := (fun (q105 : Reidx q92)
        (q106 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q93 (q105.run i)) p (q97 (q105.run i)) (q99 (q105.run i))) (q107 : Rep q105.stage q19 q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q93 (q105.run i)) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx q94 q105) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95
        (q105.run i)) q108 (Rep.reidx q96 q105) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q97 (q105.run i)) q109 (Rep.reidx q98 q105) :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q99 (q105.run i)) q110 (Rep.reidx q100 q105) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q106 q111 q107 :);
        have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q112 :); have q124 := (fun (q114 : Reidx q105.stage) (q115 : (i : ShelfModel.Sample) → Atlas.Chip (q106 (q114.run i) (q95 (q105.run
        (q114.run i))))) (q116 : Rep q114.stage c q115) => have q117 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q93 (q105.run (q114.run i))) (@Transfer.Prog.models_empty q114.stage)
        (Rep.reidx (Rep.reidx q94 q105) q114) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q105.run (q114.run i))) q117 (Rep.reidx (Rep.reidx q96 q105) q114) :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q97 (q105.run (q114.run i))) q118 (Rep.reidx (Rep.reidx q98 q105) q114) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
        (fun i => q99 (q105.run (q114.run i))) q119 (Rep.reidx (Rep.reidx q100 q105) q114) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q106 (q114.run i)) q120
        (@Rep.reidx _ q18 _ q19 q106 q107 q114) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q31 _ c _ q115 q121 q116 :); have q123 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Atlas.Chip.cell ρ.2).b) _ q10 _ q122 (@Transfer.tr_std q114.stage Type ℝ) :); (Transfer.doneBase q114.stage _ q123 :) :); (Transfer.discharge _ _ q31 _ _ q113 q124 :) :); (Transfer.discharge _ _ q18 _ _ q104 q125 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q92 Type Nat.Primes) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) StationField) q132 :)
      have q144 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast d) (Cell.tick c)
      have q190 := fun (q148 : ShelfModel.Stage) => have q188 := (fun (q149 : ShelfModel.Sample → StationField) (q150 : Rep q148 z.k q149) => have q157 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ q149 (@Transfer.Prog.models_empty q148) q150 :); have q186 := (fun (q151 : ShelfModel.Sample → Nat.Primes) (q152 : Rep q148 p q151) => have q184 := (fun (q153 : ShelfModel.Sample → ℕ)
        (q154 : Rep q148 z.n q153) => have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q153 q157 q154 :); have q182 := (fun (q155 : ShelfModel.Sample → ℝ) (q156 : Rep q148 z.bar q155) =>
        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q155 q158 q156 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q159 :); have q181 := (fun
        (q161 : Reidx q148) (q162 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q149 (q161.run i)) p (q153 (q161.run i)) (q155 (q161.run i))) (q163 : Rep q161.stage q19 q162) => have q164 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q149 (q161.run i)) (@Transfer.Prog.models_empty q161.stage) (Rep.reidx q150 q161) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q151
        (q161.run i)) q164 (Rep.reidx q152 q161) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q153 (q161.run i)) q165 (Rep.reidx q154 q161) :); have q167 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q155 (q161.run i)) q166 (Rep.reidx q156 q161) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q162 q167 q163 :);
        have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q168 :); have q180 := (fun (q170 : Reidx q161.stage) (q171 : (i : ShelfModel.Sample) → Atlas.Chip (q162 (q170.run i) (q151 (q161.run
        (q170.run i))))) (q172 : Rep q170.stage c q171) => have q173 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q149 (q161.run (q170.run i))) (@Transfer.Prog.models_empty q170.stage)
        (Rep.reidx (Rep.reidx q150 q161) q170) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q151 (q161.run (q170.run i))) q173 (Rep.reidx (Rep.reidx q152 q161) q170) :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q153 (q161.run (q170.run i))) q174 (Rep.reidx (Rep.reidx q154 q161) q170) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
        (fun i => q155 (q161.run (q170.run i))) q175 (Rep.reidx (Rep.reidx q156 q161) q170) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q162
        (q170.run i)) q176 (@Rep.reidx _ q18 _ q19 q162 q163 q170) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q31 _ c _ q171 q177 q172 :); have q179 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Atlas.Chip.P ρ.2).μ) _ q10 _ q178 (@Transfer.tr_std q170.stage Type ℝ) :); (Transfer.doneBase q170.stage _ q179 :) :); (Transfer.discharge _ _ q31 _ _ q169 q180 :) :); (Transfer.discharge _ _ q18 _ _ q160 q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 Type ℝ) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 Type ℕ) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q148 Type Nat.Primes) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 (Type 1) StationField) q188 :)
      have q214 := fun (q1 : ShelfModel.Stage) => have q212 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q210 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q208 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q206 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q205 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q22 (Rep.reidx q5 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q23 (Rep.reidx q7 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q24 (Rep.reidx q9 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q25 q17 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q26 :); have q203 := (fun (q20 : ShelfModel.Sample → ℝ)
        (q21 : Rep q15.stage h q20) => have q202 := (fun (q28 : Reidx q15.stage) (q29 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i))))) (q30 : Rep q28.stage c q29) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q15) q28) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run i))) q34 (Rep.reidx (Rep.reidx q5 q15) q28) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run (q28.run i))) q35 (Rep.reidx (Rep.reidx q7 q15) q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q28.run i))) q36 (Rep.reidx (Rep.reidx q9 q15) q28) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q28.run i)) q37 (@Rep.reidx _ q18 _ q19 q16 q17 q28) :); have q39 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i => Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i)))))
        (@Transfer.Prog.models_empty q28.stage) q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q40 (@Transfer.tr_std q28.stage Type ℕ) :);
        have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q81) _ (@Transfer.Prog.models_push _ _ _ q10 _ h _ _ q38 (@Rep.reidx _ q10 _ h q20 q21 q28)) :); have q83 := (@Transfer.Prog.models_push q28.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q31 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty q31) (fixed ℕ)) (pulse z p h) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i))))⟩, ℕ⟩) (fun i c => Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g
        (Atlas.Chip.P c) (q20 (q28.run i) * Nat.cast (q6 (q15.run (q28.run i)))) c.i) q41 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ c _ q29 q83 q30 :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q31 (fixed ℕ) (pulse z p h) c) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (pulse z p h) c) _ (fun i => Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P
        (q29 i)) (q20 (q28.run i) * Nat.cast (q6 (q15.run (q28.run i)))) (q29 i).i) (@Transfer.Prog.models_empty q28.stage) q85 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q134) _
        (@Transfer.Prog.models_push _ _ _ q31 _ c _ q29 q38 q30) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q29 i)).b) (@Transfer.Prog.models_empty q28.stage) q135 :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ h _ (fun i => q20 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q21 q28) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q7 q15) q28) :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q138 :);
        have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q89 _ (fun i => Nat.cast (q6 (q15.run (q28.run i)))) q137 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul h q89) _ q140 :);
        have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q90 _ (fun i => q20 (q28.run i) * Nat.cast (q6 (q15.run (q28.run i)))) q136 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq c * q90) _
        (fun i => (Atlas.Chip.cell (q29 i)).b * (q20 (q28.run i) * Nat.cast (q6 (q15.run (q28.run i))))) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q142) :);
        have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q190) _ (@Transfer.Prog.models_push _ _ _ q31 _ c _ q29 q38 q30) :); have q200 := (fun (q32 : ShelfModel.Sample → ℕ) (q33 : Rep q28.stage d q32) =>
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ d _ q32 q86 q33 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q87 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ d _ q32 (@Transfer.Prog.models_empty q28.stage) q33 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast d) _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (hnatCast d) _ (fun i => Nat.cast (q32 i)) (@Transfer.Prog.models_empty q28.stage) q146 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.tick c) _ (fun i => (Atlas.Chip.P (q29 i)).μ) q147 q191 :);
        have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hnatCast d * Cell.tick c) _ (fun i => Nat.cast (q32 i) * (Atlas.Chip.P (q29 i)).μ) q143 (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q192) :);
        have q194 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q193 :); have q198 : (∀ (q195 : ShelfModel.Sample), (fun c => Mesh.depth (q16 (q28.run q195) (q4 (q15.run (q28.run q195)))).g (Atlas.Chip.P c) (q20
                                                                                        (q28.run q195) * Nat.cast (q6 (q15.run (q28.run q195)))) c.i) (q29 q195) ≤ q32 q195 ↔ (Atlas.Chip.cell (q29 q195)).b * (q20 (q28.run q195) * Nat.cast
                                                                                        (q6 (q15.run (q28.run q195)))) ≤ Nat.cast (q32 q195) * (Atlas.Chip.P (q29 q195)).μ) := (fun (q195 : ShelfModel.Sample) => let q196 := (q15.run
        (q28.run q195) :); (@q0 (q2 q196) (q4 q196) (q6 q196) (q8 q196) (q16 (q28.run q195)) (q20 (q28.run q195)) (q29 q195) (q32 q195) :) :); have q199 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q88 q194) q198 :);
        (Transfer.doneBase q28.stage _ q199 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℕ) q200 :) :); (Transfer.discharge _ _ q31 _ _ q27 q202 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℝ) q203 :) :); (Transfer.discharge _ _ q18 _ _ q14 q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q206 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q208 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q212 :)
      exact Transfer.doneClose _ _ q214); clear p pulse_le c h d; intro capture p capture capture capture h c d)
  exact ceilDepth_le

lemma pulse_est {h} (hh : 0 ≤ h) (c : z.Cell p) :
    h ≤ c.height (z.pulse p h c) ∧
    c.height (z.pulse p h c) ≤ h + c.tick / c.freq / z.n := by
  refine ⟨z.pulse_le.mp le_rfl,?_⟩
  rw [Cell.height, div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 : (Hy ℝ) := hnatCast z.n
                                    have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                    have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                    exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))), div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                      rename_i qi1
                                                                                                                      have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                      let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                                      let q4 := Tropic.Step.one q3
                                                                                                                      have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                        (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 0
                                                                                                                        (Tropic.Op.sub q3 q4 (Cell.lo c)) 11 rfl rfl
                                                                                                                      have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                        (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 1
                                                                                                                        (Cell.lo c) 11 rfl rfl
                                                                                                                      have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                        (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h =>
                                                                                                                        Cell.freq c)) }) 2 q4 11 rfl rfl
                                                                                                                      have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (Cell.lo c))
                                                                                                                      have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _
                                                                                                                        (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6 (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                                                                                                                      have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                                      have q13 := Tropic.spot_intro q3
                                                                                                                        ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c)
                                                                                                                             (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h =>
                                                                                                                        Cell.freq c)) }) 4 (Cell.freq c) 11 rfl rfl
                                                                                                                      have q16 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Cell.lo c))) (Tropic.Op.leSub q3 q4
                                                                                                                        (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
                                                                                                                      have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q3
                                                                                                                        (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                                                                                                                      have q18 := Tropic.spot_intro q3
                                                                                                                        ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c)
                                                                                                                             (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) fun h =>
                                                                                                                        Cell.freq c)) }) 3 (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) 11 rfl rfl
                                                                                                                      have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                                                                        (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                                                                                                        (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                                                                                                                      have q21 := fun (q1 : ¬0 < Cell.freq c) => have q12 := (fun (q11 : ¬Tropic.Good q3 true true (Cell.freq c)) => q1
                                                                                                                        (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q11) :); have q14 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q13
                                                                                                                        (Classical.byContradiction q12) :); have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                        (Nat.pow 11 4))) q14 :); (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h => Cell.lo c) (Tropic.fork q3 2
                                                                                                                                                    (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))
                                                                                                                                                    fun h => Cell.freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2))
                                                                                                                                                    (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot
                                                                                                                                                    (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap
                                                                                                                                                    (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                                    (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q3 _ _ 11 rfl rfl)
                                                                                                                                                    (Tropic.Step.pos_one q3) :)
                                                                                                                      exact Classical.byContradiction q21)),
    add_mul, div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    have q3 := @Iff.mp _ (¬Tropic.Cmp { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Scale.v z.sharp) (hnatCast z.n) (hnatCast z.T ^ 4) :) (@Iff.refl _)
                                      (@And.right _ _ (@Settings.bounds _))
                                    have q4 := Iff.refl (@Not (@Eq (Obj.El (fixed ℝ)) (hnatCast z.n) 0))
                                    have q5 := @Iff.mpr _ (¬Tropic.Good { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false (hnatCast z.n)) q4 (Tropic.Step.cmp_z _ _ _ _ q3)
                                    have q6 := fun (q1 : @Not (@Ne (Obj.El (fixed ℝ)) (hnatCast z.n) 0)) => q1 q5
                                    exact Classical.byContradiction q6)), add_mul, div_mul_cancel₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                          rename_i qi1
                                                                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                          let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                          let q4 := Tropic.Step.one q3
                                                                                                          have q5 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c))
                                                                                                                                               fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                                                                            (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 0 (Tropic.Op.sub q3 q4 (Cell.lo c)) 11 rfl rfl
                                                                                                          have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c))
                                                                                                                                               fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                                                                            (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 1 (Cell.lo c) 11 rfl rfl
                                                                                                          have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c))
                                                                                                                                               fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                                                                            (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 2 q4 11 rfl rfl
                                                                                                          have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 q4 (Cell.lo c))
                                                                                                          have q9 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q3 _ 4 _ 11 rfl rfl) _ _ q6
                                                                                                            (Tropic.Op.subRow q3 (Cell.lo c) (Cell.freq c))
                                                                                                          have q10 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                                                          have q14 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c))
                                                                                                                                                fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                                                                            (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 4 (Cell.freq c) 11 rfl rfl
                                                                                                          have q16 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 (Cell.lo c))) (Tropic.Op.leSub q3 q4 (Cell.lo c))
                                                                                                            (@And.left _ _ (@Cell.frequencies qi1 z p c))
                                                                                                          have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q3 (Cell.lo c)
                                                                                                            (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
                                                                                                          have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c))
                                                                                                                                                fun h => Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3
                                                                                                            (Cell.lo c) (Cell.freq c)) fun h => Cell.freq c)) }) 3 (Tropic.Op.sub q3 (Cell.lo c) (Cell.freq c)) 11 rfl rfl
                                                                                                          have q19 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q16)
                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q18 q17)
                                                                                                          have q21 := fun (q1 : ¬Cell.freq c ≠ 0) => have q12 := (fun (q11 : ¬Tropic.Good q3 false false (Cell.freq c)) => q1 (@Iff.mpr _ _
                                                                                                            (@Iff.refl _) q11) :); have q13 := (Tropic.Step.of_zero q3 (Cell.freq c) true (Classical.byContradiction q12) :);
                                                                                                            have q15 := (Tropic.Lin.plus _ _ _ _ _ q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                                                                            (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 q13) :);
                                                                                                            (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (Cell.lo c)) fun h =>
                                                                                                                                       Cell.lo c) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Cell.lo c)
                                                                                                               (Cell.freq c)) fun h => Cell.freq c)) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 2)) (@Tropic.spot_intro _ _ 2 _ 11 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                                                                               (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                               (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0
                                                                                                               (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                                                                          exact Classical.byContradiction q21)), mul_comm (h*_)]
  (suffices q0 : ∀ {h : ℝ}, 0 ≤ h → ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (c : Atlas.Chip (capture_3 p)), Nat.cast ((fun c =>
     Mesh.depth (capture_3 p).g (Atlas.Chip.P c) (h * Nat.cast capture_1) c.i) c) * (Atlas.Chip.P c).μ ≤ (Atlas.Chip.cell c).b * (h * Nat.cast capture_1) + (Atlas.Chip.P c).μ from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed ℝ
      let q26 := atlases z
      let q27 := maps z
      let q37 := chip z p
      let q38 := ieval (pulse z p h) c
      let q39 : (Hy ℝ) := hnatCast q38
      have q40 := @instMulHy._proof_1 ℝ Real.instMul q39 (Cell.tick c)
      have q88 := fun (q49 : ShelfModel.Stage) => have q86 := (fun (q50 : ShelfModel.Sample → StationField) (q51 : Rep q49 z.k q50) => have q56 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q50
        (@Transfer.Prog.models_empty q49) q51 :); have q84 := (fun (q52 : ShelfModel.Sample → ℕ) (q53 : Rep q49 z.n q52) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q52 q56 q53 :); have q82 := (fun
        (q54 : ShelfModel.Sample → ℝ) (q55 : Rep q49 z.bar q54) => have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _ q54 q57 q55 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q58 :); have q81 := (fun (q60 : Reidx q49) (q61 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q50 (q60.run i)) p (q52 (q60.run i)) (q54 (q60.run i)))
        (q62 : Rep q60.stage q27 q61) => have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q50 (q60.run i)) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx q51 q60) :);
        have q79 := (fun (q63 : ShelfModel.Sample → Nat.Primes) (q64 : Rep q60.stage p q63) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q63 q67 q64 :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q52 (q60.run i)) q68 (Rep.reidx q53 q60) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _ (fun i => q54 (q60.run i)) q69 (Rep.reidx q55 q60) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ q61 q70 q62 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q37 _ (fun i =>
        Atlas.Chip (q61 i (q63 i))) (@Transfer.Prog.models_empty q60.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q71) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q73
        (@Transfer.tr_std q60.stage Type ℕ) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :); have q77 := (fun (q65 : ShelfModel.Sample → ℝ) (q66 : Rep q60.stage h q65) =>
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ h _ q65 q71 q66 :); have q76 := (@Transfer.Prog.fits q60.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (fun ρ c => Mesh.depth (ρ.1.2 ρ.1.1.1.1.2).g
        (Atlas.Chip.P c) (ρ.2 * Nat.cast ρ.1.1.1.2) c.i) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q4
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q4 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q27) h) (Pulse z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q50 (q60.run i)⟩, q63 i⟩, q52
        (q60.run i)⟩, q54 (q60.run i)⟩, q61 i⟩, q65 i⟩) q72 q75 :); (Transfer.doneBase q60.stage _ q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q60.stage Type ℝ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q60.stage Type Nat.Primes) q79 :) :); (Transfer.discharge _ _ q26 _ _ q59 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 Type ℝ) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q49 Type ℕ) q84 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q49 (Type 1) StationField) q86 :)
      have q139 := fun (q97 : ShelfModel.Stage) => have q137 := (fun (q98 : ShelfModel.Sample → StationField) (q99 : Rep q97 z.k q98) => have q106 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q98
        (@Transfer.Prog.models_empty q97) q99 :); have q135 := (fun (q100 : ShelfModel.Sample → Nat.Primes) (q101 : Rep q97 p q100) => have q133 := (fun (q102 : ShelfModel.Sample → ℕ) (q103 : Rep q97 z.n q102) =>
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q102 q106 q103 :); have q131 := (fun (q104 : ShelfModel.Sample → ℝ) (q105 : Rep q97 z.bar q104) => have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ z.bar _ q104 q107 q105 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q108 :); have q130 := (fun (q110 : Reidx q97)
        (q111 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q98 (q110.run i)) p (q102 (q110.run i)) (q104 (q110.run i))) (q112 : Rep q110.stage q27 q111) => have q113 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q98 (q110.run i)) (@Transfer.Prog.models_empty q110.stage) (Rep.reidx q99 q110) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q100
        (q110.run i)) q113 (Rep.reidx q101 q110) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q102 (q110.run i)) q114 (Rep.reidx q103 q110) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ z.bar _ (fun i => q104 (q110.run i)) q115 (Rep.reidx q105 q110) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ q111 q116 q112 :);
        have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q117 :); have q129 := (fun (q119 : Reidx q110.stage) (q120 : (i : ShelfModel.Sample) → Atlas.Chip (q111 (q119.run i) (q100 (q110.run
        (q119.run i))))) (q121 : Rep q119.stage c q120) => have q122 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q98 (q110.run (q119.run i))) (@Transfer.Prog.models_empty q119.stage)
        (Rep.reidx (Rep.reidx q99 q110) q119) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q100 (q110.run (q119.run i))) q122 (Rep.reidx (Rep.reidx q101 q110) q119) :);
        have q124 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q102 (q110.run (q119.run i))) q123 (Rep.reidx (Rep.reidx q103 q110) q119) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _
        (fun i => q104 (q110.run (q119.run i))) q124 (Rep.reidx (Rep.reidx q105 q110) q119) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ (fun i => q111
        (q119.run i)) q125 (@Rep.reidx _ q26 _ q27 q111 q112 q119) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q37 _ c _ q120 q126 q121 :); have q128 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Atlas.Chip.P ρ.2).μ) _ q4 _ q127 (@Transfer.tr_std q119.stage Type ℝ) :); (Transfer.doneBase q119.stage _ q128 :) :); (Transfer.discharge _ _ q37 _ _ q118 q129 :) :); (Transfer.discharge _ _ q26 _ _ q109 q130 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℝ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℕ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q97 Type Nat.Primes) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 (Type 1) StationField) q137 :)
      let q143 : (Hy ℝ) := hnatCast z.n
      let q144 := h * q143
      let q145 := Cell.freq c * q144
      have q146 := @instAddHy._proof_1 ℝ Real.instAdd q145 (Cell.tick c)
      have q147 := @instMulHy._proof_1 ℝ Real.commRing.toMonoidWithZero.toMulOneClass.toMul (Cell.freq c) q144
      have q190 := fun (q148 : ShelfModel.Stage) => have q188 := (fun (q149 : ShelfModel.Sample → StationField) (q150 : Rep q148 z.k q149) => have q157 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ q149 (@Transfer.Prog.models_empty q148) q150 :); have q186 := (fun (q151 : ShelfModel.Sample → Nat.Primes) (q152 : Rep q148 p q151) => have q184 := (fun (q153 : ShelfModel.Sample → ℕ)
        (q154 : Rep q148 z.n q153) => have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q153 q157 q154 :); have q182 := (fun (q155 : ShelfModel.Sample → ℝ) (q156 : Rep q148 z.bar q155) =>
        have q159 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _ q155 q158 q156 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q159 :); have q181 := (fun
        (q161 : Reidx q148) (q162 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q149 (q161.run i)) p (q153 (q161.run i)) (q155 (q161.run i))) (q163 : Rep q161.stage q27 q162) => have q164 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q149 (q161.run i)) (@Transfer.Prog.models_empty q161.stage) (Rep.reidx q150 q161) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q151
        (q161.run i)) q164 (Rep.reidx q152 q161) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q153 (q161.run i)) q165 (Rep.reidx q154 q161) :); have q167 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ z.bar _ (fun i => q155 (q161.run i)) q166 (Rep.reidx q156 q161) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ q162 q167 q163 :);
        have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q168 :); have q180 := (fun (q170 : Reidx q161.stage) (q171 : (i : ShelfModel.Sample) → Atlas.Chip (q162 (q170.run i) (q151 (q161.run
        (q170.run i))))) (q172 : Rep q170.stage c q171) => have q173 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q149 (q161.run (q170.run i))) (@Transfer.Prog.models_empty q170.stage)
        (Rep.reidx (Rep.reidx q150 q161) q170) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q151 (q161.run (q170.run i))) q173 (Rep.reidx (Rep.reidx q152 q161) q170) :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q153 (q161.run (q170.run i))) q174 (Rep.reidx (Rep.reidx q154 q161) q170) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _
        (fun i => q155 (q161.run (q170.run i))) q175 (Rep.reidx (Rep.reidx q156 q161) q170) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ (fun i => q162
        (q170.run i)) q176 (@Rep.reidx _ q26 _ q27 q162 q163 q170) :); have q178 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q37 _ c _ q171 q177 q172 :); have q179 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (Atlas.Chip.cell ρ.2).b) _ q4 _ q178 (@Transfer.tr_std q170.stage Type ℝ) :); (Transfer.doneBase q170.stage _ q179 :) :); (Transfer.discharge _ _ q37 _ _ q169 q180 :) :); (Transfer.discharge _ _ q26 _ _ q160 q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 Type ℝ) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 Type ℕ) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q148 Type Nat.Primes) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q148 (Type 1) StationField) q188 :)
      have q221 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q219 := (fun (q2 : ShelfModel.Sample → ℝ)
        (q3 : Rep q1 h q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ h _ q2 q5 q3 :); have q7 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q6 :);
        have q218 : (∀ (q8 : Reidx q1), (∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) → Transfer.Need q8.stage (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℝ) z.bar) (std ℕ) z.n)
          (std Nat.Primes) p) (std StationField) z.k) (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q4 (Transfer.Prog.push Unit (fun ρ =>
          ℝ) q4 Transfer.Prog.empty (q39 * Cell.tick c)) (q145 + Cell.tick c)))) := (fun (q8 : Reidx q1) (q9 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q8.run i)) => let q10 := (q8.stage :); have q216 := (fun
        (q11 : ShelfModel.Sample → StationField) (q12 : Rep q10 z.k q11) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q11 (@Transfer.Prog.models_empty q10) q12 :); have q214 := (fun
        (q13 : ShelfModel.Sample → Nat.Primes) (q14 : Rep q10 p q13) => have q212 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q10 z.n q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q15 q19 q16 :);
        have q210 := (fun (q17 : ShelfModel.Sample → ℝ) (q18 : Rep q10 z.bar q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _ q17 q20 q18 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q21 :); have q209 := (fun (q23 : Reidx q10) (q24 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q11 (q23.run i)) p (q15 (q23.run i)) (q17 (q23.run i)))
        (q25 : Rep q23.stage q27 q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q11 (q23.run i)) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx q12 q23) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q13 (q23.run i)) q28 (Rep.reidx q14 q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15
        (q23.run i)) q29 (Rep.reidx q16 q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ z.bar _ (fun i => q17 (q23.run i)) q30 (Rep.reidx q18 q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ q24 q31 q25 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q32 :); have q208 := (fun (q34 : Reidx q23.stage)
        (q35 : (i : ShelfModel.Sample) → Atlas.Chip (q24 (q34.run i) (q13 (q23.run (q34.run i))))) (q36 : Rep q34.stage c q35) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q11
        (q23.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q12 q23) q34) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q13 (q23.run (q34.run i))) q41 (Rep.reidx
        (Rep.reidx q14 q23) q34) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q23.run (q34.run i))) q42 (Rep.reidx (Rep.reidx q16 q23) q34) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ z.bar _ (fun i => q17 (q23.run (q34.run i))) q43 (Rep.reidx (Rep.reidx q18 q23) q34) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q26 _ q27 _ (fun i => q24
        (q34.run i)) q44 (@Rep.reidx _ q26 _ q27 q24 q25 q34) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q37 _ (fun i => Atlas.Chip (q24 (q34.run i) (q13 (q23.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q47 (@Transfer.tr_std q34.stage Type ℕ) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ h _ (fun i => q2 (q8.run (q23.run (q34.run i)))) q45 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q23) q34) :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q88) _ q89 :); have q91 := (@Transfer.Prog.models_push q34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
        (Arr q37 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) (fixed ℕ)) (pulse z p h)
        (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q24 (q34.run i) (q13 (q23.run (q34.run i))))⟩, ℕ⟩) (fun i c => Mesh.depth (q24 (q34.run i) (q13 (q23.run (q34.run i)))).g (Atlas.Chip.P c) (q2 (q8.run (q23.run (q34.run i))) * Nat.cast (q15
        (q23.run (q34.run i)))) c.i) q48 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q37 _ c _ q35 q91 q36 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q37 (fixed ℕ) (pulse z p h) c) _ q92 :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q38 _ (fun i => Mesh.depth (q24 (q34.run i) (q13 (q23.run (q34.run i)))).g (Atlas.Chip.P (q35 i)) (q2 (q8.run (q23.run (q34.run i))) * Nat.cast (q15 (q23.run
        (q34.run i)))) (q35 i).i) (@Transfer.Prog.models_empty q34.stage) q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q38) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ q39 _ (fun i => Nat.cast (Mesh.depth (q24 (q34.run i) (q13 (q23.run (q34.run i)))).g (Atlas.Chip.P (q35 i)) (q2 (q8.run (q23.run (q34.run i))) * Nat.cast (q15 (q23.run (q34.run i)))) (q35 i).i))
        (@Transfer.Prog.models_empty q34.stage) q95 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ (@Transfer.Prog.models_push _ _ _ q37 _ c _ q35 q45 q36) :); have q141 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ (Cell.tick c) _ (fun i => (Atlas.Chip.P (q35 i)).μ) q96 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q39 * Cell.tick c) _ (fun i => Nat.cast (Mesh.depth (q24 (q34.run i) (q13 (q23.run
        (q34.run i)))).g (Atlas.Chip.P (q35 i)) (q2 (q8.run (q23.run (q34.run i))) * Nat.cast (q15 (q23.run (q34.run i)))) (q35 i).i) * (Atlas.Chip.P (q35 i)).μ) (@Transfer.Prog.models_empty q34.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q141) :); have q191 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q190) _ (@Transfer.Prog.models_push _ _ _ q37 _ c _ q35 q45 q36) :); have q192 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q35 i)).b) (@Transfer.Prog.models_empty q34.stage) q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ h _ (fun i => q2 (q8.run (q23.run (q34.run i))))
        (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q23) q34) :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q15 (q23.run (q34.run i)))
        (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q16 q23) q34) :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q194 :); have q196 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ q143 _ (fun i => Nat.cast (q15 (q23.run (q34.run i)))) q193 q195 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul h q143) _ q196 :); have q198 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q4 _ q144 _ (fun i => q2 (q8.run (q23.run (q34.run i))) * Nat.cast (q15 (q23.run (q34.run i)))) q192 q197 :); have q199 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ q145 _ (fun i => (Atlas.Chip.cell
        (q35 i)).b * (q2 (q8.run (q23.run (q34.run i))) * Nat.cast (q15 (q23.run (q34.run i))))) (@Transfer.Prog.models_empty q34.stage) (Transfer.Prog.rep_read _ _ _ _ _ q147 _ q198) :); have q200 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q4 _ (Cell.tick c) _ (fun i => (Atlas.Chip.P (q35 i)).μ) q199 q140 :); have q201 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q4 _ (q145 + Cell.tick c) _ (fun i => (Atlas.Chip.cell (q35 i)).b * (q2 (q8.run (q23.run
        (q34.run i))) * Nat.cast (q15 (q23.run (q34.run i)))) + (Atlas.Chip.P (q35 i)).μ) q142 (Transfer.Prog.rep_read _ _ _ _ _ q146 _ q200) :); have q202 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q201 :);
        have q206 : (∀ (q203 : ShelfModel.Sample), Nat.cast ((fun c => Mesh.depth (q24 (q34.run q203) (q13 (q23.run (q34.run q203)))).g (Atlas.Chip.P c) (q2 (q8.run (q23.run (q34.run q203))) * Nat.cast (q15 (q23.run (q34.run q203)))) c.i)
          (q35 q203)) * (Atlas.Chip.P (q35 q203)).μ ≤ (Atlas.Chip.cell (q35 q203)).b * (q2 (q8.run (q23.run (q34.run q203))) * Nat.cast (q15 (q23.run (q34.run q203)))) + (Atlas.Chip.P (q35 q203)).μ) := (fun (q203 : ShelfModel.Sample) =>
        let q204 := (q23.run (q34.run q203) :); (@q0 _ (q9 q204) (q11 q204) (q13 q204) (q15 q204) (q17 q204) (q24 (q34.run q203)) (q35 q203) :) :); (Transfer.doneBase q34.stage _ (Transfer.finish _ _ q202 q206) :) :);
        (Transfer.discharge _ _ q37 _ _ q33 q208 :) :); (Transfer.discharge _ _ q26 _ _ q22 q209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type ℝ) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q10 Type ℕ) q212 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 Type Nat.Primes) q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10 (Type 1) StationField) q216 :) :);
        (Transfer.dischargeProof _ _ _ hh _ q7 q218 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q219 :)
      exact Transfer.doneClose _ _ q221); clear p pulse_est h hh c; intro h hh capture p capture capture capture c)
  exact ceilDepth_over (mul_nonneg c.cell.pos'.le (by positivity))

lemma beats_pulse {h} (hh : 0 ≤ h) (p) : z.Beats (z.pulse p h) h := by
  intro c; (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            let q2 := z.toSettings
            let q3 := Scale.v q2.G
            let q4 := Cell.height c (ieval (pulse z p h) c)
            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
            let q7 := Cell.tick c / Cell.freq c
            let q8 : (Hy ℝ) := hnatCast q2.n
            let q9 := q7 / q8
            let q10 := Tropic.Op.sub q6 q4 (h + q9)
            let q11 := Tropic.Step.one q6
            let q12 := q4 - h
            let q13 := Tropic.Op.inv q6 q8
            let q14 : (Tropic.Basis q6) := { base := 63, env := Tropic.fork q6 10 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h_1 => Tropic.Op.sub q6 h q4) fun h => q4) (Tropic.fork q6 2 (fun h_1 => h) (Tropic.fork q6 3
                                               (fun h => q9) fun h_1 => h + q9))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => q10) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q3) fun h => q11)) (Tropic.fork q6 8 (fun h => q3)
                                               (Tropic.fork q6 9 (fun h => hnatCast q2.T ^ 4) fun h => q8)))) (Tropic.fork q6 15 (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q12) fun h => Cell.freq c) (Tropic.fork q6 13 (fun h =>
              Tropic.Op.inv q6 (Cell.freq c)) (Tropic.fork q6 14 (fun h => Cell.tick c) fun h => q7))) (Tropic.fork q6 18 (Tropic.fork q6 16 (fun h => q13) (Tropic.fork q6 17 (fun h => hnatCast q2.T) fun h => Tropic.Op.sub q6 q11
              (Cell.lo c))) (Tropic.fork q6 19 (fun h => Cell.lo c) (Tropic.fork q6 20 (fun h => Tropic.Op.sub q6 (Cell.lo c) (Cell.freq c)) fun h => Tropic.Op.sub q6 (Cell.tick c) q13)))) }
            have q15 := Tropic.spot_intro q6 q14 0 (Tropic.Op.sub q6 h q4) 63 rfl rfl
            have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 1 q4 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 h 63 rfl rfl) (Tropic.Op.subRow q6 h q4)
            have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 h _ (Tropic.spot_intro q6 q14 2 h 63 rfl rfl) q9 _ (@Tropic.spot_intro q6 q14 3 q9 63 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 4 _ 63 rfl rfl) rfl) _
              (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 5 q10 63 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 4 _ 63 rfl rfl) q4 _ (Tropic.spot_intro q6 q14 1 q4 63 rfl rfl) (@Tropic.Op.subRow q6 q4 _))
            have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
            have q19 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 h q4)) (Tropic.Op.leSub q6 h q4) (@And.left _ _ (@pulse_est qi1 z p h hh c))
            let q21 := Tropic.Step.two q6
            let q23 := Scale.v q2.sharp
            have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q23 (hnatCast q2.T) q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
            have q26 := fun (q22 : (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :)) => have q25 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q6 false false (hnatCast q2.T))
              (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q22 :); (Tropic.Step.cmp_z _ _ _ _ q24 q25 :)
            have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl)
            have q28 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q27) 10
            have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
            have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
            have q33 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q11 (And.left q31) (Tropic.Step.cmp_z _ _ _ _ q32)
            have q34 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q27)
            have q36 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q27)
            have q37 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q31))
            have q38 := Tropic.Step.cmp_link _ q21 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q37)
            have q44 := @Iff.mp _ (¬Tropic.Cmp q6 q21 q3 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
            have q45 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.plus
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))))))) 63 rfl rfl
            have q47 := fun (q35 : Tropic.Cmp q6 q21 (Tropic.Step.cost q6 q3) q11) => have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q14 6 _ 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) q35 q38
              (Tropic.Mag.rootMark q6 q21) :); have q40 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q14 6 _ 63 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q36 _ q39) (@Tropic.checked q6 q14 _ 63 rfl rfl) :);
              have q41 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q14 6 _ 63 rfl rfl) q40 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q6 q14 q21 q21 q3 _ (Tropic.spot_intro q6 q14 8 q3 63 rfl rfl) _ _
              (@Tropic.spot_intro q6 q14 6 _ 63 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.rootMark q6 q21)) :); have q43 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q27) _ q42 :);
              have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q3 63 rfl rfl) q44 q33 _ q43 q45 :); (Tropic.Mag.finish _ _ q46 :)
            have q48 := Tropic.Mag.weak _ _ _ q21 _ _ (@Tropic.spot_intro q6 q14 6 _ 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 8 q3 63 rfl rfl) (Tropic.Step.cost_ub _ _ q47) q38 (Tropic.Mag.twoMark q6 q23)
            have q49 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 8 q3 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q37)
              (Tropic.Mag.rootMark q6 q23)
            have q50 := Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q48 _ q49)
            have q51 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q14 6 _ 63 rfl rfl) _ q50 (@Tropic.checked q6 q14 _ 63 rfl rfl)
            have q53 := Tropic.spot_intro q6 q14 12 (Cell.freq c) 63 rfl rfl
            have q54 := Tropic.spot_intro q6 q14 13 (Tropic.Op.inv q6 (Cell.freq c)) 63 rfl rfl
            have q56 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 18 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 19 _ 63 rfl rfl) q11 _
              (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) (@Tropic.Op.subRow q6 q11 _)) _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 20 _ 63 rfl rfl) _ _ q53 _ _ (@Tropic.spot_intro q6 q14 19 _ 63 rfl rfl)
              (@Tropic.Op.subRow q6 _ _)))
            have q58 := Tropic.spot_intro q6 q14 18 (Tropic.Op.sub q6 q11 (Cell.lo c)) 63 rfl rfl
            have q59 := @Iff.mp (1 ≤ Cell.lo c) (Tropic.Good q6 true true (Tropic.Op.sub q6 q11 (Cell.lo c))) (Tropic.Op.leSub q6 q11 (Cell.lo c)) (@And.left _ _ (@Cell.frequencies qi1 z p c))
            have q60 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Cell.lo c) (Cell.freq c))) (Tropic.Op.leSub q6 (Cell.lo c) (Cell.freq c)) (@And.left _ _ (@And.right _ _ (@Cell.frequencies qi1 z p c)))
            have q61 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q14 20 _ 63 rfl rfl) q60
            have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q58 q59) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))) q61
            have q64 := fun (q55 : ¬Tropic.Promo q6 true q11 (Cell.freq c)) => have q57 := (Tropic.Lin.plus _ _ _ _ _ q56 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q53 q55) :);
              (Tropic.Lin.finish q6 q14 true q11 true (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                 (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 12)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 63 20))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q62) 0 (@Tropic.checked q6 q14 _ 63 rfl rfl) (Tropic.Step.pos_one q6) :)
            have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
            have q66 := Tropic.Mag.ofInv _ _ _ _ q53 _ _ q54 rfl (Tropic.Step.cmp_link _ q21 _ _ q65 q33)
            have q67 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q66)
            have q69 := Tropic.spot_intro q6 q14 14 (Cell.tick c) 63 rfl rfl
            have q71 := Tropic.Op.ltNot q6 (Tropic.Step.zero q6) (Cell.tick c)
            have q73 := fun (q70 : Tropic.Good q6 false false (Cell.tick c)) => @Iff.mp (0 < Cell.tick c) (¬Tropic.Good q6 true true (Cell.tick c)) q71 (@And.left _ _ (@Cell.tick_bounds qi1 z p c)) (Tropic.Step.of_zero q6
              (Cell.tick c) true q70)
            have q76 := fun (q74 : Tropic.Good q6 false false (Tropic.Op.inv q6 (Cell.freq c))) => Tropic.Step.cmp_link _ q21 _ _ q65 q33 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ _ rfl _ _) q74)
            have q77 := Tropic.Step.prod_nz q6 (Cell.tick c) (Tropic.Op.inv q6 (Cell.freq c)) q7 (Tropic.Op.divRow q6 (Cell.tick c) (Cell.freq c)) q73 q76
            have q78 := Tropic.Mag.ofMul _ _ _ _ q69 _ _ q54 _ _ (Tropic.spot_intro q6 q14 15 q7 63 rfl rfl) (Tropic.Op.divRow q6 (Cell.tick c) (Cell.freq c)) q77
            have q79 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q8 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
            have q80 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q14 10 q8 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 16 q13 63 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79)
            have q81 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q80)
            have q84 := fun (q82 : Tropic.Good q6 false false q13) => Tropic.Step.cmp_z _ _ _ _ q79 (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q8 q13 rfl _ _) q82)
            have q85 := Tropic.Step.prod_nz _ q7 _ q9 (Tropic.Op.divRow q6 q7 q8) q77 q84
            have q86 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q14 15 q7 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 16 q13 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q9 63 rfl rfl) (Tropic.Op.divRow q6 q7 q8) q85
            have q87 := Tropic.Mag.times _ _ _ _ q81 2
            have q88 := Tropic.Mag.ofUnit _ _ q23 _ q86
            have q89 := Tropic.Mag.ofUnit _ _ q23 _ q78
            have q90 := Tropic.Mag.plus _ _ _ _ q87 _ q88
            have q92 := Tropic.Mag.ofUnit _ _ q23 _ (@Tropic.Mag.negUnit q6 q14 _ (@Tropic.Mag.ofPow q6 q14 _ _ (@Tropic.spot_intro q6 q14 17 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 9 _ 63 rfl rfl) 4 rfl
              (@Tropic.Step.cmp_z q6 q23 _ q11 q24)))
            have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q6 q14 q23 q23 _ _ (@Tropic.spot_intro q6 q14 9 _ 63 rfl rfl) q8 _ (Tropic.spot_intro q6 q14 10 q8 63 rfl rfl) q79 q26) _ (@Tropic.Mag.times q6 q14 q23 _
              (@Tropic.Mag.strong q6 q14 q23 q23 q11 _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 17 _ 63 rfl rfl) q24 q33) 8)
            have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q92 2) _ q93
            have q97 := Tropic.spot_intro q6 q14 21 (Tropic.Op.sub q6 (Cell.tick c) q13) 63 rfl rfl
            have q98 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Cell.tick c) q13)) (Tropic.Op.leSub q6 (Cell.tick c) q13) (@And.right _ _ (@Cell.tick_bounds qi1 z p c))
            have q99 := Tropic.Lin.ofGood _ _ _ (Cell.tick c) _ _ _ q97 q98
            have q103 := fun (q95 : ¬Tropic.Cmp q6 q21 (Cell.tick c) q13) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 16 q13 63 rfl rfl) q95 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 63 16))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))) q99 :); have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q14 _ _ _ (@Tropic.Lin.radd q6 q14 _ _
              (@Tropic.spot_intro q6 q14 21 _ 63 rfl rfl) q13 _ (Tropic.spot_intro q6 q14 16 q13 63 rfl rfl) _ _ q69 (@Tropic.Op.subRow q6 _ q13))) _ q100 :);
              (Tropic.Lin.finish q6 q14 true (Cell.tick c) true (Tropic.Pack.spot (Nat.pow 63 14)) q69 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 21)) (Tropic.Pack.spot (Nat.pow 63 16)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))))) q101 0
                 (@Tropic.checked q6 q14 _ 63 rfl rfl) (@Iff.mp _ _ q71 (@And.left _ _ (@Cell.tick_bounds qi1 z p c))) :)
            have q104 := Tropic.Mag.weak _ _ _ _ _ _ q69 _ _ (Tropic.spot_intro q6 q14 16 q13 63 rfl rfl) (Classical.byContradiction q103) q73 (Tropic.Mag.twoMark q6 q23)
            have q105 := Tropic.Mag.weak _ _ _ q21 _ _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) _ _ q53 q65 q33 (Tropic.Mag.twoMark q6 q23)
            have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q12 _ (Tropic.spot_intro q6 q14 11 q12 63 rfl rfl) h _ (Tropic.spot_intro q6 q14 2 h 63 rfl rfl) q4 _
              (Tropic.spot_intro q6 q14 1 q4 63 rfl rfl) (@Tropic.Op.subRow q6 q4 h))) _ q17
            have q134 := fun (q1 : ¬AlmostEq q3 q4 h) => have q30 := (fun (q29 : ¬Tropic.Cmp q6 q3 q11 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 7 q11 63 rfl rfl) _ _
              (Tropic.spot_intro q6 q14 11 q12 63 rfl rfl) (Classical.byContradiction q30) q33 q51 :); have q68 := (Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q52 _ q67) :); have q91 := (Tropic.Mag.plus _ _ _ _ q68 _
              (Tropic.Mag.plus _ _ _ _ q89 _ q90) :); have q112 := (fun (q108 : Tropic.Cmp q6 q21 q12 q9) => have q109 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.plus q6 q14 q23 _ q105 _ (@Tropic.Mag.weak q6 q14 q23 q21 q12 _
              (Tropic.spot_intro q6 q14 11 q12 63 rfl rfl) q9 _ (Tropic.spot_intro q6 q14 3 q9 63 rfl rfl) q108 (@Tropic.Step.cmp_link q6 q3 q11 q12 (Classical.byContradiction q30) q33) (Tropic.Mag.twoMark q6 q23))) :);
              have q110 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q94 _ q109) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q14 9 _ 63 rfl rfl) _ _
              (Tropic.spot_intro q6 q14 10 q8 63 rfl rfl) q79 q26 _ q110 (@Tropic.checked q6 q14 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :); have q113 := (Tropic.Lin.ofSmall _ _ false _ true _ _
              (Tropic.spot_intro q6 q14 3 q9 63 rfl rfl) q112 :); have q117 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q33 :); have q119 := (fun (q106 : ¬Tropic.Cmp q6 q21 q12 q10) =>
              have q114 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 5 q10 63 rfl rfl) q106 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q113 (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 63 5))) q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q12 _ q107) _ q115 :); (Tropic.Lin.finish q6 q14 false q12 true (Tropic.Pack.spot (Nat.pow 63 11))
              (Tropic.spot_intro q6 q14 11 q12 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 11)) (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 63 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4))))
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 63 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))))) q116 0 (@Tropic.checked q6 q14 _ 63 rfl rfl) q117 :) :); have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 11 q12 63 rfl rfl) _ _
              (Tropic.spot_intro q6 q14 5 q10 63 rfl rfl) (Classical.byContradiction q119) q117 (Tropic.Mag.twoMark q6 q23) :); have q121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q117 :); have q126 := (fun
              (q20 : Tropic.Cmp q6 q21 q10 q9) => have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 5 q10 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q9 63 rfl rfl) q20 q121 (Tropic.Mag.twoMark q6 q23) :);
              have q123 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q104 _ q105) _ (Tropic.Mag.plus _ _ _ _ q120 _ q122) :); have q124 := (Tropic.Mag.plus _ _ _ _ q91 _ (Tropic.Mag.plus _ _ _ _ q94 _ q123) :);
              have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q14 9 _ 63 rfl rfl) _ _ (Tropic.spot_intro q6 q14 10 q8 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))) q26 _ q124
              (@Tropic.checked q6 q14 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q125 :) :); have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q14 3 q9 63 rfl rfl) q126 :); have q128 := (Tropic.Lin.plus _ _ _ _
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q15 q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q127 :); have q132 := (fun (q129 : Tropic.Good q6 true false q10) =>
              have q130 := (Tropic.Step.sign_zero _ _ q129 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q4 _) (@And.right _ _ (@pulse_est qi1 z p h hh c))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q117 q130 :) :);
              (Tropic.Lin.finish q6 q14 true q10 false (Tropic.Pack.spot (Nat.pow 63 5)) (@Tropic.spot_intro _ _ 5 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0))
                 (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.spot (Nat.pow 63 3)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1))))))
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q128) 0 (@Tropic.checked q6 q14 _ 63 rfl rfl) q132 :)
            exact Classical.byContradiction q134)


/-- multiple of beat (1/4 bar) -/
def rhythm (r : ℕˢ) : z.Pulse p := Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × ℕ) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → ℕ) (fun ρ c => (delta% ρ.2) * Atlas.Chip.beat c) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) r) (Pulse z p) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q40 := fun (q1 : ShelfModel.Stage) => have q38 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 r q2) => have q36 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) =>
                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q34 := (fun (q6 : ShelfModel.Sample → Nat.Primes)
                                          (q7 : Rep q1 p q6) => have q32 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q12 q9 :); have q30 := (fun
                                          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _
                                          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q29 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q4 (q16.run i)) p (q8 (q16.run i))
                                          (q10 (q16.run i))) (q18 : Rep q16.stage (maps z) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q16.run i))
                                          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q5 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q16.run i)) q19 (Rep.reidx q7 q16) :);
                                          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q16.run i)) q20 (Rep.reidx q9 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
                                          (fun i => q10 (q16.run i)) q21 (Rep.reidx q11 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q17 q22 q18 :);
                                          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => q2 (q16.run i)) q23 (Rep.reidx q3 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                          (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q17 i (q6 (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q23) :);
                                          have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q25 (@Transfer.tr_std q16.stage Type ℕ) :); have q27 := (Transfer.Prog.rep_readType _
                                          (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q28 := (@Transfer.Prog.fits q16.stage
                                          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (fun ρ c =>
                                          ρ.2 * Atlas.Chip.beat c) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℕ) (fixed ℕ)
                                          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                          (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar)
                                          (maps z)) r) (Pulse z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q16.run i)⟩, q6 (q16.run i)⟩, q8 (q16.run i)⟩, q10 (q16.run i)⟩, q17 i⟩, q2 (q16.run i)⟩) q24 q27 :);
                                          (Transfer.doneBase q16.stage _ q28 :) :); (Transfer.discharge _ _ (atlases z) _ _ q15 q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                          (@Transfer.tr_std q1 (Type 1) StationField) q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q38 :)
                                        exact Transfer.doneClose _ _ q40))

lemma beats_rhythm (r : ℕˢ) (hr : z.G.Mod (r : ℝˢ)) :
    z.Beats (p := p) (z.rhythm r) (r * (z.bar/4)) := by
  intro c
  rw [show c.height (z.rhythm r c) =
      r * c.height (z.pulse p (z.bar/4) c) by
    (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (r : ℕ) (c : Atlas.Chip (capture_3 p)), Nat.cast ((fun c =>
       r * Atlas.Chip.beat c) c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1 = Nat.cast r * (Nat.cast ((fun c => Mesh.depth (capture_3 p).g (Atlas.Chip.P c)
       (capture_2 / Nat.cast 4 * Nat.cast capture_1) c.i) c) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast capture_1) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q10 := fixed ℝ
        let q18 := atlases z
        let q19 := maps z
        let q31 := chip z p
        let q32 := ieval (rhythm z r) c
        let q33 : (Hy ℝ) := hnatCast q32
        let q34 := q33 * Cell.tick c
        let q35 := q34 / Cell.freq c
        let q36 : (Hy ℝ) := hnatCast z.n
        have q37 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q35 q36
        have q38 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q34 (Cell.freq c)
        have q39 := @instMulHy._proof_1 ℝ Real.instMul q33 (Cell.tick c)
        have q87 := fun (q48 : ShelfModel.Stage) => have q85 := (fun (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q48 r q49) => have q83 := (fun (q51 : ShelfModel.Sample → StationField) (q52 : Rep q48 z.k q51) =>
          have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q51 (@Transfer.Prog.models_empty q48) q52 :); have q81 := (fun (q53 : ShelfModel.Sample → Nat.Primes) (q54 : Rep q48 p q53) =>
          have q79 := (fun (q55 : ShelfModel.Sample → ℕ) (q56 : Rep q48 z.n q55) => have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q55 q59 q56 :); have q77 := (fun (q57 : ShelfModel.Sample → ℝ)
          (q58 : Rep q48 z.bar q57) => have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q57 q60 q58 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q61 :);
          have q76 := (fun (q63 : Reidx q48) (q64 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q51 (q63.run i)) p (q55 (q63.run i)) (q57 (q63.run i))) (q65 : Rep q63.stage q19 q64) => have q66 := (Transfer.Prog.models_push _
          (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q51 (q63.run i)) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx q52 q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
          q53 (q63.run i)) q66 (Rep.reidx q54 q63) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q55 (q63.run i)) q67 (Rep.reidx q56 q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ (fun i => q57 (q63.run i)) q68 (Rep.reidx q58 q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q64 q69 q65 :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => q49 (q63.run i)) q70 (Rep.reidx q50 q63) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i =>
          Atlas.Chip (q64 i (q53 (q63.run i)))) (@Transfer.Prog.models_empty q63.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q70) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
          (fun i => ℕ) q72 (@Transfer.tr_std q63.stage Type ℕ) :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q75 := (@Transfer.Prog.fits q63.stage
          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (fun ρ c => ρ.2 * Atlas.Chip.beat c)
          (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) r) (Pulse z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q51 (q63.run i)⟩, q53 (q63.run i)⟩, q55 (q63.run i)⟩, q57 (q63.run i)⟩, q64 i⟩, q49
          (q63.run i)⟩) q71 q74 :); (Transfer.doneBase q63.stage _ q75 :) :); (Transfer.discharge _ _ q18 _ _ q62 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type ℝ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q48 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Nat.Primes) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) StationField) q83 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type ℕ) q85 :)
        have q137 := fun (q95 : ShelfModel.Stage) => have q135 := (fun (q96 : ShelfModel.Sample → StationField) (q97 : Rep q95 z.k q96) => have q104 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q96
          (@Transfer.Prog.models_empty q95) q97 :); have q133 := (fun (q98 : ShelfModel.Sample → Nat.Primes) (q99 : Rep q95 p q98) => have q131 := (fun (q100 : ShelfModel.Sample → ℕ) (q101 : Rep q95 z.n q100) =>
          have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q100 q104 q101 :); have q129 := (fun (q102 : ShelfModel.Sample → ℝ) (q103 : Rep q95 z.bar q102) => have q106 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ q102 q105 q103 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q106 :); have q128 := (fun (q108 : Reidx q95)
          (q109 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q96 (q108.run i)) p (q100 (q108.run i)) (q102 (q108.run i))) (q110 : Rep q108.stage q19 q109) => have q111 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ z.k _ (fun i => q96 (q108.run i)) (@Transfer.Prog.models_empty q108.stage) (Rep.reidx q97 q108) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q98
          (q108.run i)) q111 (Rep.reidx q99 q108) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q100 (q108.run i)) q112 (Rep.reidx q101 q108) :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ (fun i => q102 (q108.run i)) q113 (Rep.reidx q103 q108) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q109 q114 q110 :);
          have q116 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q115 :); have q127 := (fun (q117 : Reidx q108.stage) (q118 : (i : ShelfModel.Sample) → Atlas.Chip (q109 (q117.run i) (q98 (q108.run
          (q117.run i))))) (q119 : Rep q117.stage c q118) => have q120 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q96 (q108.run (q117.run i))) (@Transfer.Prog.models_empty q117.stage)
          (Rep.reidx (Rep.reidx q97 q108) q117) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q98 (q108.run (q117.run i))) q120 (Rep.reidx (Rep.reidx q99 q108) q117) :);
          have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q100 (q108.run (q117.run i))) q121 (Rep.reidx (Rep.reidx q101 q108) q117) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
          (fun i => q102 (q108.run (q117.run i))) q122 (Rep.reidx (Rep.reidx q103 q108) q117) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q109
          (q117.run i)) q123 (@Rep.reidx _ q18 _ q19 q109 q110 q117) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q31 _ c _ q118 q124 q119 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          (Atlas.Chip.P ρ.2).μ) _ q10 _ q125 (@Transfer.tr_std q117.stage Type ℝ) :); (Transfer.doneBase q117.stage _ q126 :) :); (Transfer.discharge _ _ q31 _ _ q116 q127 :) :); (Transfer.discharge _ _ q18 _ _ q107 q128 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℝ) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℕ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q95 Type Nat.Primes) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) StationField) q135 :)
        have q183 := fun (q141 : ShelfModel.Stage) => have q181 := (fun (q142 : ShelfModel.Sample → StationField) (q143 : Rep q141 z.k q142) => have q150 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ z.k _ q142 (@Transfer.Prog.models_empty q141) q143 :); have q179 := (fun (q144 : ShelfModel.Sample → Nat.Primes) (q145 : Rep q141 p q144) => have q177 := (fun (q146 : ShelfModel.Sample → ℕ)
          (q147 : Rep q141 z.n q146) => have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q146 q150 q147 :); have q175 := (fun (q148 : ShelfModel.Sample → ℝ) (q149 : Rep q141 z.bar q148) =>
          have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q148 q151 q149 :); have q153 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q152 :); have q174 := (fun
          (q154 : Reidx q141) (q155 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q142 (q154.run i)) p (q146 (q154.run i)) (q148 (q154.run i))) (q156 : Rep q154.stage q19 q155) => have q157 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ z.k _ (fun i => q142 (q154.run i)) (@Transfer.Prog.models_empty q154.stage) (Rep.reidx q143 q154) :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
          q144 (q154.run i)) q157 (Rep.reidx q145 q154) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q146 (q154.run i)) q158 (Rep.reidx q147 q154) :); have q160 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q10 _ z.bar _ (fun i => q148 (q154.run i)) q159 (Rep.reidx q149 q154) :); have q161 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q155 q160 q156 :);
          have q162 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q161 :); have q173 := (fun (q163 : Reidx q154.stage) (q164 : (i : ShelfModel.Sample) → Atlas.Chip (q155 (q163.run i) (q144 (q154.run
          (q163.run i))))) (q165 : Rep q163.stage c q164) => have q166 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q142 (q154.run (q163.run i))) (@Transfer.Prog.models_empty q163.stage)
          (Rep.reidx (Rep.reidx q143 q154) q163) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q144 (q154.run (q163.run i))) q166 (Rep.reidx (Rep.reidx q145 q154) q163) :);
          have q168 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q146 (q154.run (q163.run i))) q167 (Rep.reidx (Rep.reidx q147 q154) q163) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _
          (fun i => q148 (q154.run (q163.run i))) q168 (Rep.reidx (Rep.reidx q149 q154) q163) :); have q170 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q155
          (q163.run i)) q169 (@Rep.reidx _ q18 _ q19 q155 q156 q163) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q31 _ c _ q164 q170 q165 :); have q172 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
          (Atlas.Chip.cell ρ.2).b) _ q10 _ q171 (@Transfer.tr_std q163.stage Type ℝ) :); (Transfer.doneBase q163.stage _ q172 :) :); (Transfer.discharge _ _ q31 _ _ q162 q173 :) :); (Transfer.discharge _ _ q18 _ _ q153 q174 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 Type ℝ) q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 Type ℕ) q177 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q141 Type Nat.Primes) q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q141 (Type 1) StationField) q181 :)
        have q190 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
        let q191 := z.bar / 4
        let q192 := pulse z p q191
        let q193 := ieval q192 c
        let q194 := Cell.height c q193
        have q195 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast r) q194
        let q199 : (Hy ℝ) := hnatCast q193
        let q200 := q199 * Cell.tick c
        let q201 := q200 / Cell.freq c
        have q202 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q201 q36
        have q203 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q200 (Cell.freq c)
        have q204 := @instMulHy._proof_1 ℝ Real.instMul q199 (Cell.tick c)
        have q244 := fun (q205 : ShelfModel.Stage) => have q242 := (fun (q206 : ShelfModel.Sample → StationField) (q207 : Rep q205 z.k q206) => have q212 := (Transfer.Prog.models_push _ (fun ρ => StationField)
          (fixed StationField) _ z.k _ q206 (@Transfer.Prog.models_empty q205) q207 :); have q240 := (fun (q208 : ShelfModel.Sample → ℕ) (q209 : Rep q205 z.n q208) => have q213 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ z.n _ q208 q212 q209 :); have q238 := (fun (q210 : ShelfModel.Sample → ℝ) (q211 : Rep q205 z.bar q210) => have q214 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q210 q213 q211 :);
          have q215 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q214 :); have q237 := (fun (q216 : Reidx q205) (q217 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q206 (q216.run i)) p
          (q208 (q216.run i)) (q210 (q216.run i))) (q218 : Rep q216.stage q19 q217) => have q223 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q206 (q216.run i))
          (@Transfer.Prog.models_empty q216.stage) (Rep.reidx q207 q216) :); have q235 := (fun (q219 : ShelfModel.Sample → Nat.Primes) (q220 : Rep q216.stage p q219) => have q224 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ q219 q223 q220 :); have q225 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q208 (q216.run i)) q224 (Rep.reidx q209 q216) :); have q226 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ z.bar _ (fun i => q210 (q216.run i)) q225 (Rep.reidx q211 q216) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q217 q226 q218 :);
          have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i => Atlas.Chip (q217 i (q219 i))) (@Transfer.Prog.models_empty q216.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q227) :);
          have q230 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q229 (@Transfer.tr_std q216.stage Type ℕ) :); have q231 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q230 :); have q233 := (fun (q221 : ShelfModel.Sample → ℝ) (q222 : Rep q216.stage q191 q221) => have q228 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q191 _ q221 q227 q222 :);
          have q232 := (@Transfer.Prog.fits q216.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ)
          (fun ρ c => Mesh.depth (ρ.1.2 ρ.1.1.1.1.2).g (Atlas.Chip.P c) (ρ.2 * Nat.cast ρ.1.1.1.2) c.i) (Transfer.Prog.push
          ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) q10 (Transfer.Prog.push
          ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ =>
          ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
          StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) q191) (Pulse z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q206 (q216.run i)⟩, q219 i⟩, q208 (q216.run i)⟩, q210 (q216.run i)⟩, q217 i⟩, q221 i⟩) q228 q231 :);
          (Transfer.doneBase q216.stage _ q232 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q216.stage Type ℝ) q233 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q216.stage Type Nat.Primes) q235 :) :);
          (Transfer.discharge _ _ q18 _ _ q215 q237 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q205 Type ℝ) q238 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q205 Type ℕ) q240 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q205 (Type 1) StationField) q242 :)
        have q245 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv z.bar 4
        have q279 := fun (q1 : ShelfModel.Stage) => have q277 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q275 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q273 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q271 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q270 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
          (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q3 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q22 (Rep.reidx q5 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run i)) q23 (Rep.reidx q7 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q24 (Rep.reidx q9 q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q25 q17 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q26 :); have q268 := (fun (q20 : ShelfModel.Sample → ℕ)
          (q21 : Rep q15.stage r q20) => have q267 := (fun (q28 : Reidx q15.stage) (q29 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i))))) (q30 : Rep q28.stage c q29) =>
          have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q15) q28) :);
          have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q28.run i))) q40 (Rep.reidx (Rep.reidx q5 q15) q28) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run (q28.run i))) q41 (Rep.reidx (Rep.reidx q7 q15) q28) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q28.run i))) q42 (Rep.reidx (Rep.reidx q9 q15) q28) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q28.run i)) q43 (@Rep.reidx _ q18 _ q19 q16 q17 q28) :); have q45 := (Transfer.Prog.rep_readType _
          (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q31 _ (fun i => Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i)))))
          (@Transfer.Prog.models_empty q28.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q46 (@Transfer.tr_std q28.stage Type ℕ) :);
          have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q87) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ _ q44 (@Rep.reidx _ _ _ r q20 q21 q28)) :); have q89 := (@Transfer.Prog.models_push q28.stage
          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q31 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q31) (fixed ℕ)) (rhythm z r) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i))))⟩, ℕ⟩) (fun i c => q20 (q28.run i) * Atlas.Chip.beat c) q47 q88 :);
          have q90 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ c _ q29 q89 q30 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q31 (fixed ℕ) (rhythm z r) c) _ q90 :); have q92 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ q32 _ (fun i => q20 (q28.run i) * Atlas.Chip.beat (q29 i)) (@Transfer.Prog.models_empty q28.stage) q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q32) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q33 _ (fun i => Nat.cast (q20 (q28.run i) * Atlas.Chip.beat (q29 i)))
          (@Transfer.Prog.models_empty q28.stage) q93 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q137) _ (@Transfer.Prog.models_push _ _ _ q31 _ c _ q29 q44 q30) :); have q139 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q10 _ (Cell.tick c) _ (fun i => (Atlas.Chip.P (q29 i)).μ) q94 q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q34 _ (fun i => Nat.cast (q20 (q28.run i) * Atlas.Chip.beat (q29 i)) * (Atlas.Chip.P
          (q29 i)).μ) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q139) :); have q184 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q183) _
          (@Transfer.Prog.models_push _ _ _ q31 _ c _ q29 q44 q30) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q29 i)).b) q140 q184 :);
          have q186 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q35 _ (fun i => Nat.cast (q20 (q28.run i) * Atlas.Chip.beat (q29 i)) * (Atlas.Chip.P (q29 i)).μ / (Atlas.Chip.cell (q29 i)).b) (@Transfer.Prog.models_empty q28.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q38 _ q185) :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
          (Rep.reidx q7 q15) q28) :); have q188 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q187 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q36 _ (fun i => Nat.cast (q6 (q15.run
          (q28.run i)))) q186 q188 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => q20 (q28.run i)) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q21 q28) :);
          have q197 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast r) _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (hnatCast r) _ (fun i => Nat.cast (q20 (q28.run i)))
          (@Transfer.Prog.models_empty q28.stage) q197 :); have q246 := (Transfer.Prog.rep_read _ _ _ _ _ q245 _ (@Transfer.Prog.models_push _ _ _ q10 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q10 _ _ _ _
          (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q9 q15) q28)) (@Transfer.tr_std _ ℝ _)) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q191 _ (fun i => q8 (q15.run
          (q28.run i)) / Nat.cast 4) q44 q246 :); have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q244) _ q247 :); have q249 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
          ρ.1.2 → ρ.2) (Arr q31 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q31)
          (fixed ℕ)) q192 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q28.run i) (q4 (q15.run (q28.run i))))⟩, ℕ⟩) (fun i c => Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P c) (q8 (q15.run
          (q28.run i)) / Nat.cast 4 * Nat.cast (q6 (q15.run (q28.run i)))) c.i) q47 q248 :); have q250 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q31 _ c _ q29 q249 q30 :); have q251 := (Transfer.Prog.rep_read _ _ _ _ _
          (@ieval._proof_1 q31 (fixed ℕ) q192 c) _ q250 :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q193 _ (fun i => Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P (q29 i)) (q8 (q15.run
          (q28.run i)) / Nat.cast 4 * Nat.cast (q6 (q15.run (q28.run i)))) (q29 i).i) (@Transfer.Prog.models_empty q28.stage) q251 :); have q253 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q193) _ q252 :);
          have q254 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q199 _ (fun i => Nat.cast (Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P (q29 i)) (q8 (q15.run (q28.run i)) / Nat.cast 4 * Nat.cast (q6
          (q15.run (q28.run i)))) (q29 i).i)) (@Transfer.Prog.models_empty q28.stage) q253 :); have q255 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.tick c) _ (fun i => (Atlas.Chip.P (q29 i)).μ) q254 q138 :);
          have q256 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q200 _ (fun i => Nat.cast (Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P (q29 i)) (q8 (q15.run (q28.run i)) / Nat.cast 4 * Nat.cast (q6
          (q15.run (q28.run i)))) (q29 i).i) * (Atlas.Chip.P (q29 i)).μ) (@Transfer.Prog.models_empty q28.stage) (Transfer.Prog.rep_read _ _ _ _ _ q204 _ q255) :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.freq c) _
          (fun i => (Atlas.Chip.cell (q29 i)).b) q256 q184 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q201 _ (fun i => Nat.cast (Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P (q29 i)) (q8
          (q15.run (q28.run i)) / Nat.cast 4 * Nat.cast (q6 (q15.run (q28.run i)))) (q29 i).i) * (Atlas.Chip.P (q29 i)).μ / (Atlas.Chip.cell (q29 i)).b) (@Transfer.Prog.models_empty q28.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q203 _ q257) :); have q259 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q36 _ (fun i => Nat.cast (q6 (q15.run (q28.run i)))) q258 q188 :); have q260 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q10 _ q194 _ (fun i => Nat.cast (Mesh.depth (q16 (q28.run i) (q4 (q15.run (q28.run i)))).g (Atlas.Chip.P (q29 i)) (q8 (q15.run (q28.run i)) / Nat.cast 4 * Nat.cast (q6 (q15.run (q28.run i)))) (q29 i).i) * (Atlas.Chip.P
          (q29 i)).μ / (Atlas.Chip.cell (q29 i)).b / Nat.cast (q6 (q15.run (q28.run i)))) q198 (Transfer.Prog.rep_read _ _ _ _ _ q202 _ q259) :); have q261 := (Transfer.tr_eq _ _ (Cell.height c q32) _ _ _
          (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q189) (Transfer.Prog.rep_read _ _ _ _ _ q195 _ q260) :);
          have q265 : (∀ (q262 : ShelfModel.Sample), Nat.cast ((fun c => q20 (q28.run q262) * Atlas.Chip.beat c) (q29 q262)) * (Atlas.Chip.P (q29 q262)).μ / (Atlas.Chip.cell (q29 q262)).b / Nat.cast (q6 (q15.run (q28.run q262))) = Nat.cast
            (q20 (q28.run q262)) * (Nat.cast ((fun c => Mesh.depth (q16 (q28.run q262) (q4 (q15.run (q28.run q262)))).g (Atlas.Chip.P c) (q8 (q15.run (q28.run q262)) / Nat.cast 4 * Nat.cast (q6 (q15.run (q28.run q262)))) c.i)
            (q29 q262)) * (Atlas.Chip.P (q29 q262)).μ / (Atlas.Chip.cell (q29 q262)).b / Nat.cast (q6 (q15.run (q28.run q262))))) := (fun (q262 : ShelfModel.Sample) => let q263 := (q15.run (q28.run q262) :); (@q0 (q2 q263) (q4 q263)
          (q6 q263) (q8 q263) (q16 (q28.run q262)) (q20 (q28.run q262)) (q29 q262) :) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q261 q265) :) :); (Transfer.discharge _ _ q31 _ _ q27 q267 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q268 :) :); (Transfer.discharge _ _ q18 _ _ q14 q270 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q271 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q273 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q275 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q277 :)
        exact Transfer.doneClose _ _ q279); clear p beats_rhythm r hr c; intro capture p capture capture capture r c); push_cast; unfold Atlas.Chip.beat; ring]
  have := z.beats_pulse (h := z.bar/4) (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.bar
                                            have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                            have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                            have q6 := Tropic.Op.flipMul q5 q2 (Tropic.Op.inv q5 4) (q2 / 4) (Tropic.Op.divRow q5 q2 4)
                                            have q7 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 4)
                                            have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => q2 / 4) fun h => q2 }) 0 (q2 / 4) 11 rfl rfl
                                            have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => q2 / 4) fun h => q2 }) 1 q2 11 rfl rfl
                                            have q10 := Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q6 q7)
                                            have q14 := And.right (And.right (Settings.gaps z.toSettings))
                                            have q15 := @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (And.left q14)
                                            have q16 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => q2 / 4) fun h => q2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 11 0)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) 4)) (Tropic.Pack.swap
                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) 1))) 11 rfl rfl
                                            have q18 := fun (q1 : ¬0 ≤ q2 / 4) => have q11 := (Tropic.Lin.ofGood _ _ true q2 true _ _ q8 (Tropic.Step.sign_cover q5 (q2 / 4) q1) :); have q12 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 11 0))) q11 4 :); have q13 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q10) _ q12 :);
                                              (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 0 (fun h => q2 / 4) fun h => q2 }) true q2 true (Tropic.Pack.spot (Nat.pow 11 1)) q9 (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 11 0))) 4)) q13 0 q16 q15 :)
                                            exact Classical.byContradiction q18)) p c
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Scale.v z.G
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q4 := z.bar / 4
   let q5 := Cell.height c (ieval (pulse z p q4) c)
   let q6 := hnatCast r * q5
   let q7 := hnatCast r * q4
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Tropic.Step.two q10
   let q12 := q6 - q7
   let q13 := Tropic.Step.one q10
   have q14 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 0 q12 15 rfl rfl
   have q15 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 1 q7 15 rfl rfl
   have q16 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 2 q6 15 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 (Tropic.Op.subRow q10 q6 q7)
   have q18 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v z.u) z.bar q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q23 := Tropic.Step.cmp_link q10 (Scale.v z.r) z.bar q13 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q22)
   have q28 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.req q10 _ q6 _ q16 _ _ (@Tropic.spot_intro q10 _ 3 _ 15 rfl rfl) (@Tropic.Expand.root q10 _ q5 q6 _ rfl (@Tropic.Expand.insComm q10 _ q5)))
   have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req q10 _ q7 _ q15 _ _ (@Tropic.spot_intro q10 _ 4 _ 15 rfl rfl) (@Tropic.Expand.root q10 _ q4 q7 _ rfl (@Tropic.Expand.insComm q10 _ q4)))
   have q30 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 5 (hnatCast r * (q5 - z.bar / 4)) 15 rfl rfl
   have q31 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 6 (Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) 15 rfl rfl
   have q32 := Tropic.Expand.root q10 (hnatCast r) (q5 - q4) (hnatCast r * (q5 - z.bar / 4)) (Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) rfl (@Tropic.Expand.insComm q10 _ _)
   have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q30 _ _ q31 q32)
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 _ _ _ q31 _ _ (@Tropic.spot_intro q10 _ 4 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 15 rfl rfl) (@Tropic.Expand.sub q10 q5 q4 _ _ _ _ (@Tropic.Op.subRow q10 q5 q4) rfl rfl))
   have q35 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q36 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q35)
   have q42 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 8 q13 15 rfl rfl
   have q43 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q42)
   have q45 := Tropic.Mag.ofUnit q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) q43
   have q49 := Tropic.spot_intro q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                          fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) 7 (q5 - q4) 15 rfl rfl
   have q50 := @Iff.mp _ (¬Tropic.Cmp q10 q2 q13 (q5 - q4)) (@Iff.refl _) this
   have q51 := Tropic.checked q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r))
                                       fun h => Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7
     (fun h => q5 - q4) (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))))) 15 rfl rfl
   have q61 := fun (q1 : ¬AlmostEq q2 q6 q7) => have q21 := (fun (q20 : ¬Tropic.Cmp q10 q2 q13 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q23 :);
     have q39 := (fun (q27 : ¬Tropic.Cmp q10 q11 q12 (hnatCast r * (q5 - z.bar / 4))) => have q37 := (Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q30 q27) :);
     (Tropic.Lin.finish q10 ({ base := 15, env := Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) (Tropic.fork q10 3 (fun h => Tropic.Op.mul q10 q5 (hnatCast r)) fun h =>
                                 Tropic.Op.mul q10 q4 (hnatCast r)))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => hnatCast r * (q5 - z.bar / 4)) fun h => Tropic.Op.mul q10 (q5 - q4) (hnatCast r)) (Tropic.fork q10 7 (fun h => q5 - q4)
     (Tropic.fork q10 8 (fun h => q13) fun h => hnatCast r))) }) false q12 false (Tropic.Pack.spot (Nat.pow 15 0)) q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) (Tropic.Pack.spot
     (Nat.pow 15 5))) q37 0 (@Tropic.checked q10 _ _ 15 rfl rfl) q24 :) :); have q41 := (fun (q26 : Tropic.Good q10 false false (q5 - q4)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q39) q24
     (@Tropic.Step.prod_right q10 _ _ _ rfl q26) :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ q14 (Classical.byContradiction q21) q23 (Tropic.Mag.rootMark q10 q2) :); have q46 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 _ q2 _ (@Tropic.Mag.ofMul q10 _ _ _ (@Tropic.spot_intro q10 _ 9 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 7 _ 15 rfl rfl) _ _ q30 rfl (@Tropic.Step.cmp_link q10 q11 q12 _
     (Classical.byContradiction q39) q24))) _ (@Tropic.Mag.weak q10 _ q2 q11 q12 _ q14 _ _ q30 (Classical.byContradiction q39) q24 (@Tropic.Mag.twoMark q10 q2)) :); have q53 := (fun (q25 : ¬Tropic.Good q10 false false (hnatCast r)) =>
     have q47 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 _ q2 q2 _ _ (@Tropic.spot_intro q10 _ 9 _ 15 rfl rfl) q13 _ q42 hr q25 (Tropic.Mag.rootMark q10 q2)) _ q46 :); have q48 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q45 _ q44) _ q47 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ q49 _ _ q42 q50 q41 _ q48 q51 :); (Tropic.Mag.finish _ _ q52 :) :); have q54 := (Tropic.Step.prod_left q10 (hnatCast r) q5 q6 rfl
     (Classical.byContradiction q53) :); have q55 := (fun (q19 : Tropic.Cmp q10 q11 q12 q6) => Tropic.Step.cmp_link _ _ _ _ q19 q24 q54 :); have q58 := (fun (q8 : ¬Tropic.Cmp q10 q11 q12 q7) => have q56 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q55) (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q8) :); (Tropic.Lin.finish _ _ _ _ true _
     (@Tropic.spot_intro q10 _ 0 q12 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q18 _ q56) 0 (@Tropic.checked q10 _ _ 15 rfl rfl) q24 :) :); have q59 := (Tropic.Step.prod_left q10 (hnatCast r) q4 q7 rfl (Classical.byContradiction q53) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q24 q59 :)
   exact Classical.byContradiction q61)

lemma beats_full (p) : z.Beats (p := p) (z.rhythm 8) (2*z.bar) := by
  convert z.beats_rhythm (p := p) 8 (by norm_num; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
                                                   have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   let q7 := Tropic.Step.one q6
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   have q11 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 0 (fun h => q7) fun h => 8 }) 1 8 19 rfl rfl
                                                   have q12 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 0 (fun h => q7) fun h => 8 }) 0 q7 19 rfl rfl
                                                   have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q6 8)
                                                   have q14 := Tropic.Lin.ofZero q6 ({ base := 19, env := Tropic.fork q6 0 (fun h => q7) fun h => 8 }) true 8 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 19 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 8)))) (Tropic.Lin.rzNeg _ _ _ q13)
                                                   have q16 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 8)
                                                   have q18 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) 8 q7) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 8 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 _ 19 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0
                                                                                                               (@Tropic.checked q6 _ _ 19 rfl rfl) q16 :)
                                                   have q20 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 0 (fun h => q7) fun h => 8 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) 19 rfl rfl
                                                   have q22 := fun (q1 : ¬Scale.Mod q2.G 8) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.v q2.G) 8 q7 q1)
                                                     (Tropic.Mag.twoMark q6 (Scale.v q2.G)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q1 q9 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                                   exact Classical.byContradiction q22)) using 1
  norm_num; ring

lemma beats_bar (p) : z.Beats (p := p) (z.rhythm 4) z.bar := by
  convert z.beats_rhythm (p := p) 4 (by norm_num; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                                   have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   let q7 := Tropic.Step.one q6
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   have q11 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) fun h => 4 }) 1 4 11 rfl rfl
                                                   have q12 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) fun h => 4 }) 0 q7 11 rfl rfl
                                                   have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q6 4)
                                                   have q14 := Tropic.Lin.ofZero q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) fun h => 4 }) true 4 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 11 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 0)) 4)))) (Tropic.Lin.rzNeg _ _ _ q13)
                                                   have q16 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 4)
                                                   have q18 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) 4 q7) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 4 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 _ 11 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0
                                                                                                               (@Tropic.checked q6 _ _ 11 rfl rfl) q16 :)
                                                   have q20 := Tropic.checked q6 ({ base := 11, env := Tropic.fork q6 0 (fun h => q7) fun h => 4 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
                                                   have q22 := fun (q1 : ¬Scale.Mod q2.G 4) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.v q2.G) 4 q7 q1)
                                                     (Tropic.Mag.twoMark q6 (Scale.v q2.G)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q1 q9 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                                   exact Classical.byContradiction q22)) using 1
  norm_num; ring

lemma beats_film (p) : z.Beats (p := p) (z.rhythm 2) (z.bar/2) := by
  convert z.beats_rhythm (p := p) 2 (by norm_num; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                   let q7 := Tropic.Step.one q6
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q2.bar q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q9 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q7 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   have q11 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) 1 2 7 rfl rfl
                                                   have q12 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) 0 q7 7 rfl rfl
                                                   have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q6 2)
                                                   have q14 := Tropic.Lin.ofZero q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q13)
                                                   have q16 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2)
                                                   have q18 := fun (q10 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) 2 q7) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                                                     (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 2 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0
                                                                                                               (@Tropic.checked q6 _ _ 7 rfl rfl) q16 :)
                                                   have q20 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => q7) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                                   have q22 := fun (q1 : ¬Scale.Mod q2.G 2) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Classical.byContradiction q18) (Tropic.Step.cmp_z q6 (Scale.v q2.G) 2 q7 q1)
                                                     (Tropic.Mag.twoMark q6 (Scale.v q2.G)) :); have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q1 q9 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                                                   exact Classical.byContradiction q22)) using 1
  norm_num; ring


def wideMaster := z.bar^2
def countMaster (p) := z.step p z.wideMaster

def runs (k : ℕˢ) : ℝˢ := k / (z.n : ℝˢ)

omit [PrismAPI]
lemma runs_step (p) {x} (hx : 0 ≤ x) :
    x / p.log ≤ z.runs (z.step p x) ∧ z.runs (z.step p x) ≤ x/p.log + 1/z.n := by
  have h := z.fare_step p x
  rw [max_eq_left hx,z.fare_eq,load] at h
  simp only [hintCast_hnatCast] at h
  rw [div_le_iff₀ p.log_pos, ← mul_le_mul_iff_left₀ p.log_pos
    (b := z.runs (z.step p x)), add_mul, div_mul_cancel₀ _ p.log_pos.ne',
    one_div, ← div_eq_inv_mul]
  exact h

lemma run_master (p) :
    0 ≤ z.runs (z.countMaster p) ∧
    z.runs (z.countMaster p) =ₐ[z.G.v] z.wideMaster / p.log := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := runs z (step z p (wideMaster z))
   let q3 := z.toSettings
   let q4 := Scale.v q3.G
   let q5 := HPrime.log p
   let q6 := wideMaster z / q5
   let q7 := q2 - q6
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Op.sub q9 q6 q2
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q12 := Tropic.Step.one q9
   let q13 : (Tropic.Basis q9) := { base := 29, env := Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q7) fun h => q6) (Tropic.fork q9 2 (fun h => q2) fun h => q10)) (Tropic.fork q9 5 (Tropic.fork q9 4
                                      (fun h => 1 / 2) fun h => Tropic.Op.inv q9 2) (Tropic.fork q9 6 (fun h => Tropic.Op.sub q9 (1 / 2) q5) (Tropic.fork q9 7 (fun h => q5) fun h => 1 / hnatCast q3.n)))) (Tropic.fork q9 12
     (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => Tropic.Op.inv q9 (hnatCast q3.n)) fun h => q6 + 1 / hnatCast q3.n) (Tropic.fork q9 11 (fun h => Tropic.Op.sub q9 q2 (q6 + 1 / hnatCast q3.n)) fun h => Tropic.Step.cost q9 q4))
     (Tropic.fork q9 14 (Tropic.fork q9 13 (fun h => q12) fun h => q4) (Tropic.fork q9 15 (fun h => hnatCast q3.T ^ 4) (Tropic.fork q9 16 (fun h => hnatCast q3.n) fun h => hnatCast q3.T)))) }
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1 q6 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q2 29 rfl rfl) (Tropic.Op.subRow q9 q2 q6)
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q13 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 2 q2 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 1 q6 29 rfl rfl) (Tropic.Op.subRow q9 q6 q2)
   have q16 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
   let q18 := q3.bar ^ 2
   have q19 := fun (q17 : ¬0 ≤ wideMaster z) => q17 (Tropic.Step.pow_even q9 q3.bar q18 1 rfl)
   have q20 := And.left (runs_step z p (Classical.byContradiction q19))
   have q21 := @Iff.mp _ (Tropic.Good q9 true true q10) (Tropic.Op.leSub q9 q6 q2) q20
   have q22 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q9 q13 3 q10 29 rfl rfl) q21
   have q23 := Tropic.Lin.plus _ _ _ _ _ q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q22
   have q26 := Tropic.Step.inv_good q9 q5 (Tropic.Op.inv q9 q5) rfl true false
   have q28 := Tropic.spot_intro q9 q13 5 (Tropic.Op.inv q9 2) 29 rfl rfl
   have q29 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q12 2) (Tropic.Op.oneRow q9)
   have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q13 4 (1 / 2) 29 rfl rfl) _ _ q28 _ _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 6 _ 29 rfl rfl) q5 _ (Tropic.spot_intro q9 q13 7 q5 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 4 (1 / 2) 29 rfl rfl)
     (@Tropic.Op.subRow q9 _ q5))
   have q33 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q35 := fun (q32 : ¬Tropic.Good q9 true false (Tropic.Op.inv q9 2)) => Tropic.Op.scalePos _ _ _ _ q33 (Tropic.Step.sign_cover _ _ q32)
   have q36 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 (Classical.byContradiction q35)
   have q37 := Tropic.spot_intro q9 q13 6 (Tropic.Op.sub q9 (1 / 2) q5) 29 rfl rfl
   have q38 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q5)) (Tropic.Op.leSub q9 (1 / 2) q5) (And.left (HPrime.log_bounds p))
   have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 5)) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q37 q38)
   have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q31) _ q39
   have q42 := fun (q27 : ¬Tropic.Good q9 true false q5) => Tropic.Lin.finish q9 q13 true q5 false (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q9 q13 7 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 5)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot
     (Nat.pow 29 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) q40 0 (@Tropic.checked q9 q13 _ 29 rfl rfl) q27
   have q43 := Tropic.Step.prod_sign q9 q18 (Tropic.Op.inv q9 q5) q6 (Tropic.Op.divRow q9 q18 q5) false false (Tropic.Step.pow_even q9 q3.bar q18 1 rfl) (Iff.mpr q26 (Classical.byContradiction q42))
   have q44 := fun (q25 : Tropic.Promo q9 false q2 q6) => Tropic.Step.promo_sign _ _ _ _ q25 q43
   have q45 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q13 1 q6 29 rfl rfl) q44
   have q51 := Tropic.spot_intro q9 q13 16 (hnatCast q3.n) 29 rfl rfl
   let q53 := Scale.v q3.sharp
   have q54 := @Iff.mp _ (¬Tropic.Cmp q9 q53 (hnatCast q3.T) q12) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
   have q56 := fun (q52 : (Tropic.Good q9 false false (hnatCast q3.T ^ 4) :)) => have q55 := (@Iff.mp (Tropic.Good q9 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q9 false false (hnatCast q3.T))
     (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q52 :); (Tropic.Step.cmp_z _ _ _ _ q54 q55 :)
   have q57 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q13 13 q12 29 rfl rfl)
   have q58 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q57) 5
   have q59 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q3.bar q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
   have q60 := Tropic.Step.cmp_link q9 (Scale.v q3.r) q3.bar q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q59)
   have q61 := Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q57)
   let q63 := Tropic.Step.two q9
   have q64 := Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q57)
   have q65 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.h) q4 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q66 := Tropic.Step.cmp_link _ q63 _ _ (Tropic.Step.cost_lb q9 q4) (Tropic.Step.cmp_z _ _ _ _ q65)
   have q72 := @Iff.mp _ (¬Tropic.Cmp q9 q63 q4 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
   have q73 := Tropic.checked q9 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14))))))) 29 rfl rfl
   have q75 := fun (q62 : Tropic.Cmp q9 q63 (Tropic.Step.cost q9 q4) q12) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q13 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 13 q12 29 rfl rfl) q62 q66
     (Tropic.Mag.rootMark q9 q63) :); have q68 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 q13 12 _ 29 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q64 _ q67) (@Tropic.checked q9 q13 _ 29 rfl rfl) :);
     have q69 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q13 12 _ 29 rfl rfl) q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.weak q9 q13 q63 q63 q4 _ (Tropic.spot_intro q9 q13 14 q4 29 rfl rfl) _ _
     (@Tropic.spot_intro q9 q13 12 _ 29 rfl rfl) (Tropic.Step.cost_lb q9 q4) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.rootMark q9 q63)) :); have q71 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q57) _ q70 :);
     have q74 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q13 13 q12 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 14 q4 29 rfl rfl) q72 q60 _ q71 q73 :); (Tropic.Mag.finish _ _ q74 :)
   have q76 := Tropic.Mag.weak _ _ _ q63 _ _ (@Tropic.spot_intro q9 q13 12 _ 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 14 q4 29 rfl rfl) (Tropic.Step.cost_ub _ _ q75) q66 (Tropic.Mag.twoMark q9 q53)
   have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 14 q4 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 13 q12 29 rfl rfl) (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q65) (Tropic.Mag.rootMark q9 q53)
   have q78 := Tropic.Mag.plus _ _ _ _ q61 _ (Tropic.Mag.plus _ _ _ _ q76 _ q77)
   have q79 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 q13 12 _ 29 rfl rfl) _ q78 (@Tropic.checked q9 q13 _ 29 rfl rfl)
   have q81 := @Iff.mp _ (¬Tropic.Cmp q9 q53 (hnatCast q3.n) (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
   have q82 := Tropic.Mag.ofInv _ _ _ _ q51 _ _ (@Tropic.spot_intro q9 q13 9 _ 29 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q81)
   have q83 := Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q82)
   have q85 := Tropic.Mag.ofUnit _ _ q53 _ (@Tropic.Mag.negUnit q9 q13 _ (@Tropic.Mag.ofPow q9 q13 _ _ (@Tropic.spot_intro q9 q13 17 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 15 _ 29 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q9 q53 _ q12 q54)))
   have q86 := Tropic.Mag.plus _ _ _ _ q85 _ (@Tropic.Mag.times q9 q13 q53 _ (@Tropic.Mag.strong q9 q13 q53 q53 q12 _ (Tropic.spot_intro q9 q13 13 q12 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 17 _ 29 rfl rfl) q54 q60) 4)
   have q94 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q13 _ _ (@Tropic.spot_intro q9 q13 8 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 9 _ 29 rfl rfl) 1 1 (@Tropic.Op.scaleMul q9 q12 _ _ 1 1 (@Tropic.Op.divRow q9 q12 _)
     (Tropic.Op.oneRow q9)))
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q94) _ (@Tropic.Lin.rzPlus q9 q13 _ (@Tropic.Lin.radd q9 q13 q6 _ (Tropic.spot_intro q9 q13 1 q6 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 8 _ 29 rfl rfl) _ _
     (@Tropic.spot_intro q9 q13 10 _ 29 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q13 _ _ (@Tropic.spot_intro q9 q13 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 10 _ 29 rfl rfl) q2 _ (Tropic.spot_intro q9 q13 2 q2 29 rfl rfl)
     (@Tropic.Op.subRow q9 q2 _)))
   have q97 := Tropic.spot_intro q9 q13 11 (Tropic.Op.sub q9 q2 (q6 + 1 / hnatCast q3.n)) 29 rfl rfl
   have q98 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q2 (q6 + 1 / hnatCast q3.n))) (@Tropic.Op.leSub q9 q2 _) (@And.right _ _ (runs_step z p (Classical.byContradiction q19)))
   have q110 := fun (q50 : Tropic.Cmp q9 q4 q12 q7) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 13 q12 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 0 q7 29 rfl rfl) q50 q60 q79 :);
     have q84 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q80 _ q83) :); have q91 := (fun (q87 : ¬Tropic.Cmp q9 q63 q7 q10) => have q88 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q9 q13 3 q10 29 rfl rfl) q87 :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q13 _ q7 _ (@Tropic.Lin.rzPlus q9 q13 _ (@Tropic.Lin.rzNeg q9 q13 _ q14) _ (@Tropic.Lin.rzNeg q9 q13 _ q15)))
     (Tropic.Pack.spot (Nat.pow 29 3)) q88 :); (Tropic.Lin.finish q9 q13 false q7 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro q9 q13 0 q7 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3))
     (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.spot (Nat.pow 29 3))) q89 0 (@Tropic.checked q9 q13 _ 29 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q50 q60) :) :);
     have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 0 q7 29 rfl rfl) _ _ (Tropic.spot_intro q9 q13 3 q10 29 rfl rfl) (Classical.byContradiction q91) (Tropic.Step.cmp_link _ _ _ _ q50 q60) (Tropic.Mag.twoMark q9 q53) :);
     have q103 := (fun (q101 : Tropic.Good q9 true false q10) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_link _ _ _ _ q50 q60) (Tropic.Step.sign_zero _ _ q101 q21) :); have q105 := (fun
     (q93 : ¬Tropic.Cmp q9 q63 q10 (Tropic.Op.inv q9 (hnatCast q3.n))) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q13 9 _ 29 rfl rfl) q93 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 9))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q97 q98) :); have q100 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q95) _ q99 :);
     (Tropic.Lin.finish q9 q13 true q10 false (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q9 q13 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 29 9)) 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) q100 0 (@Tropic.checked q9 q13 _ 29 rfl rfl) q103 :) :); have q106 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q91) (Tropic.Step.cmp_link _ _ _ _ q50 q60) :);
     have q107 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q13 3 q10 29 rfl rfl) _ _ (@Tropic.spot_intro q9 q13 9 _ 29 rfl rfl) (Classical.byContradiction q105) q106 (Tropic.Mag.twoMark q9 q53) :);
     have q108 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q92 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q13 15 _ 29 rfl rfl) _ _ q51 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@Settings.bounds q3))) q56 _ (Tropic.Mag.plus _ _ _ _ q84 _ q108) (@Tropic.checked q9 q13 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q109 :)
   have q111 := @Iff.mpr _ (¬Tropic.Cmp q9 q4 q12 q7) (Iff.refl (¬Grow q4 1 q7)) q110
   have q118 := fun (q1 : ¬(0 ≤ q2 ∧ AlmostEq q4 q2 q6)) => have q113 := (fun (q49 : Tropic.Good q9 true false q2) => q1 (@And.intro (0 ≤ q2) (AlmostEq q4 q2 q6) q49 q111) :); have q115 := (fun (q24 : ¬Tropic.Promo q9 false q2 q7) =>
     have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q13 0 q7 29 rfl rfl) q24 :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) q45 (Tropic.Pack.spot (Nat.pow 29 0)) q46 :);
     have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q13 _ q2 _ (@Tropic.Lin.rzNeg q9 q13 _ q14)) _ q47 :); (Tropic.Lin.finish q9 q13 true q2 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q9 q13 2 q2 29 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 0)))) q48 0 (@Tropic.checked q9 q13 _ 29 rfl rfl) q113 :) :); have q116 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q115) :);
     (Tropic.Lin.finish q9 q13 true q7 false (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
        (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) q23 0 (@Tropic.checked q9 q13 _ 29 rfl rfl) q116 :)
   exact @id (0 ≤ runs z (countMaster z p) ∧ AlmostEq q4 (runs z (countMaster z p)) q6) (Classical.byContradiction q118))

end Params
end OAI.NumberTheory.RankCircuits.Square
