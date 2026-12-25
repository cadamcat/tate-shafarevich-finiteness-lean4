-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Wind
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Move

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

variable {A}
def gust (d : A.Chip → ℕ) : A.Wind := fun c => c.P.uu ^ d c
def ballast (e : ℤ) : A.Wind := fun c => c.P.pp ^ e

lemma gust_pen {I : Type} (d : A.Chip → ℕ) :
    (gust d).pen = (time d : A.Rod I I) := by
  funext c; apply LinearMap.ext; intro x
  change (↑(c.P.uu ^ d c) : c.P.F) • x = _
  rw [uu_pow]; exact algebraMap_smul _ _ x

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def gust (d : z.Pulse p) : z.Wind p := Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × (Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → ℕ)) (fun ρ => Atlas.Wind ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.gust (delta% ρ.2))
  (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip
  ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → ℕ) (Pulse z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) d) (winds z p) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q47 := fun (q1 : ShelfModel.Stage) => have q45 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q43 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q41 := (fun (q6 : ShelfModel.Sample → ℕ)
                                              (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q39 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q38 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8
                                              (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                              (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :);
                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                              (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                              (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 i (q4 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                              (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q23 (@Transfer.tr_std q14.stage Type ℕ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :); have q37 := (fun
                                              (q26 : Reidx q14.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run i) (q4 (q14.run (q26.run i)))) → ℕ) (q28 : Rep q26.stage d q27) => have q29 := (Transfer.Prog.models_push _
                                              (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q14) q26) :);
                                              have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q5 q14) q26) :);
                                              have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q26) :); have q32 := (Transfer.Prog.models_push _
                                              (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q9 q14) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                              (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run i)) q32 (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) _ d _ q27 q33 q28 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q33 :);
                                              have q36 := (@Transfer.Prog.fits q26.stage ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip
                                              (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.gust ρ.2) (Transfer.Prog.push
                                              ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p)
                                              (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                              ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                              (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                              (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) d) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q26.run i))⟩, q4 (q14.run (q26.run i))⟩, q6 (q14.run
                                              (q26.run i))⟩, q8 (q14.run (q26.run i))⟩, q15 (q26.run i)⟩, q27 i⟩) q34 q35 :); (Transfer.doneBase q26.stage _ q36 :) :); (Transfer.discharge _ _ (Pulse z p) _ _ q25 q37 :) :);
                                              (Transfer.discharge _ _ (atlases z) _ _ q13 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 Type ℕ) q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q43 :) :);
                                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q45 :)
                                            exact Transfer.doneClose _ _ q47))

def ballast (e : ℤˢ) : z.Wind p := Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × ℤ) (fun ρ => Atlas.Wind ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => Atlas.ballast (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) e) (winds z p) (by
                                       (set_option backward.isDefEq.respectTransparency false in
                                        rename_i qi1
                                        have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 e q2) => have q34 := (fun (q4 : ShelfModel.Sample → StationField) (q5 : Rep q1 z.k q4) =>
                                          have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q32 := (fun (q6 : ShelfModel.Sample → Nat.Primes)
                                          (q7 : Rep q1 p q6) => have q30 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q12 q9 :); have q28 := (fun
                                          (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q10 q13 q11 :); have q15 := (Transfer.Prog.rep_readType _
                                          (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q27 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q4 (q16.run i)) p (q8 (q16.run i))
                                          (q10 (q16.run i))) (q18 : Rep q16.stage (maps z) q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q4 (q16.run i))
                                          (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q5 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q16.run i)) q19 (Rep.reidx q7 q16) :);
                                          have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q16.run i)) q20 (Rep.reidx q9 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
                                          (fun i => q10 (q16.run i)) q21 (Rep.reidx q11 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q17 q22 q18 :);
                                          have q24 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ (fun i => q2 (q16.run i)) q23 (Rep.reidx q3 q16) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind
                                          (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q26 := (@Transfer.Prog.fits q16.stage
                                          ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
                                          Atlas.ballast ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ)
                                          (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                          (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar)
                                          (maps z)) e) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q4 (q16.run i)⟩, q6 (q16.run i)⟩, q8 (q16.run i)⟩, q10 (q16.run i)⟩, q17 i⟩, q2 (q16.run i)⟩) q24 q25 :);
                                          (Transfer.doneBase q16.stage _ q26 :) :); (Transfer.discharge _ _ (atlases z) _ _ q15 q27 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q28 :) :);
                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                          (@Transfer.tr_std q1 (Type 1) StationField) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q36 :)
                                        exact Transfer.doneClose _ _ q38))


set_option maxHeartbeats 4000000 in
def dplus (d e : z.Pulse p) : z.Pulse p := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × (Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → ℕ)) × (Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → ℕ)) (fun ρ =>
  Atlas.Chip ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) → ℕ) (fun ρ => (delta% (delta% ρ.1).2) + (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × (Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → ℕ)) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) → ℕ) (Pulse z p) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2)) → ℕ) (Pulse z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ =>
  ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p)
  (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) d) e) (Pulse z p) (by
                                               (set_option backward.isDefEq.respectTransparency false in
                                                rename_i qi1
                                                have q63 := fun (q1 : ShelfModel.Stage) => have q61 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                  (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q59 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q57 := (fun
                                                  (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q55 := (fun (q8 : ShelfModel.Sample → ℝ)
                                                  (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q54 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8
                                                  (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                                  (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17
                                                  (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _
                                                  (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
                                                  (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 i (q4 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q23 (@Transfer.tr_std q14.stage Type ℕ) :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                                  have q53 := (fun (q26 : Reidx q14.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run i) (q4 (q14.run (q26.run i)))) → ℕ) (q28 : Rep q26.stage d q27) =>
                                                  have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx
                                                  (Rep.reidx q3 q14) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run i))) q29 (Rep.reidx (Rep.reidx q5 q14) q26) :);
                                                  have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q26) :);
                                                  have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q9 q14) q26) :);
                                                  have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run i)) q32
                                                  (@Rep.reidx _ _ _ _ q15 q16 q26) :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 (q26.run i) (q4 (q14.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q34 :);
                                                  have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q35 (@Transfer.tr_std q26.stage Type ℕ) :);
                                                  have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q52 := (fun (q38 : Reidx q26.stage) (q39 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q26.run (q38.run i))
                                                  (q4 (q14.run (q26.run (q38.run i))))) → ℕ) (q40 : Rep q38.stage e q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run
                                                  (q26.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q26) q38) :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q26.run (q38.run i)))) q41 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q26) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                  (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q26.run (q38.run i)))) q42 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q26) q38) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                  (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q26.run (q38.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q26) q38) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q26.run (q38.run i))) q44 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q15 q16 q26) q38) :);
                                                  have q46 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) _ d _ (fun i => q27 (q38.run i)) q45 (@Rep.reidx _ _ _ d q27 q28 q38) :);
                                                  have q47 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (Pulse z p) _ e _ q39 q46 q40 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                  (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 (q26.run (q38.run i)) (q4 (q14.run (q26.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage)
                                                  (@Transfer.Prog.rep_readType _ _ _ _ _ q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q48
                                                  (@Transfer.tr_std q38.stage Type ℕ) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (@Transfer.Prog.fits q38.stage
                                                  ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) × (Atlas.Chip
                                                  (ρ.1.2 ρ.1.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push
                                                  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip
                                                  (ρ.1.2 ρ.1.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2))
                                                  (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ =>
                                                  (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                                                  ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) d) e) (Pulse z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run
                                                  (q26.run (q38.run i)))⟩, q4 (q14.run (q26.run (q38.run i)))⟩, q6 (q14.run (q26.run (q38.run i)))⟩, q8 (q14.run (q26.run (q38.run i)))⟩, q15 (q26.run (q38.run i))⟩, q27
                                                  (q38.run i)⟩, q39 i⟩) q47 q50 :); (Transfer.doneBase q38.stage _ q51 :) :); (Transfer.discharge _ _ (Pulse z p) _ _ q37 q52 :) :); (Transfer.discharge _ _ (Pulse z p) _ _ q25 q53 :) :);
                                                  (Transfer.discharge _ _ (atlases z) _ _ q13 q54 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                  (@Transfer.tr_std q1 Type ℕ) q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q59 :) :);
                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q61 :)
                                                exact Transfer.doneClose _ _ q63))
@[simp] lemma dplus_apply (d e : z.Pulse p) (c) : z.dplus d e c = d c + e c := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (d e : Atlas.Chip (capture_3 p) → ℕ) (c : Atlas.Chip
     (capture_3 p)), (d + e) c = d c + e c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      let q26 := GermKit.U.standard Type
      let q27 := chip z p
      let q34 := Pulse z p
      have q134 := fun (q68 : ShelfModel.Stage) => have q132 := (fun (q69 : ShelfModel.Sample → StationField) (q70 : Rep q68 z.k q69) => have q77 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q69
        (@Transfer.Prog.models_empty q68) q70 :); have q130 := (fun (q71 : ShelfModel.Sample → Nat.Primes) (q72 : Rep q68 p q71) => have q128 := (fun (q73 : ShelfModel.Sample → ℕ) (q74 : Rep q68 z.n q73) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q73 q77 q74 :); have q126 := (fun (q75 : ShelfModel.Sample → ℝ) (q76 : Rep q68 z.bar q75) => have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q75 q78 q76 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q79 :); have q125 := (fun (q81 : Reidx q68)
        (q82 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q69 (q81.run i)) p (q73 (q81.run i)) (q75 (q81.run i))) (q83 : Rep q81.stage q19 q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q69 (q81.run i)) (@Transfer.Prog.models_empty q81.stage) (Rep.reidx q70 q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q71 (q81.run i)) q84
        (Rep.reidx q72 q81) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q73 (q81.run i)) q85 (Rep.reidx q74 q81) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q75
        (q81.run i)) q86 (Rep.reidx q76 q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q82 q87 q83 :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q82 i (q71 (q81.run i)))) (@Transfer.Prog.models_empty q81.stage) q89 :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q90 (@Transfer.tr_std q81.stage Type ℕ) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q124 := (fun
        (q93 : Reidx q81.stage) (q94 : (i : ShelfModel.Sample) → Atlas.Chip (q82 (q93.run i) (q71 (q81.run (q93.run i)))) → ℕ) (q95 : Rep q93.stage d q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q69 (q81.run (q93.run i))) (@Transfer.Prog.models_empty q93.stage) (Rep.reidx (Rep.reidx q70 q81) q93) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q71 (q81.run (q93.run i))) q96 (Rep.reidx (Rep.reidx q72 q81) q93) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q73 (q81.run (q93.run i))) q97 (Rep.reidx (Rep.reidx q74 q81) q93) :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q75 (q81.run (q93.run i))) q98 (Rep.reidx (Rep.reidx q76 q81) q93) :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q82 (q93.run i)) q99 (@Rep.reidx _ q18 _ q19 q82 q83 q93) :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q100 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q82 (q93.run i) (q71 (q81.run (q93.run i))))) (@Transfer.Prog.models_empty q93.stage) q101 :); have q103 := (Transfer.Prog.models_push _
        (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q102 (@Transfer.tr_std q93.stage Type ℕ) :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q103 :); have q123 := (fun (q105 : Reidx q93.stage)
        (q106 : (i : ShelfModel.Sample) → Atlas.Chip (q82 (q93.run (q105.run i)) (q71 (q81.run (q93.run (q105.run i))))) → ℕ) (q107 : Rep q105.stage e q106) => have q108 := (Rep.reidx (Rep.reidx (Rep.reidx q74 q81) q93) q105 :);
        have q109 := (Rep.reidx (Rep.reidx (Rep.reidx q70 q81) q93) q105 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q69 (q81.run (q93.run (q105.run i))))
        (@Transfer.Prog.models_empty q105.stage) q109 :); have q111 := (Rep.reidx (Rep.reidx (Rep.reidx q72 q81) q93) q105 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q71 (q81.run (q93.run
        (q105.run i)))) q110 q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q73 (q81.run (q93.run (q105.run i)))) q112 q108 :); have q114 := (Rep.reidx (Rep.reidx
        (Rep.reidx q76 q81) q93) q105 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q75 (q81.run (q93.run (q105.run i)))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q82 (q93.run (q105.run i))) q115 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q82 q83 q93) q105) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q34 _ d _ (fun i => q94 (q105.run i)) q116 (@Rep.reidx _ q34 _ d q94 q95 q105) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q34 _ e _ q106 q117 q107 :);
        have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q82 (q93.run (q105.run i)) (q71 (q81.run (q93.run (q105.run i)))))) (@Transfer.Prog.models_empty q105.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ q116) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q119 (@Transfer.tr_std q105.stage Type ℕ) :); have q121 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q120 :); have q122 := (@Transfer.Prog.fits q105.stage
        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ)) (fun ρ =>
        Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip
        (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q34 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) d) e) q34 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q69 (q81.run (q93.run (q105.run i)))⟩, q71
        (q81.run (q93.run (q105.run i)))⟩, q73 (q81.run (q93.run (q105.run i)))⟩, q75 (q81.run (q93.run (q105.run i)))⟩, q82 (q93.run (q105.run i))⟩, q94 (q105.run i)⟩, q106 i⟩) q118 q121 :); (Transfer.doneBase q105.stage _ q122 :) :);
        (Transfer.discharge _ _ q34 _ _ q104 q123 :) :); (Transfer.discharge _ _ q34 _ _ q92 q124 :) :); (Transfer.discharge _ _ q18 _ _ q80 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℝ) q126 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type Nat.Primes) q130 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 (Type 1) StationField) q132 :)
      have q141 := @instAddHy._proof_1 ℕ instAddNat (ieval d c) (ieval e c)
      have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q162 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q160 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q158 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q157 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q28
        (@Transfer.tr_std q15.stage Type ℕ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q156 := (fun (q31 : Reidx q15.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run i) (q4 (q15.run
        (q31.run i)))) → ℕ) (q33 : Rep q31.stage d q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx
        (Rep.reidx q3 q15) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q5 q15) q31) :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q7 q15) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run i))) q37 (Rep.reidx
        (Rep.reidx q9 q15) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run i)) q38 (@Rep.reidx _ q18 _ q19 q16 q17 q31) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q31.run i) (q4 (q15.run (q31.run i)))))
        (@Transfer.Prog.models_empty q31.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q31.stage Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q42 :); have q155 := (fun (q44 : Reidx q31.stage) (q45 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run (q44.run i)) (q4 (q15.run (q31.run (q44.run i))))) → ℕ) (q46 : Rep q44.stage e q45) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q15) q31) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q44.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q31) q44) :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q44.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q44.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _
        (fun i => q16 (q31.run (q44.run i))) q50 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q44) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q154 := (fun
        (q53 : Reidx q44.stage) (q54 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run (q44.run (q53.run i))) (q4 (q15.run (q31.run (q44.run (q53.run i))))))) (q55 : Rep q53.stage c q54) => have q56 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q15) q31) q44) q53 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q31) q44) q53 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q31) q44) q53 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q44.run (q53.run i))))) (@Transfer.Prog.models_empty q53.stage) q58 :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q44.run (q53.run i))))) q59 q57 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
        (q15.run (q31.run (q44.run (q53.run i))))) q60 q56 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q44) q53 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run
        (q31.run (q44.run (q53.run i))))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q44.run (q53.run i)))) q63
        (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q44) q53) :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q64 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q31.run (q44.run (q53.run i))) (q4 (q15.run (q31.run (q44.run (q53.run i))))))) (@Transfer.Prog.models_empty q53.stage) q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q66 (@Transfer.tr_std q53.stage Type ℕ) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q34 _ d _
        (fun i => q32 (q44.run (q53.run i))) q64 (@Rep.reidx _ q34 _ d _ (@Rep.reidx _ q34 _ d q32 q33 q44) q53) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q34 _ e _ (fun i => q45
        (q53.run i)) q135 (Rep.reidx q46 q53) :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q134) _ q136 :); have q138 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 → ρ.2) (Arr q27 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q26 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q26 Transfer.Prog.empty q27) (fixed ℕ)) (dplus z d e) (fun i => ⟨⟨PUnit.unit, Atlas.Chip
        (q16 (q31.run (q44.run (q53.run i))) (q4 (q15.run (q31.run (q44.run (q53.run i))))))⟩, ℕ⟩) (fun i => q32 (q44.run (q53.run i)) + q45 (q53.run i)) q67 q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q27 _ c _ q54 q138 q55 :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed ℕ) (dplus z d e) c) _ q139 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q27 (fixed ℕ)) _ d _
        (fun i => q32 (q44.run (q53.run i))) q67 (@Rep.reidx _ q34 _ d _ (@Rep.reidx _ q34 _ d q32 q33 q44) q53) :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ c _ q54 q142 q55 :);
        have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed ℕ) d c) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval d c) _ (fun i => q32 (q44.run (q53.run i)) (q54 i))
        (@Transfer.Prog.models_empty q53.stage) q144 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed ℕ) e c) _ (@Transfer.Prog.models_push _ _ _ q27 _ c _ q54 (@Transfer.Prog.models_push _ _ _ _ _ e _ _ q67
        (Rep.reidx q46 q53)) q55) :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval e c) _ (fun i => q45 (q53.run i) (q54 i)) q145 q146 :); have q148 := (Transfer.tr_eq _ _ (ieval (dplus z d e) c) _ _ _ q140
        (Transfer.Prog.rep_read _ _ _ _ _ q141 _ q147) :); have q152 : (∀ (q149 : ShelfModel.Sample), (q32 (q44.run (q53.run q149)) + q45 (q53.run q149)) (q54 q149) = q32 (q44.run (q53.run q149)) (q54 q149) + q45 (q53.run q149)
                                                             (q54 q149)) := (fun (q149 : ShelfModel.Sample) => let q150 := (q15.run (q31.run (q44.run (q53.run q149))) :); (@q0 (q2 q150) (q4 q150) (q6 q150) (q8 q150) (q16 (q31.run (q44.run
        (q53.run q149)))) (q32 (q44.run (q53.run q149))) (q45 (q53.run q149)) (q54 q149) :) :); (Transfer.doneBase q53.stage _ (Transfer.finish _ _ q148 q152) :) :); (Transfer.discharge _ _ q27 _ _ q52 q154 :) :);
        (Transfer.discharge _ _ q34 _ _ q43 q155 :) :); (Transfer.discharge _ _ q34 _ _ q30 q156 :) :); (Transfer.discharge _ _ q18 _ _ q14 q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q158 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q162 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q164 :)
      exact Transfer.doneClose _ _ q166); clear p dplus_apply d e c; intro capture p capture capture capture d e c); rfl
lemma gust_dplus (d e : z.Pulse p) : z.gust (z.dplus d e) = z.gust d * z.gust e := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (d e : Atlas.Chip (capture_3 p) → ℕ), Atlas.gust (d + e) = Atlas.Wind.mul
     (Atlas.gust d) (Atlas.gust e) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q11 := fixed ℝ
      let q19 := atlases z
      let q20 := maps z
      let q27 := GermKit.U.standard Type
      let q28 := chip z p
      let q35 := Pulse z p
      have q94 := fun (q48 : ShelfModel.Stage) => have q92 := (fun (q49 : ShelfModel.Sample → StationField) (q50 : Rep q48 z.k q49) => have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q49
        (@Transfer.Prog.models_empty q48) q50 :); have q90 := (fun (q51 : ShelfModel.Sample → Nat.Primes) (q52 : Rep q48 p q51) => have q88 := (fun (q53 : ShelfModel.Sample → ℕ) (q54 : Rep q48 z.n q53) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q53 q57 q54 :); have q86 := (fun (q55 : ShelfModel.Sample → ℝ) (q56 : Rep q48 z.bar q55) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q55 q58 q56 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q59 :); have q85 := (fun (q61 : Reidx q48)
        (q62 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q49 (q61.run i)) p (q53 (q61.run i)) (q55 (q61.run i))) (q63 : Rep q61.stage q20 q62) => have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q49 (q61.run i)) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx q50 q61) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q51 (q61.run i)) q64 (Rep.reidx q52 q61) :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q53 (q61.run i)) q65 (Rep.reidx q54 q61) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q55 (q61.run i)) q66
        (Rep.reidx q56 q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q62 q67 q63 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2)) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q62 i (q51 (q61.run i)))) (@Transfer.Prog.models_empty q61.stage) q69 :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q70 (@Transfer.tr_std q61.stage Type ℕ) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q84 := (fun
        (q73 : Reidx q61.stage) (q74 : (i : ShelfModel.Sample) → Atlas.Chip (q62 (q73.run i) (q51 (q61.run (q73.run i)))) → ℕ) (q75 : Rep q73.stage (dplus z d e) q74) => have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q49 (q61.run (q73.run i))) (@Transfer.Prog.models_empty q73.stage) (Rep.reidx (Rep.reidx q50 q61) q73) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q51
        (q61.run (q73.run i))) q76 (Rep.reidx (Rep.reidx q52 q61) q73) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q53 (q61.run (q73.run i))) q77 (Rep.reidx (Rep.reidx q54 q61) q73) :);
        have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q55 (q61.run (q73.run i))) q78 (Rep.reidx (Rep.reidx q56 q61) q73) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q62 (q73.run i)) q79 (@Rep.reidx _ q19 _ q20 q62 q63 q73) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 _
        (dplus z d e) _ q74 q80 q75 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q80 :); have q83 := (@Transfer.Prog.fits q73.stage
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ =>
        Atlas.gust ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) (dplus z d e)) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q49 (q61.run (q73.run i))⟩, q51 (q61.run (q73.run i))⟩, q53 (q61.run (q73.run i))⟩, q55 (q61.run (q73.run i))⟩, q62
        (q73.run i)⟩, q74 i⟩) q81 q82 :); (Transfer.doneBase q73.stage _ q83 :) :); (Transfer.discharge _ _ q35 _ _ q72 q84 :) :); (Transfer.discharge _ _ q19 _ _ q60 q85 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q48 Type ℝ) q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type ℕ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 Type Nat.Primes) q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 1) StationField) q92 :)
      have q167 := fun (q101 : ShelfModel.Stage) => have q165 := (fun (q102 : ShelfModel.Sample → StationField) (q103 : Rep q101 z.k q102) => have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q102
        (@Transfer.Prog.models_empty q101) q103 :); have q163 := (fun (q104 : ShelfModel.Sample → Nat.Primes) (q105 : Rep q101 p q104) => have q161 := (fun (q106 : ShelfModel.Sample → ℕ) (q107 : Rep q101 z.n q106) =>
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q106 q110 q107 :); have q159 := (fun (q108 : ShelfModel.Sample → ℝ) (q109 : Rep q101 z.bar q108) => have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q108 q111 q109 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q112 :); have q158 := (fun (q114 : Reidx q101)
        (q115 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q102 (q114.run i)) p (q106 (q114.run i)) (q108 (q114.run i))) (q116 : Rep q114.stage q20 q115) => have q117 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q102 (q114.run i)) (@Transfer.Prog.models_empty q114.stage) (Rep.reidx q103 q114) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q104 (q114.run i)) q117
        (Rep.reidx q105 q114) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q106 (q114.run i)) q118 (Rep.reidx q107 q114) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q108 (q114.run i)) q119 (Rep.reidx q109 q114) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q115 q120 q116 :);
        have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q115 i (q104 (q114.run i))))
        (@Transfer.Prog.models_empty q114.stage) q122 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q123 (@Transfer.tr_std q114.stage Type ℕ) :); have q125 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q124 :); have q157 := (fun (q126 : Reidx q114.stage) (q127 : (i : ShelfModel.Sample) → Atlas.Chip (q115 (q126.run i) (q104 (q114.run (q126.run i)))) → ℕ) (q128 : Rep q126.stage d q127) =>
        have q129 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q102 (q114.run (q126.run i))) (@Transfer.Prog.models_empty q126.stage) (Rep.reidx (Rep.reidx q103 q114) q126) :);
        have q130 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q104 (q114.run (q126.run i))) q129 (Rep.reidx (Rep.reidx q105 q114) q126) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q106 (q114.run (q126.run i))) q130 (Rep.reidx (Rep.reidx q107 q114) q126) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q108 (q114.run (q126.run i))) q131 (Rep.reidx
        (Rep.reidx q109 q114) q126) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q115 (q126.run i)) q132 (@Rep.reidx _ q19 _ q20 q115 q116 q126) :);
        have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q115 (q126.run i) (q104 (q114.run
        (q126.run i))))) (@Transfer.Prog.models_empty q126.stage) q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q135 (@Transfer.tr_std q126.stage Type ℕ) :);
        have q137 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q136 :); have q156 := (fun (q138 : Reidx q126.stage) (q139 : (i : ShelfModel.Sample) → Atlas.Chip (q115 (q126.run (q138.run i)) (q104 (q114.run (q126.run
        (q138.run i))))) → ℕ) (q140 : Rep q138.stage e q139) => have q141 := (Rep.reidx (Rep.reidx (Rep.reidx q107 q114) q126) q138 :); have q142 := (Rep.reidx (Rep.reidx (Rep.reidx q103 q114) q126) q138 :);
        have q143 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q102 (q114.run (q126.run (q138.run i)))) (@Transfer.Prog.models_empty q138.stage) q142 :); have q144 := (Rep.reidx (Rep.reidx
        (Rep.reidx q105 q114) q126) q138 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q104 (q114.run (q126.run (q138.run i)))) q143 q144 :); have q146 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q106 (q114.run (q126.run (q138.run i)))) q145 q141 :); have q147 := (Rep.reidx (Rep.reidx (Rep.reidx q109 q114) q126) q138 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q108 (q114.run (q126.run (q138.run i)))) q146 q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q115 (q126.run (q138.run i))) q148
        (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q115 q116 q126) q138) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 _ d _ (fun i => q127 (q138.run i)) q149
        (@Rep.reidx _ q35 _ d q127 q128 q138) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q35 _ e _ q139 q150 q140 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _
        (fun i => Atlas.Chip (q115 (q126.run (q138.run i)) (q104 (q114.run (q126.run (q138.run i)))))) (@Transfer.Prog.models_empty q138.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q149) :); have q153 := (Transfer.Prog.models_push _
        (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q152 (@Transfer.tr_std q138.stage Type ℕ) :); have q154 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q153 :); have q155 := (@Transfer.Prog.fits q138.stage
        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ)) (fun ρ =>
        Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip
        (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q35 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) d) e) q35 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q102 (q114.run (q126.run (q138.run i)))⟩, q104 (q114.run
        (q126.run (q138.run i)))⟩, q106 (q114.run (q126.run (q138.run i)))⟩, q108 (q114.run (q126.run (q138.run i)))⟩, q115 (q126.run (q138.run i))⟩, q127 (q138.run i)⟩, q139 i⟩) q151 q154 :); (Transfer.doneBase q138.stage _ q155 :) :);
        (Transfer.discharge _ _ q35 _ _ q137 q156 :) :); (Transfer.discharge _ _ q35 _ _ q125 q157 :) :); (Transfer.discharge _ _ q19 _ _ q113 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type ℝ) q159 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type ℕ) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 Type Nat.Primes) q163 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q101 (Type 1) StationField) q165 :)
      have q171 := @Wind.instMul._proof_1 qi1 z p (gust z d) (gust z e)
      have q218 := fun (q172 : ShelfModel.Stage) => have q216 := (fun (q173 : ShelfModel.Sample → StationField) (q174 : Rep q172 z.k q173) => have q181 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q173
        (@Transfer.Prog.models_empty q172) q174 :); have q214 := (fun (q175 : ShelfModel.Sample → Nat.Primes) (q176 : Rep q172 p q175) => have q212 := (fun (q177 : ShelfModel.Sample → ℕ) (q178 : Rep q172 z.n q177) =>
        have q182 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q177 q181 q178 :); have q210 := (fun (q179 : ShelfModel.Sample → ℝ) (q180 : Rep q172 z.bar q179) => have q183 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q179 q182 q180 :); have q184 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q183 :); have q209 := (fun (q185 : Reidx q172)
        (q186 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q173 (q185.run i)) p (q177 (q185.run i)) (q179 (q185.run i))) (q187 : Rep q185.stage q20 q186) => have q188 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q173 (q185.run i)) (@Transfer.Prog.models_empty q185.stage) (Rep.reidx q174 q185) :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q175 (q185.run i)) q188
        (Rep.reidx q176 q185) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q177 (q185.run i)) q189 (Rep.reidx q178 q185) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q179 (q185.run i)) q190 (Rep.reidx q180 q185) :); have q192 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q186 q191 q187 :);
        have q193 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q186 i (q175 (q185.run i))))
        (@Transfer.Prog.models_empty q185.stage) q193 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q194 (@Transfer.tr_std q185.stage Type ℕ) :); have q196 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q195 :); have q208 := (fun (q197 : Reidx q185.stage) (q198 : (i : ShelfModel.Sample) → Atlas.Chip (q186 (q197.run i) (q175 (q185.run (q197.run i)))) → ℕ) (q199 : Rep q197.stage d q198) =>
        have q200 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q173 (q185.run (q197.run i))) (@Transfer.Prog.models_empty q197.stage) (Rep.reidx (Rep.reidx q174 q185) q197) :);
        have q201 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q175 (q185.run (q197.run i))) q200 (Rep.reidx (Rep.reidx q176 q185) q197) :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q177 (q185.run (q197.run i))) q201 (Rep.reidx (Rep.reidx q178 q185) q197) :); have q203 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q179 (q185.run (q197.run i))) q202 (Rep.reidx
        (Rep.reidx q180 q185) q197) :); have q204 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q186 (q197.run i)) q203 (@Rep.reidx _ q19 _ q20 q186 q187 q197) :);
        have q205 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 _ d _ q198 q204 q199 :); have q206 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q204 :);
        have q207 := (@Transfer.Prog.fits q197.stage ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ =>
        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.gust ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2) → ℕ) q35 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) d) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q173 (q185.run (q197.run i))⟩, q175 (q185.run
        (q197.run i))⟩, q177 (q185.run (q197.run i))⟩, q179 (q185.run (q197.run i))⟩, q186 (q197.run i)⟩, q198 i⟩) q205 q206 :); (Transfer.doneBase q197.stage _ q207 :) :); (Transfer.discharge _ _ q35 _ _ q196 q208 :) :);
        (Transfer.discharge _ _ q19 _ _ q184 q209 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172 Type ℝ) q210 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172 Type ℕ) q212 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172 Type Nat.Primes) q214 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q172 (Type 1) StationField) q216 :)
      have q267 := fun (q221 : ShelfModel.Stage) => have q265 := (fun (q222 : ShelfModel.Sample → StationField) (q223 : Rep q221 z.k q222) => have q230 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q222
        (@Transfer.Prog.models_empty q221) q223 :); have q263 := (fun (q224 : ShelfModel.Sample → Nat.Primes) (q225 : Rep q221 p q224) => have q261 := (fun (q226 : ShelfModel.Sample → ℕ) (q227 : Rep q221 z.n q226) =>
        have q231 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q226 q230 q227 :); have q259 := (fun (q228 : ShelfModel.Sample → ℝ) (q229 : Rep q221 z.bar q228) => have q232 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ z.bar _ q228 q231 q229 :); have q233 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q232 :); have q258 := (fun (q234 : Reidx q221)
        (q235 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q222 (q234.run i)) p (q226 (q234.run i)) (q228 (q234.run i))) (q236 : Rep q234.stage q20 q235) => have q237 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q222 (q234.run i)) (@Transfer.Prog.models_empty q234.stage) (Rep.reidx q223 q234) :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q224 (q234.run i)) q237
        (Rep.reidx q225 q234) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q226 (q234.run i)) q238 (Rep.reidx q227 q234) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _
        (fun i => q228 (q234.run i)) q239 (Rep.reidx q229 q234) :); have q241 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q235 q240 q236 :);
        have q242 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q241 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q235 i (q224 (q234.run i))))
        (@Transfer.Prog.models_empty q234.stage) q242 :); have q244 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q243 (@Transfer.tr_std q234.stage Type ℕ) :); have q245 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q244 :); have q257 := (fun (q246 : Reidx q234.stage) (q247 : (i : ShelfModel.Sample) → Atlas.Chip (q235 (q246.run i) (q224 (q234.run (q246.run i)))) → ℕ) (q248 : Rep q246.stage e q247) =>
        have q249 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q222 (q234.run (q246.run i))) (@Transfer.Prog.models_empty q246.stage) (Rep.reidx (Rep.reidx q223 q234) q246) :);
        have q250 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q224 (q234.run (q246.run i))) q249 (Rep.reidx (Rep.reidx q225 q234) q246) :); have q251 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ z.n _ (fun i => q226 (q234.run (q246.run i))) q250 (Rep.reidx (Rep.reidx q227 q234) q246) :); have q252 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q228 (q234.run (q246.run i))) q251 (Rep.reidx
        (Rep.reidx q229 q234) q246) :); have q253 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q235 (q246.run i)) q252 (@Rep.reidx _ q19 _ q20 q235 q236 q246) :);
        have q254 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 _ e _ q247 q253 q248 :); have q255 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q253 :);
        have q256 := (@Transfer.Prog.fits q246.stage ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ =>
        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.gust ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2) → ℕ) q35 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) e) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q222 (q234.run (q246.run i))⟩, q224 (q234.run
        (q246.run i))⟩, q226 (q234.run (q246.run i))⟩, q228 (q234.run (q246.run i))⟩, q235 (q246.run i)⟩, q247 i⟩) q254 q255 :); (Transfer.doneBase q246.stage _ q256 :) :); (Transfer.discharge _ _ q35 _ _ q245 q257 :) :);
        (Transfer.discharge _ _ q19 _ _ q233 q258 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 Type ℝ) q259 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 Type ℕ) q261 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 Type Nat.Primes) q263 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q221 (Type 1) StationField) q265 :)
      have q287 := fun (q1 : ShelfModel.Stage) => have q285 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q283 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q281 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q279 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q278 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q21 (Rep.reidx q6 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run i)) q22
        (Rep.reidx q8 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q23 (Rep.reidx q10 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q27 _ q28 _ (fun i => Atlas.Chip (q17 i (q5 (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q29
        (@Transfer.tr_std q16.stage Type ℕ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q277 := (fun (q32 : Reidx q16.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q32.run i) (q5 (q16.run
        (q32.run i)))) → ℕ) (q34 : Rep q32.stage d q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx
        (Rep.reidx q3 q16) q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q6 q16) q32) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q8 q16) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run i))) q38 (Rep.reidx
        (Rep.reidx q10 q16) q32) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run i)) q39 (@Rep.reidx _ q19 _ q20 q17 q18 q32) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ q28 _ (fun i => Atlas.Chip (q17 (q32.run i) (q5 (q16.run (q32.run i)))))
        (@Transfer.Prog.models_empty q32.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q27 _ (fixed ℕ) _ (fun i => ℕ) q42 (@Transfer.tr_std q32.stage Type ℕ) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q43 :); have q276 := (fun (q45 : Reidx q32.stage) (q46 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q32.run (q45.run i)) (q5 (q16.run (q32.run (q45.run i))))) → ℕ) (q47 : Rep q45.stage e q46) =>
        have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q16.run (q32.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q32) q45) :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q32.run (q45.run i)))) q95 (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q32) q45) :); have q97 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q32.run (q45.run i)))) q96 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q32) q45) :); have q98 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q32) q45 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q32.run (q45.run i)))) q97 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q32.run (q45.run i))) q99 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 q17 q18 q32) q45) :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q167) _ (@Transfer.Prog.models_push _ _ _ q35 _ e _ q46 (@Transfer.Prog.models_push _ _ _ q35 _ d _ _ q100 (@Rep.reidx _ q35 _ d q33 q34 q45)) q47) :); have q169 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q35 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) (dplus z d e) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q32.run (q45.run i)))⟩, q5 (q16.run (q32.run (q45.run i)))⟩, q7 (q16.run (q32.run (q45.run i)))⟩, q9 (q16.run
        (q32.run (q45.run i)))⟩, q17 (q32.run (q45.run i))⟩) (fun i => q33 (q45.run i) + q46 i) q100 q168 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q94) _ q169 :);
        have q219 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q218) _ (@Transfer.Prog.models_push _ _ _ q35 _ d _ _ q100 (@Rep.reidx _ q35 _ d q33 q34 q45)) :); have q220 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) (gust z d) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q32.run (q45.run i)))⟩, q5 (q16.run (q32.run (q45.run i)))⟩, q7 (q16.run (q32.run (q45.run i)))⟩, q9 (q16.run (q32.run
        (q45.run i)))⟩, q17 (q32.run (q45.run i))⟩) (fun i => Atlas.gust (q33 (q45.run i))) q100 q219 :); have q268 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q267) _
        (@Transfer.Prog.models_push _ _ _ q35 _ e _ q46 q100 q47) :); have q269 := (@Transfer.Prog.models_push q45.stage
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q20) (gust z d)) (gust z e) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q16.run (q32.run (q45.run i)))⟩, q5 (q16.run (q32.run (q45.run i)))⟩, q7 (q16.run (q32.run (q45.run i)))⟩, q9
        (q16.run (q32.run (q45.run i)))⟩, q17 (q32.run (q45.run i))⟩, Atlas.gust (q33 (q45.run i))⟩) (fun i => Atlas.gust (q46 i)) q220 q268 :); have q270 := (Transfer.tr_eq _ _ (gust z (dplus z d e)) _ _ _ q170
        (Transfer.Prog.rep_read _ _ _ _ _ q171 _ q269) :); have q274 : (∀ (q271 : ShelfModel.Sample), Atlas.gust (q33 (q45.run q271) + q46 q271) = Atlas.Wind.mul (Atlas.gust (q33 (q45.run q271))) (Atlas.gust (q46 q271))) := (fun
        (q271 : ShelfModel.Sample) => let q272 := (q16.run (q32.run (q45.run q271)) :); (@q0 (q2 q272) (q5 q272) (q7 q272) (q9 q272) (q17 (q32.run (q45.run q271))) (q33 (q45.run q271)) (q46 q271) :) :); (Transfer.doneBase q45.stage _
        (Transfer.finish _ _ q270 q274) :) :); (Transfer.discharge _ _ q35 _ _ q44 q276 :) :); (Transfer.discharge _ _ q35 _ _ q31 q277 :) :); (Transfer.discharge _ _ q19 _ _ q15 q278 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q279 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q281 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q283 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q285 :)
      exact Transfer.doneClose _ _ q287); clear p gust_dplus d e; intro capture p capture capture capture d e); funext; exact pow_add ..

lemma gust_pen (d : z.Pulse p) : (z.gust d).pen = z.time d := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (d : Atlas.Chip (capture_3 p) → ℕ), Eq (α := Atlas.Rod
     (capture_3 p) capture_4 capture_4) (Atlas.Wind.pen (Atlas.gust d)) (Atlas.time d) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      have q84 := fun (q38 : ShelfModel.Stage) => have q82 := (fun (q39 : ShelfModel.Sample → StationField) (q40 : Rep q38 z.k q39) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q39
        (@Transfer.Prog.models_empty q38) q40 :); have q80 := (fun (q41 : ShelfModel.Sample → Nat.Primes) (q42 : Rep q38 p q41) => have q78 := (fun (q43 : ShelfModel.Sample → ℕ) (q44 : Rep q38 z.n q43) =>
        have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q43 q47 q44 :); have q76 := (fun (q45 : ShelfModel.Sample → ℝ) (q46 : Rep q38 z.bar q45) => have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q45 q48 q46 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q75 := (fun (q51 : Reidx q38)
        (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q39 (q51.run i)) p (q43 (q51.run i)) (q45 (q51.run i))) (q53 : Rep q51.stage (maps z) q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q39 (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q40 q51) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q41 (q51.run i)) q54
        (Rep.reidx q42 q51) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q43 (q51.run i)) q55 (Rep.reidx q44 q51) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q45 (q51.run i)) q56 (Rep.reidx q46 q51) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q52 q57 q53 :); have q59 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q52 i (q41 (q51.run i))))
        (@Transfer.Prog.models_empty q51.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q60 (@Transfer.tr_std q51.stage Type ℕ) :);
        have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q61 :); have q74 := (fun (q63 : Reidx q51.stage) (q64 : (i : ShelfModel.Sample) → Atlas.Chip (q52 (q63.run i) (q41 (q51.run (q63.run i)))) → ℕ)
        (q65 : Rep q63.stage d q64) => have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q39 (q51.run (q63.run i))) (@Transfer.Prog.models_empty q63.stage) (Rep.reidx
        (Rep.reidx q40 q51) q63) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q41 (q51.run (q63.run i))) q66 (Rep.reidx (Rep.reidx q42 q51) q63) :); have q68 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q43 (q51.run (q63.run i))) q67 (Rep.reidx (Rep.reidx q44 q51) q63) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q45 (q51.run (q63.run i))) q68
        (Rep.reidx (Rep.reidx q46 q51) q63) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q52 (q63.run i)) q69 (@Rep.reidx _ q17 _ _ q52 q53 q63) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) _ d _ q64 q70 q65 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q70 :);
        have q73 := (@Transfer.Prog.fits q63.stage ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ =>
        Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.gust ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip
        (ρ.2 ρ.1.1.1.2) → ℕ) (Pulse z p) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) d) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q39 (q51.run (q63.run i))⟩, q41
        (q51.run (q63.run i))⟩, q43 (q51.run (q63.run i))⟩, q45 (q51.run (q63.run i))⟩, q52 (q63.run i)⟩, q64 i⟩) q71 q72 :); (Transfer.doneBase q63.stage _ q73 :) :); (Transfer.discharge _ _ (Pulse z p) _ _ q62 q74 :) :);
        (Transfer.discharge _ _ q17 _ _ q50 q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℝ) q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type ℕ) q78 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 Type Nat.Primes) q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q38 (Type 1) StationField) q82 :)
      have q107 := fun (q1 : ShelfModel.Stage) => have q105 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q103 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q101 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q99 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q98 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q20 (Rep.reidx q5 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q21 (Rep.reidx q7 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q22 (Rep.reidx q9 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q23 q16 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 i (q4 (q14.run i)))) (@Transfer.Prog.models_empty q14.stage) q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) q26 (@Transfer.tr_std q14.stage Type ℕ) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q96 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q14.stage z.L q18) =>
        have q95 := (fun (q29 : Reidx q14.stage) (q30 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q29.run i) (q4 (q14.run (q29.run i)))) → ℕ) (q31 : Rep q29.stage d q30) => have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q3 q14) q29) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q4 (q14.run (q29.run i))) q32 (Rep.reidx (Rep.reidx q5 q14) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q29.run i))) q33 (Rep.reidx (Rep.reidx q7 q14) q29) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q29.run i))) q34 (Rep.reidx (Rep.reidx q9 q14) q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q29.run i)) q35 (@Rep.reidx _ q17 _ _ q15 q16 q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q18 (q29.run i)) q36 (Rep.reidx q19 q29) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q84) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q30 q36 q31) :);
        have q86 := (@Transfer.Prog.models_push q29.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind
        (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) z.L) (gust z d) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q29.run i))⟩, q4
        (q14.run (q29.run i))⟩, q6 (q14.run (q29.run i))⟩, q8 (q14.run (q29.run i))⟩, q15 (q29.run i)⟩, q18 (q29.run i)⟩) (fun i => Atlas.gust (q30 i)) q37 q85 :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.pen._proof_1 qi1 z p
        (gust z d)) _ q86 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@time._proof_1 qi1 z p z.L d) _ (@Transfer.Prog.models_push _ _ _ _ _ d _ q30 (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q36 (Rep.reidx q19 q29)) q31) :);
        have q89 := (Transfer.tr_eq _ _ (Wind.pen (gust z d)) (time z d) _ _ q87 q88 :); have q93 : (∀ (q90 : ShelfModel.Sample), Eq (α := Atlas.Rod (k₀ := q2 (q14.run (q29.run q90))) (p := q4 (q14.run (q29.run q90))) (q15 (q29.run q90) (q4
                                                                                           (q14.run (q29.run q90)))) (q18 (q29.run q90)) (q18 (q29.run q90))) (Atlas.Wind.pen (Atlas.gust (q30 q90))) (Atlas.time (q30 q90))) := (fun
        (q90 : ShelfModel.Sample) => let q91 := (q14.run (q29.run q90) :); (@q0 (q2 q91) (q4 q91) (q6 q91) (q8 q91) (q15 (q29.run q90)) (q18 (q29.run q90)) (q30 q90) :) :); (Transfer.doneBase q29.stage _ (Transfer.finish _ _ q89 q93) :) :);
        (Transfer.discharge _ _ (Pulse z p) _ _ q28 q95 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q96 :) :); (Transfer.discharge _ _ q17 _ _ q13 q98 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q103 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q105 :)
      exact Transfer.doneClose _ _ q107); clear p gust_pen d; intro capture p capture capture capture capture d); exact Atlas.gust_pen d

lemma gust_le (d : z.Pulse p) (L : z.soil p) : z.gust d ◃ L ≤ L := by
  rw [Wind.blow,gust_pen]; exact (z.time_sends d L).send

lemma gust_anti {d e : z.Pulse p} (l : ∀ c, d c ≤ e c) (L : z.soil p) :
    z.gust e ◃ L ≤ z.gust d ◃ L := by
  obtain ⟨w,rfl⟩ : ∃ w, e = z.dplus d w := by
    (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {d e : Atlas.Chip (capture_3 p) → ℕ}, (∀ (c : Atlas.Chip
       (capture_3 p)), d c ≤ e c) → ∃ w, e = d + w from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q10 := fixed ℝ
        let q18 := atlases z
        let q19 := maps z
        let q26 := GermKit.U.standard Type
        let q27 := chip z p
        let q34 := Pulse z p
        have q191 := fun (q1 : ShelfModel.Stage) => have q189 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
          (@Transfer.Prog.models_empty q1) q3 :); have q187 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q185 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q183 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
          have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q182 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
          (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
          (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q20 (Rep.reidx q5 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
          (fun i => q6 (q15.run i)) q21 (Rep.reidx q7 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q22 (Rep.reidx q9 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q23 q17 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q24 :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q15.stage) q25 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q28
          (@Transfer.tr_std q15.stage Type ℕ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q181 := (fun (q31 : Reidx q15.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run i) (q4
          (q15.run (q31.run i)))) → ℕ) (q33 : Rep q31.stage d q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage)
          (Rep.reidx (Rep.reidx q3 q15) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q5 q15) q31) :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q7 q15) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i =>
          q8 (q15.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q9 q15) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run i)) q38
          (@Rep.reidx _ q18 _ q19 q16 q17 q31) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16
          (q31.run i) (q4 (q15.run (q31.run i))))) (@Transfer.Prog.models_empty q31.stage) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q41 (@Transfer.tr_std q31.stage Type ℕ) :);
          have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q180 := (fun (q44 : Reidx q31.stage) (q45 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run (q44.run i)) (q4 (q15.run (q31.run
          (q44.run i))))) → ℕ) (q46 : Rep q44.stage e q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q44.run i))))
          (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q31) q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q44.run i)))) q47
          (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q31) q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q44.run i)))) q48 (Rep.reidx (Rep.reidx
          (Rep.reidx q7 q15) q31) q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q44.run i)))) q49 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q31) q44) :);
          have q51 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q44.run i))) q50 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q44) :);
          have q52 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q76 := (fun (q53 : Obj.El q27) (q54 : Reidx q44.stage) (q55 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run (q44.run
          (q54.run i))) (q4 (q15.run (q31.run (q44.run (q54.run i))))))) (q56 : Rep q54.stage q53 q55) => have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q44) q54 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q15) q31) q44) q54 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q31) q44) q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
          (q15.run (q31.run (q44.run (q54.run i))))) (@Transfer.Prog.models_empty q54.stage) q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q44.run
          (q54.run i))))) q60 q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q44.run (q54.run i))))) q61 q57 :); have q63 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q15) q31) q44) q54 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q44.run (q54.run i))))) q62 q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q44.run (q54.run i)))) q64 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q44) q54) :);
          have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q31.run (q44.run (q54.run i))) (q4
          (q15.run (q31.run (q44.run (q54.run i))))))) (@Transfer.Prog.models_empty q54.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q67 (@Transfer.tr_std q54.stage Type ℕ) :);
          have q69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q27 (fixed ℕ)) _ d _ (fun i => q32 (q44.run (q54.run i))) q68 (@Rep.reidx _ q34 _ d _ (@Rep.reidx _ q34 _ d q32 q33 q44) q54) :);
          have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ q53 _ q55 q69 q56 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed ℕ) d q53) _ q70 :); have q72 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ (ieval d q53) _ (fun i => q32 (q44.run (q54.run i)) (q55 i)) (@Transfer.Prog.models_empty q54.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed ℕ) e q53) _
          (@Transfer.Prog.models_push _ _ _ q27 _ q53 _ q55 (@Transfer.Prog.models_push _ _ _ _ _ e _ _ q68 (@Rep.reidx _ q34 _ e q45 q46 q54)) q56) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval e q53) _
          (fun i => q45 (q54.run i) (q55 i)) q72 q73 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q74 :) :); have q77 := (@Transfer.tr_all q44.stage q27 (fun i => Atlas.Chip (q16 (q31.run (q44.run i)) (q4 (q15.run (q31.run
          (q44.run i)))))) (fun c => ieval d c ≤ ieval e c) (fun i c => q32 (q44.run i) c ≤ q45 i c) q52 q76 :); have q179 := (fun (q78 : Reidx q44.stage) (q79 : ∀ (i : ShelfModel.Sample) (c : Atlas.Chip (q16 (q31.run (q44.run (q78.run i)))
          (q4 (q15.run (q31.run (q44.run (q78.run i))))))), q32 (q44.run (q78.run i)) c ≤ q45 (q78.run i) c) => have q80 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q31) q44) q78 :); have q81 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q5 q15) q31) q44) q78 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q31) q44) q78 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
          (q15.run (q31.run (q44.run (q78.run i))))) (@Transfer.Prog.models_empty q78.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q44.run
          (q78.run i))))) q83 q81 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q44.run (q78.run i))))) q84 q80 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q9 q15) q31) q44) q78 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q44.run (q78.run i))))) q85 q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q44.run (q78.run i)))) q87 (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q44) q78) :);
          have q89 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q16 (q31.run (q44.run (q78.run i))) (q4
          (q15.run (q31.run (q44.run (q78.run i))))))) (@Transfer.Prog.models_empty q78.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q90 (@Transfer.tr_std q78.stage Type ℕ) :);
          have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q91 :); have q174 := (fun (q93 : Obj.El q34) (q94 : Reidx q78.stage) (q95 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q31.run (q44.run (q78.run (q94.run i))))
          (q4 (q15.run (q31.run (q44.run (q78.run (q94.run i))))))) → ℕ) (q96 : Rep q94.stage q93 q95) => have q163 := (fun (q97 : ShelfModel.Stage) => have q161 := (fun (q98 : ShelfModel.Sample → StationField) (q99 : Rep q97 z.k q98) =>
          have q106 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q98 (@Transfer.Prog.models_empty q97) q99 :); have q159 := (fun (q100 : ShelfModel.Sample → Nat.Primes) (q101 : Rep q97 p q100) =>
          have q157 := (fun (q102 : ShelfModel.Sample → ℕ) (q103 : Rep q97 z.n q102) => have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q102 q106 q103 :); have q155 := (fun (q104 : ShelfModel.Sample → ℝ)
          (q105 : Rep q97 z.bar q104) => have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q104 q107 q105 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q108 :);
          have q154 := (fun (q110 : Reidx q97) (q111 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q98 (q110.run i)) p (q102 (q110.run i)) (q104 (q110.run i))) (q112 : Rep q110.stage q19 q111) =>
          have q113 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q98 (q110.run i)) (@Transfer.Prog.models_empty q110.stage) (Rep.reidx q99 q110) :); have q114 := (Transfer.Prog.models_push _
          (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q100 (q110.run i)) q113 (Rep.reidx q101 q110) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q102 (q110.run i)) q114 (Rep.reidx q103 q110) :);
          have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q104 (q110.run i)) q115 (Rep.reidx q105 q110) :); have q117 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q111 q116 q112 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q26 _ q27 _ (fun i => Atlas.Chip (q111 i (q100 (q110.run i)))) (@Transfer.Prog.models_empty q110.stage) q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q119
          (@Transfer.tr_std q110.stage Type ℕ) :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q120 :); have q153 := (fun (q122 : Reidx q110.stage) (q123 : (i : ShelfModel.Sample) → Atlas.Chip (q111 (q122.run i)
          (q100 (q110.run (q122.run i)))) → ℕ) (q124 : Rep q122.stage d q123) => have q125 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q98 (q110.run (q122.run i)))
          (@Transfer.Prog.models_empty q122.stage) (Rep.reidx (Rep.reidx q99 q110) q122) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q100 (q110.run (q122.run i))) q125 (Rep.reidx
          (Rep.reidx q101 q110) q122) :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q102 (q110.run (q122.run i))) q126 (Rep.reidx (Rep.reidx q103 q110) q122) :);
          have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q104 (q110.run (q122.run i))) q127 (Rep.reidx (Rep.reidx q105 q110) q122) :); have q129 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q111 (q122.run i)) q128 (@Rep.reidx _ q18 _ q19 q111 q112 q122) :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
          (ρ.2 ρ.1.1.1.2)) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q111 (q122.run i) (q100 (q110.run (q122.run i))))) (@Transfer.Prog.models_empty q122.stage) q130 :);
          have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _ (fun i => ℕ) q131 (@Transfer.tr_std q122.stage Type ℕ) :); have q133 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q132 :);
          have q152 := (fun (q134 : Reidx q122.stage) (q135 : (i : ShelfModel.Sample) → Atlas.Chip (q111 (q122.run (q134.run i)) (q100 (q110.run (q122.run (q134.run i))))) → ℕ) (q136 : Rep q134.stage q93 q135) => have q137 := (Rep.reidx
          (Rep.reidx (Rep.reidx q103 q110) q122) q134 :); have q138 := (Rep.reidx (Rep.reidx (Rep.reidx q99 q110) q122) q134 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q98
          (q110.run (q122.run (q134.run i)))) (@Transfer.Prog.models_empty q134.stage) q138 :); have q140 := (Rep.reidx (Rep.reidx (Rep.reidx q101 q110) q122) q134 :); have q141 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q100 (q110.run (q122.run (q134.run i)))) q139 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q102 (q110.run (q122.run (q134.run i)))) q141 q137 :);
          have q143 := (Rep.reidx (Rep.reidx (Rep.reidx q105 q110) q122) q134 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q104 (q110.run (q122.run (q134.run i)))) q142 q143 :);
          have q145 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q111 (q122.run (q134.run i))) q144 (@Rep.reidx _ q18 _ q19 _
          (@Rep.reidx _ q18 _ q19 q111 q112 q122) q134) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q34 _ d _ (fun i => q123 (q134.run i)) q145 (@Rep.reidx _ q34 _ d q123 q124 q134) :);
          have q147 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q34 _ q93 _ q135 q146 q136 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ q27 _ (fun i => Atlas.Chip (q111 (q122.run
          (q134.run i)) (q100 (q110.run (q122.run (q134.run i)))))) (@Transfer.Prog.models_empty q134.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q145) :); have q149 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ (fixed ℕ) _
          (fun i => ℕ) q148 (@Transfer.tr_std q134.stage Type ℕ) :); have q150 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q149 :); have q151 := (@Transfer.Prog.fits q134.stage
          ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ)) (fun ρ =>
          Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip
          (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q34 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
          Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q34 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
          ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
          (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) d) q93) q34 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q98 (q110.run (q122.run
          (q134.run i)))⟩, q100 (q110.run (q122.run (q134.run i)))⟩, q102 (q110.run (q122.run (q134.run i)))⟩, q104 (q110.run (q122.run (q134.run i)))⟩, q111 (q122.run (q134.run i))⟩, q123 (q134.run i)⟩, q135 i⟩) q147 q150 :);
          (Transfer.doneBase q134.stage _ q151 :) :); (Transfer.discharge _ _ q34 _ _ q133 q152 :) :); (Transfer.discharge _ _ q34 _ _ q121 q153 :) :); (Transfer.discharge _ _ q18 _ _ q109 q154 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q97 Type ℝ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℕ) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type Nat.Primes) q159 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 (Type 1) StationField) q161 :) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q31.run (q44.run
          (q78.run (q94.run i)))))) (@Transfer.Prog.models_empty q94.stage) (@Rep.reidx _ _ _ _ _ q82 q94) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q31.run (q44.run (q78.run
          (q94.run i)))))) q164 (Rep.reidx q81 q94) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q31.run (q44.run (q78.run (q94.run i)))))) q165 (Rep.reidx q80 q94) :);
          have q167 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q31.run (q44.run (q78.run (q94.run i)))))) q166 (@Rep.reidx _ q10 _ _ _ q86 q94) :); have q168 := (Rep.reidx (@Rep.reidx _ q18 _ q19 _
          (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q44) q78) q94 :); have q169 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q44.run
          (q78.run (q94.run i))))) q167 q168 :); have q170 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q34 _ d _ (fun i => q32 (q44.run (q78.run (q94.run i)))) q169 (@Rep.reidx _ q34 _ d _
          (@Rep.reidx _ q34 _ d _ (@Rep.reidx _ q34 _ d q32 q33 q44) q78) q94) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q34 _ q93 _ q95 q170 q96 :);
          have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q163) _ q171 :); (Transfer.tr_eq _ _ _ (dplus z d q93) _ _ (@Rep.reidx _ q34 _ e _ (@Rep.reidx _ q34 _ e q45 q46 q78) q94) q172 :) :);
          have q175 := (@Transfer.tr_ex q78.stage q34 (fun i => Atlas.Chip (q16 (q31.run (q44.run (q78.run i))) (q4 (q15.run (q31.run (q44.run (q78.run i)))))) → ℕ) (fun w => e = dplus z d w) (fun i w => q45 (q78.run i) = q32 (q44.run
          (q78.run i)) + w) q92 q174 :); have q177 := (fun (q176 : ShelfModel.Sample) => q0 _ _ _ _ (q79 q176) :); (Transfer.doneBase q78.stage _ (Transfer.finish _ _ q175 q177) :) :); (Transfer.dischargeProof _ _ _ l _ q77 q179 :) :);
          (Transfer.discharge _ _ q34 _ _ q43 q180 :) :); (Transfer.discharge _ _ q34 _ _ q30 q181 :) :); (Transfer.discharge _ _ q18 _ _ q14 q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q183 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q185 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q187 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q189 :)
        exact Transfer.doneClose _ _ q191); clear p gust_anti d e l L; intro capture p capture capture capture d e l); exact ⟨e-d, funext fun c => (Nat.add_sub_cancel' (l c)).symm⟩
  rw [gust_dplus,Wind.mul,Wind.le_iff]; exact z.gust_le ..

lemma ballast_zero : z.ballast (p := p) 0 = 1 := by
  (suffices q0 : ∀ (capture : StationField), ∀ {x5 : Nat.Primes}, ∀ (x6 : ℕ), ∀ (x7 : ℝ), ∀ (x8 : (p : Nat.Primes) → Atlas capture p x6 x7), @Eq (Atlas.Wind (x8 x5)) (@Atlas.ballast capture x5 x6 x7 (x8 x5) (@OfNat.ofNat ℤ
     (nat_lit 0) Zero.toOfNat0)) Atlas.Wind.one from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q54 := fun (q17 : ShelfModel.Stage) => have q52 := (fun (q18 : ShelfModel.Sample → ℤ) (q19 : @Rep q17 (fixed ℤ) (fun i => ℤ) 0 q18) => have q50 := (fun (q20 : ShelfModel.Sample → StationField) (q21 : Rep q17 z.k q20) =>
        have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q20 (@Transfer.Prog.models_empty q17) q21 :); have q48 := (fun (q22 : ShelfModel.Sample → Nat.Primes) (q23 : Rep q17 p q22) =>
        have q46 := (fun (q24 : ShelfModel.Sample → ℕ) (q25 : Rep q17 z.n q24) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q24 q28 q25 :); have q44 := (fun (q26 : ShelfModel.Sample → ℝ)
        (q27 : Rep q17 z.bar q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q26 q29 q27 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q30 :);
        have q43 := (fun (q32 : Reidx q17) (q33 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q20 (q32.run i)) p (q24 (q32.run i)) (q26 (q32.run i))) (q34 : Rep q32.stage (maps z) q33) => have q35 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q20 (q32.run i)) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx q21 q32) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q22 (q32.run i)) q35 (Rep.reidx q23 q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q24 (q32.run i)) q36 (Rep.reidx q25 q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q26 (q32.run i)) q37 (Rep.reidx q27 q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q33 q38 q34 :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => q18 (q32.run i)) q39 (Rep.reidx q19 q32) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q39 :);
        have q42 := (@Transfer.Prog.fits q32.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) 0) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q20 (q32.run i)⟩, q22 (q32.run i)⟩, q24 (q32.run i)⟩, q26
        (q32.run i)⟩, q33 i⟩, q18 (q32.run i)⟩) q40 q41 :); (Transfer.doneBase q32.stage _ q42 :) :); (Transfer.discharge _ _ (atlases z) _ _ q31 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℝ) q44 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type Nat.Primes) q48 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17
        (Type 1) StationField) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℤ) q52 :)
      have q76 := fun (q1 : ShelfModel.Stage) => have q74 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q72 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q70 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q68 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q67 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q55 (Rep.reidx q5 q14) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q56 (Rep.reidx q7 q14) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q57 (Rep.reidx q9 q14) :); have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q58 q16 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ 0 _ (fun i => 0) q59 (@Transfer.tr_std q14.stage ℤ 0) :);
        have q61 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q54) _ q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.instOne._proof_1 qi1 z p) _ q59 :); have q65 := (fun (q63 : ShelfModel.Sample) => @q0 (q2
        (q14.run q63)) (q4 (q14.run q63)) (q6 (q14.run q63)) (q8 (q14.run q63)) (q15 q63) :); have q66 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (ballast z 0) _ _ _ q61 q62) q65 :); (Transfer.doneBase q14.stage _ q66 :) :);
        (Transfer.discharge _ _ (atlases z) _ _ q13 q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q70 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q74 :)
      exact Transfer.doneClose _ _ q76); clear p ballast_zero; intro capture p capture capture capture); funext; exact zpow_zero _

lemma ballast_add (a b) : z.ballast (p := p) (a+b) = z.ballast a * z.ballast b := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a b : ℤ), Eq (α := Atlas.Wind (capture_3 p)) (Atlas.ballast (a + b))
     (Atlas.Wind.mul (Atlas.ballast a) (Atlas.ballast b)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      let q19 := maps z
      have q61 := fun (q24 : ShelfModel.Stage) => have q59 := (fun (q25 : ShelfModel.Sample → ℤ) (q26 : Rep q24 (a + b) q25) => have q57 := (fun (q27 : ShelfModel.Sample → StationField) (q28 : Rep q24 z.k q27) =>
        have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q27 (@Transfer.Prog.models_empty q24) q28 :); have q55 := (fun (q29 : ShelfModel.Sample → Nat.Primes) (q30 : Rep q24 p q29) =>
        have q53 := (fun (q31 : ShelfModel.Sample → ℕ) (q32 : Rep q24 z.n q31) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q31 q35 q32 :); have q51 := (fun (q33 : ShelfModel.Sample → ℝ)
        (q34 : Rep q24 z.bar q33) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q33 q36 q34 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q37 :);
        have q50 := (fun (q39 : Reidx q24) (q40 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q27 (q39.run i)) p (q31 (q39.run i)) (q33 (q39.run i))) (q41 : Rep q39.stage q19 q40) => have q42 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q27 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q28 q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q29 (q39.run i)) q42 (Rep.reidx q30 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q31 (q39.run i)) q43 (Rep.reidx q32 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q33 (q39.run i)) q44 (Rep.reidx q34 q39) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q40 q45 q41 :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (a + b) _ (fun i => q25 (q39.run i)) q46 (Rep.reidx q26 q39) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q46 :);
        have q49 := (@Transfer.Prog.fits q39.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) (a + b)) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q27 (q39.run i)⟩, q29 (q39.run i)⟩, q31 (q39.run i)⟩, q33 (q39.run i)⟩, q40 i⟩, q25 (q39.run i)⟩) q47 q48 :);
        (Transfer.doneBase q39.stage _ q49 :) :); (Transfer.discharge _ _ q18 _ _ q38 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℝ) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24 Type ℕ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type Nat.Primes) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 (Type 1) StationField) q57 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24 Type ℤ) q59 :)
      have q72 := @Wind.instMul._proof_1 qi1 z p (ballast z a) (ballast z b)
      have q110 := fun (q73 : ShelfModel.Stage) => have q108 := (fun (q74 : ShelfModel.Sample → ℤ) (q75 : Rep q73 a q74) => have q106 := (fun (q76 : ShelfModel.Sample → StationField) (q77 : Rep q73 z.k q76) =>
        have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q76 (@Transfer.Prog.models_empty q73) q77 :); have q104 := (fun (q78 : ShelfModel.Sample → Nat.Primes) (q79 : Rep q73 p q78) =>
        have q102 := (fun (q80 : ShelfModel.Sample → ℕ) (q81 : Rep q73 z.n q80) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q80 q84 q81 :); have q100 := (fun (q82 : ShelfModel.Sample → ℝ)
        (q83 : Rep q73 z.bar q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q82 q85 q83 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q86 :);
        have q99 := (fun (q88 : Reidx q73) (q89 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q76 (q88.run i)) p (q80 (q88.run i)) (q82 (q88.run i))) (q90 : Rep q88.stage q19 q89) => have q91 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q76 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q77 q88) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q78 (q88.run i)) q91 (Rep.reidx q79 q88) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q80 (q88.run i)) q92 (Rep.reidx q81 q88) :); have q94 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q82 (q88.run i)) q93 (Rep.reidx q83 q88) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q89 q94 q90 :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q74 (q88.run i)) q95 (Rep.reidx q75 q88) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q95 :);
        have q98 := (@Transfer.Prog.fits q88.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) a) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q76 (q88.run i)⟩, q78 (q88.run i)⟩, q80 (q88.run i)⟩, q82 (q88.run i)⟩, q89 i⟩, q74 (q88.run i)⟩) q96 q97 :);
        (Transfer.doneBase q88.stage _ q98 :) :); (Transfer.discharge _ _ q18 _ _ q87 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℝ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q73 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Nat.Primes) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 1) StationField) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℤ) q108 :)
      have q150 := fun (q113 : ShelfModel.Stage) => have q148 := (fun (q114 : ShelfModel.Sample → ℤ) (q115 : Rep q113 b q114) => have q146 := (fun (q116 : ShelfModel.Sample → StationField) (q117 : Rep q113 z.k q116) =>
        have q124 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q116 (@Transfer.Prog.models_empty q113) q117 :); have q144 := (fun (q118 : ShelfModel.Sample → Nat.Primes) (q119 : Rep q113 p q118) =>
        have q142 := (fun (q120 : ShelfModel.Sample → ℕ) (q121 : Rep q113 z.n q120) => have q125 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q120 q124 q121 :); have q140 := (fun (q122 : ShelfModel.Sample → ℝ)
        (q123 : Rep q113 z.bar q122) => have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q122 q125 q123 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q126 :);
        have q139 := (fun (q128 : Reidx q113) (q129 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q116 (q128.run i)) p (q120 (q128.run i)) (q122 (q128.run i))) (q130 : Rep q128.stage q19 q129) =>
        have q131 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q116 (q128.run i)) (@Transfer.Prog.models_empty q128.stage) (Rep.reidx q117 q128) :); have q132 := (Transfer.Prog.models_push _
        (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q118 (q128.run i)) q131 (Rep.reidx q119 q128) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q120 (q128.run i)) q132 (Rep.reidx q121 q128) :);
        have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q122 (q128.run i)) q133 (Rep.reidx q123 q128) :); have q135 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q129 q134 q130 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ (fun i => q114 (q128.run i)) q135 (Rep.reidx q115 q128) :);
        have q137 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q135 :); have q138 := (@Transfer.Prog.fits q128.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) b) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q116 (q128.run i)⟩, q118 (q128.run i)⟩, q120 (q128.run i)⟩, q122 (q128.run i)⟩, q129 i⟩, q114 (q128.run i)⟩) q136 q137 :);
        (Transfer.doneBase q128.stage _ q138 :) :); (Transfer.discharge _ _ q18 _ _ q127 q139 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type ℝ) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q113 Type ℕ) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type Nat.Primes) q144 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 (Type 1) StationField) q146 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q113 Type ℤ) q148 :)
      have q171 := fun (q1 : ShelfModel.Stage) => have q169 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q167 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q165 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q163 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q162 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage q19 q16) => have q62 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q62 (Rep.reidx q5 q15) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q63 (Rep.reidx q7 q15) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q64 (Rep.reidx q9 q15) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q65 q17 :); have q160 := (fun (q20 : ShelfModel.Sample → ℤ) (q21 : Rep q15.stage a q20) => have q67 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q20
        (@Transfer.Prog.models_empty q15.stage) q21 :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ (@Transfer.Prog.models_push _ _ _ _ _ a _ q20 q66 q21) :);
        have q112 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) (ballast z a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run i)⟩, q4 (q15.run i)⟩, q6
        (q15.run i)⟩, q8 (q15.run i)⟩, q16 i⟩) (fun i => Atlas.ballast (q20 i)) q66 q111 :); have q158 := (fun (q22 : ShelfModel.Sample → ℤ) (q23 : Rep q15.stage b q22) => have q68 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ b _ q22 q67 q23 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℤ Int.instAdd a b) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (a + b) _ (fun i =>
        q20 i + q22 i) q66 q69 :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q61) _ q70 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q150) _
        (@Transfer.Prog.models_push _ _ _ _ _ b _ q22 q66 q23) :); have q152 := (@Transfer.Prog.models_push q15.stage
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Atlas.Wind (ρ.2 ρ.1.1.1.2)) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q10
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) q19) (ballast z a)) (ballast z b) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q15.run i)⟩, q4 (q15.run i)⟩, q6 (q15.run i)⟩, q8 (q15.run i)⟩, q16 i⟩, Atlas.ballast (q20 i)⟩) (fun i =>
        Atlas.ballast (q22 i)) q112 q151 :); have q153 := (Transfer.tr_eq _ _ (ballast z (a + b)) _ _ _ q71 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q152) :); have q156 := (fun (q154 : ShelfModel.Sample) => @q0 (q2 (q15.run q154)) (q4
        (q15.run q154)) (q6 (q15.run q154)) (q8 (q15.run q154)) (q16 q154) (q20 q154) (q22 q154) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q153 q156) :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q15.stage Type ℤ) q158 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℤ) q160 :) :); (Transfer.discharge _ _ q18 _ _ q14 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q167 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q169 :)
      exact Transfer.doneClose _ _ q171); clear p ballast_add a b; intro capture p capture capture capture a b); funext; exact zpow_add ..

lemma ballast_neg (a) : z.ballast (p := p) (-a) = (z.ballast a)⁻¹ := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (a : ℤ), Eq (α := Atlas.Wind (capture_3 p)) (Atlas.ballast (-a))
     (Atlas.Wind.inv (Atlas.ballast a)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      have q57 := fun (q20 : ShelfModel.Stage) => have q55 := (fun (q21 : ShelfModel.Sample → ℤ) (q22 : Rep q20 (-a) q21) => have q53 := (fun (q23 : ShelfModel.Sample → StationField) (q24 : Rep q20 z.k q23) =>
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q23 (@Transfer.Prog.models_empty q20) q24 :); have q51 := (fun (q25 : ShelfModel.Sample → Nat.Primes) (q26 : Rep q20 p q25) =>
        have q49 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q20 z.n q27) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q27 q31 q28 :); have q47 := (fun (q29 : ShelfModel.Sample → ℝ)
        (q30 : Rep q20 z.bar q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q29 q32 q30 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q33 :);
        have q46 := (fun (q35 : Reidx q20) (q36 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q23 (q35.run i)) p (q27 (q35.run i)) (q29 (q35.run i))) (q37 : Rep q35.stage (maps z) q36) => have q38 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q23 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q24 q35) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q25 (q35.run i)) q38 (Rep.reidx q26 q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q27 (q35.run i)) q39 (Rep.reidx q28 q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q29 (q35.run i)) q40 (Rep.reidx q30 q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q36 q41 q37 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (-a) _ (fun i => q21 (q35.run i)) q42 (Rep.reidx q22 q35) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q42 :);
        have q45 := (@Transfer.Prog.fits q35.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (-a)) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q23 (q35.run i)⟩, q25 (q35.run i)⟩, q27 (q35.run i)⟩, q29 (q35.run i)⟩, q36 i⟩, q21
        (q35.run i)⟩) q43 q44 :); (Transfer.doneBase q35.stage _ q45 :) :); (Transfer.discharge _ _ q17 _ _ q34 q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℝ) q47 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q20 Type ℕ) q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type Nat.Primes) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) StationField) q53 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 Type ℤ) q55 :)
      have q104 := fun (q67 : ShelfModel.Stage) => have q102 := (fun (q68 : ShelfModel.Sample → ℤ) (q69 : Rep q67 a q68) => have q100 := (fun (q70 : ShelfModel.Sample → StationField) (q71 : Rep q67 z.k q70) =>
        have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q70 (@Transfer.Prog.models_empty q67) q71 :); have q98 := (fun (q72 : ShelfModel.Sample → Nat.Primes) (q73 : Rep q67 p q72) =>
        have q96 := (fun (q74 : ShelfModel.Sample → ℕ) (q75 : Rep q67 z.n q74) => have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q74 q78 q75 :); have q94 := (fun (q76 : ShelfModel.Sample → ℝ)
        (q77 : Rep q67 z.bar q76) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q76 q79 q77 :); have q81 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q80 :);
        have q93 := (fun (q82 : Reidx q67) (q83 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q70 (q82.run i)) p (q74 (q82.run i)) (q76 (q82.run i))) (q84 : Rep q82.stage (maps z) q83) => have q85 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q70 (q82.run i)) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q71 q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q72 (q82.run i)) q85 (Rep.reidx q73 q82) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q74 (q82.run i)) q86 (Rep.reidx q75 q82) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q76 (q82.run i)) q87 (Rep.reidx q77 q82) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q83 q88 q84 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q68 (q82.run i)) q89 (Rep.reidx q69 q82) :); have q91 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q89 :);
        have q92 := (@Transfer.Prog.fits q82.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2))
        (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) a) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q70 (q82.run i)⟩, q72 (q82.run i)⟩, q74 (q82.run i)⟩, q76 (q82.run i)⟩, q83 i⟩, q68
        (q82.run i)⟩) q90 q91 :); (Transfer.doneBase q82.stage _ q92 :) :); (Transfer.discharge _ _ q17 _ _ q81 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 Type ℝ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q67 Type ℕ) q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 Type Nat.Primes) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 (Type 1) StationField) q100 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q67 Type ℤ) q102 :)
      have q124 := fun (q1 : ShelfModel.Stage) => have q122 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q120 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q118 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q116 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q115 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q58 (Rep.reidx q5 q14) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q59 (Rep.reidx q7 q14) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q60 (Rep.reidx q9 q14) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q61 q16 :); have q113 := (fun (q18 : ShelfModel.Sample → ℤ) (q19 : Rep q14.stage a q18) => have q63 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
        (fixed ℤ) _ a _ q18 (@Transfer.Prog.models_empty q14.stage) q19 :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℤ Int.instNegInt a) _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _
        (-a) _ (fun i => -q18 i) q62 q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q57) _ q65 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _
        (@Transfer.Prog.models_push _ _ _ _ _ a _ q18 q62 q19) :); have q106 := (@Transfer.Prog.models_push q14.stage
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (ballast z a) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, q4 (q14.run i)⟩, q6 (q14.run i)⟩, q8 (q14.run i)⟩, q15 i⟩) (fun i => Atlas.ballast
        (q18 i)) q62 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@Wind.instInv._proof_1 qi1 z p (ballast z a)) _ q106 :); have q108 := (Transfer.tr_eq _ _ (ballast z (-a)) _ _ _ q66 q107 :); have q111 := (fun
        (q109 : ShelfModel.Sample) => @q0 (q2 (q14.run q109)) (q4 (q14.run q109)) (q6 (q14.run q109)) (q8 (q14.run q109)) (q15 q109) (q18 q109) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q108 q111) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℤ) q113 :) :); (Transfer.discharge _ _ q17 _ _ q13 q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q116 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q118 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q120 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q122 :)
      exact Transfer.doneClose _ _ q124); clear p ballast_neg a; intro capture p capture capture capture a); funext; exact zpow_neg ..


lemma ballast_le_nat (a : ℕˢ) (L : z.soil p) : z.ballast a ◃ L ≤ L := by
  rw [Wind.blow,Rod.send_iff]
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (L : Atlas.Land (capture_3 p) capture_4)
     (a : ℕ) ⦃c : Atlas.Chip (capture_3 p)⦄ ⦃x : Atlas.Chip.Vec c capture_4⦄, Atlas.landHas L x → Atlas.landHas L (Atlas.Rod.hit (Atlas.Wind.pen (Atlas.ballast (Nat.cast a))) x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      let q20 := z.L
      let q71 : (Pen z p) := Wind.pen (ballast z (hnatCast a))
      have q72 := @Wind.pen._proof_1 qi1 z p (ballast z (hnatCast a))
      have q110 := fun (q73 : ShelfModel.Stage) => have q108 := (fun (q74 : ShelfModel.Sample → ℤ) (q75 : Rep q73 (I := fixed ℤ) (α := fun (i : ShelfModel.Sample) => ℤ) (hnatCast a) q74) => have q106 := (fun
        (q76 : ShelfModel.Sample → StationField) (q77 : Rep q73 z.k q76) => have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q76 (@Transfer.Prog.models_empty q73) q77 :); have q104 := (fun
        (q78 : ShelfModel.Sample → Nat.Primes) (q79 : Rep q73 p q78) => have q102 := (fun (q80 : ShelfModel.Sample → ℕ) (q81 : Rep q73 z.n q80) => have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q80 q84 q81 :);
        have q100 := (fun (q82 : ShelfModel.Sample → ℝ) (q83 : Rep q73 z.bar q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q82 q85 q83 :); have q87 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q86 :); have q99 := (fun (q88 : Reidx q73) (q89 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q76 (q88.run i)) p (q80 (q88.run i)) (q82 (q88.run i))) (q90 : Rep q88.stage
        (maps z) q89) => have q91 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q76 (q88.run i)) (@Transfer.Prog.models_empty q88.stage) (Rep.reidx q77 q88) :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q78 (q88.run i)) q91 (Rep.reidx q79 q88) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q80
        (q88.run i)) q92 (Rep.reidx q81 q88) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q82 (q88.run i)) q93 (Rep.reidx q83 q88) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q89 q94 q90 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast a) _ (fun i => q74 (q88.run i)) q95 (Rep.reidx q75 q88) :);
        have q97 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Wind (ρ.2 ρ.1.1.1.2)) _ _ q95 :); have q98 := (@Transfer.Prog.fits q88.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℤ) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.ballast ρ.2) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℤ) (fixed ℤ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (hnatCast a)) (winds z p) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q76 (q88.run i)⟩, q78 (q88.run i)⟩, q80 (q88.run i)⟩, q82 (q88.run i)⟩, q89 i⟩, q74
        (q88.run i)⟩) q96 q97 :); (Transfer.doneBase q88.stage _ q98 :) :); (Transfer.discharge _ _ q17 _ _ q87 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℝ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q73 Type ℕ) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type Nat.Primes) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 (Type 1) StationField) q106 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q73 Type ℤ) q108 :)
      have q149 := fun (q1 : ShelfModel.Stage) => have q147 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q145 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q143 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q141 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q140 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q21 (Rep.reidx q5 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q22 (Rep.reidx q7 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q23 (Rep.reidx q9 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q24 q16 :); have q138 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q14.stage q20 q18) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ q18 q25 q19 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q26 :); have q136 := (fun (q28 : Reidx q14.stage)
        (q29 : (i : ShelfModel.Sample) → Atlas.Land (q15 (q28.run i) (q4 (q14.run (q28.run i)))) (q18 (q28.run i))) (q30 : Rep q28.stage L q29) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
        (fun i => q2 (q14.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q14) q28) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run i))) q33
        (Rep.reidx (Rep.reidx q5 q14) q28) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q28.run i))) q34 (Rep.reidx (Rep.reidx q7 q14) q28) :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run i))) q35 (Rep.reidx (Rep.reidx q9 q14) q28) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _
        (fun i => q15 (q28.run i)) q36 (@Rep.reidx _ q17 _ _ q15 q16 q28) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q37 :); have q134 := (fun (q31 : ShelfModel.Sample → ℕ)
        (q32 : Rep q28.stage a q31) => have q127 : (∀ (q39 : Cell z p) (q40 : Reidx q28.stage) (q41 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q14.run (q28.run (q40.run i)))) (p := q4 (q14.run (q28.run (q40.run i)))) (q15 (q28.run
                                         (q40.run i)) (q4 (q14.run (q28.run (q40.run i)))))), Rep q40.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q14.run (q28.run (q40.run i)))) (p := q4 (q14.run (q28.run (q40.run i))))
                                         (q15 (q28.run (q40.run i)) (q4 (q14.run (q28.run (q40.run i)))))) q39 q41 → Transfer.Tr q40.stage (∀ (x : Obj.El (vec z q39 q20)), Land.Holds L x → Land.Holds L (Rod.hit q71 x)) fun
                                         (i : ShelfModel.Sample) => ∀ (y : Atlas.Chip.Vec (k₀ := q2 (q14.run (q28.run (q40.run i)))) (p := q4 (q14.run (q28.run (q40.run i)))) (n := q6 (q14.run (q28.run (q40.run i)))) (b := q8 (q14.run
                                         (q28.run (q40.run i)))) (A := q15 (q28.run (q40.run i)) (q4 (q14.run (q28.run (q40.run i))))) (Sigma.snd (β := fun
                                         (ρ : (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst
                                         (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ)))) => Atlas.Chip (ρ.snd (β := fun (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas
                                         (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun
                                         (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))) (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))).fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).snd (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes)))) (Sigma.fst (β := fun
                                         (ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst
                                         (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ)))) × Atlas.Chip (ρ.snd (β := fun (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas
                                         (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun
                                         (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))) (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))).fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).snd (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes)))) => Type) (Sigma.mk (β := fun
                                         (ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst
                                         (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ)))) × Atlas.Chip (ρ.snd (β := fun (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas
                                         (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun
                                         (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))) (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))).fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).snd (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes)))) => Type) (Sigma.mk (β := fun
                                         (ρ : (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst
                                         (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ)))) => Atlas.Chip (ρ.snd (β := fun (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas
                                         (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun
                                         (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))) (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))).fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).snd (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes)))) (Sigma.mk (β := fun
                                         (ρ : (_ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) × ℝ) => (p : Nat.Primes) → Atlas (ρ.fst (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).fst (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ).fst (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes).snd (β := fun (ρ : Unit) => StationField)) p (ρ.fst (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ).snd (β := fun (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ)) (ρ.snd (β := fun
                                         (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ))) (Sigma.mk (β := fun (ρ : (_ : (_ : (_ : Unit) × StationField) × Nat.Primes) × ℕ) => ℝ) (Sigma.mk (β := fun
                                         (ρ : (_ : (_ : Unit) × StationField) × Nat.Primes) => ℕ) (Sigma.mk (β := fun (ρ : (_ : Unit) × StationField) => Nat.Primes) (Sigma.mk (β := fun (ρ : Unit) => StationField) () (q2 (q14.run (q28.run
                                         (q40.run i))))) (q4 (q14.run (q28.run (q40.run i))))) (q6 (q14.run (q28.run (q40.run i))))) (q8 (q14.run (q28.run (q40.run i))))) (q15 (q28.run (q40.run i)))) (q41 i)) (q18 (q28.run (q40.run i))))))
                                         (q18 (q28.run (q40.run i)))), Atlas.landHas (q29 (q40.run i)) y → Atlas.landHas (q29 (q40.run i)) (Atlas.Rod.hit (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q31 (q40.run i))))) y)) := (fun
        (q39 : Cell z p) (q40 : Reidx q28.stage) (q41 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q28.run (q40.run i)) (q4 (q14.run (q28.run (q40.run i)))))) (q42 : Rep q40.stage q39 q41) => have q43 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q28.run (q40.run i)))) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q28) q40) :);
        have q44 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run (q40.run i)))) q43 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q28) q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q28.run (q40.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q28) q40) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run
        (q40.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q28) q40) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q28.run (q40.run i))) q46
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q28) q40) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ q39 _ q41 q47 q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q40.run i))) q48 (Rep.reidx (Rep.reidx q19 q28) q40) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q49 :);
        let q52 := (vec z q39 q20 :); have q125 := (fun (q51 : Obj.El q52) (q53 : Reidx q40.stage) (q54 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q41 (q53.run i)) (q18 (q28.run (q40.run (q53.run i))))) (q55 : Rep q53.stage q51 q54) =>
        have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q28) q40) q53 :); have q57 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q28) q40) q53 :); have q58 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q28) q40) q53 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q28.run (q40.run (q53.run i)))))
        (@Transfer.Prog.models_empty q53.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q28.run (q40.run (q53.run i))))) q59 q57 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q28.run (q40.run (q53.run i))))) q60 q56 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q28) q40) q53 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q28.run (q40.run (q53.run i))))) q61 q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q28.run (q40.run (q53.run i)))) q63 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q28) q40) q53) :);
        have q65 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q28) q40) q53 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q40.run (q53.run i)))) q64 q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ q39 _ (fun i => q41 (q53.run i)) q66 (@Rep.reidx _ _ _ q39 q41 q42 q53) :); have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p q20) _ L _ (fun i => q29 (q40.run (q53.run i))) q67 (@Rep.reidx _ _ _ L _ (@Rep.reidx _ _ _ L q29 q30 q40) q53) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q52 _ q51 _ q54 q68 q55 :); have q70 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q69 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ a _ (fun i => q31
        (q40.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q32 q40) q53) :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt a) _ q111 :);
        have q113 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast a) _ (fun i => Nat.cast (q31 (q40.run (q53.run i)))) q64 q112 :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q110) _ q113 :);
        have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q18 (q28.run (q40.run (q53.run i)))) q64 q65 :); have q116 := (@Transfer.Prog.models_push q53.stage
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Wind (ρ.1.2 ρ.1.1.1.1.2)) (winds z p) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q20) (ballast z (hnatCast a)) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q28.run (q40.run (q53.run i))))⟩, q4 (q14.run (q28.run (q40.run
        (q53.run i))))⟩, q6 (q14.run (q28.run (q40.run (q53.run i))))⟩, q8 (q14.run (q28.run (q40.run (q53.run i))))⟩, q15 (q28.run (q40.run (q53.run i)))⟩, q18 (q28.run (q40.run (q53.run i)))⟩) (fun i => Atlas.ballast (Nat.cast (q31
        (q40.run (q53.run i))))) q115 q114 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q28.run (q40.run (q53.run i)))) q66 q65 :);
        have q118 := (@Transfer.Prog.models_push q53.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q20 q20) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q20) q20) q71 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q28.run (q40.run
        (q53.run i))))⟩, q4 (q14.run (q28.run (q40.run (q53.run i))))⟩, q6 (q14.run (q28.run (q40.run (q53.run i))))⟩, q8 (q14.run (q28.run (q40.run (q53.run i))))⟩, q15 (q28.run (q40.run (q53.run i)))⟩, q18 (q28.run (q40.run
        (q53.run i)))⟩, q18 (q28.run (q40.run (q53.run i)))⟩) (fun i => Atlas.Wind.pen (Atlas.ballast (Nat.cast (q31 (q40.run (q53.run i)))))) q117 (Transfer.Prog.rep_read _ _ _ _ _ q72 _ q116) :); have q119 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ q39 _ (fun i => q41 (q53.run i)) q118 (@Rep.reidx _ _ _ q39 q41 q42 q53) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) q52 _ q51 _ q54 q119 q55 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.hit._proof_1 qi1 z p q20 q20 q39 q71 q51) _ q120 :); have q122 := (@Transfer.Prog.models_push q53.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q52 (Transfer.Prog.push ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (parcel z p q20) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q20) q39) L) (Rod.hit q71 q51) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run (q28.run (q40.run (q53.run i))))⟩, q4 (q14.run (q28.run (q40.run
        (q53.run i))))⟩, q6 (q14.run (q28.run (q40.run (q53.run i))))⟩, q8 (q14.run (q28.run (q40.run (q53.run i))))⟩, q15 (q28.run (q40.run (q53.run i)))⟩, q18 (q28.run (q40.run (q53.run i)))⟩, q41 (q53.run i)⟩, q29 (q40.run (q53.run i))⟩)
        (fun i => Atlas.Rod.hit (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q31 (q40.run (q53.run i)))))) (q54 i)) q68 q121 :); have q123 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q122 :); (Transfer.tr_arrow
        (Land.Holds L q51) (Land.Holds L (Rod.hit q71 q51)) _ _ q70 q123 :) :); (Transfer.tr_all q52 _ (fun ⦃x⦄ => Land.Holds L x → Land.Holds L (Rod.hit q71 x)) (fun i ⦃x⦄ => Atlas.landHas (q29 (q40.run i)) x → Atlas.landHas (q29
        (q40.run i)) (Atlas.Rod.hit (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q31 (q40.run i))))) x)) q50 q125 :) :); have q128 := (Transfer.tr_all (chip z p) _ (fun ⦃c⦄ => ∀ ⦃x : Obj.El (vec z c q20)⦄, Land.Holds L x → Land.Holds L
        (Rod.hit q71 x)) (fun i ⦃c⦄ => ∀ ⦃x : Atlas.Chip.Vec c (q18 (q28.run i))⦄, Atlas.landHas (q29 i) x → Atlas.landHas (q29 i) (Atlas.Rod.hit (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q31 i)))) x)) q38 q127 :);
        have q132 : (∀ (q129 : ShelfModel.Sample) ⦃c : Atlas.Chip (q15 (q28.run q129) (q4 (q14.run (q28.run q129))))⦄ ⦃x : Atlas.Chip.Vec c (q18 (q28.run q129))⦄, Atlas.landHas (q29 q129) x → Atlas.landHas (q29 q129) (Atlas.Rod.hit
          (Atlas.Wind.pen (Atlas.ballast (Nat.cast (q31 q129)))) x)) := (fun (q129 : ShelfModel.Sample) => let q130 := (q14.run (q28.run q129) :); (@q0 (q2 q130) (q4 q130) (q6 q130) (q8 q130) (q15 (q28.run q129)) (q18 (q28.run q129))
        (q29 q129) (q31 q129) :) :); (Transfer.doneBase q28.stage _ (Transfer.finish (Rod.Sends q71 L L) _ q128 q132) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28.stage Type ℕ) q134 :) :); (Transfer.discharge _ _
        (parcel z p q20) _ _ q27 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q138 :) :); (Transfer.discharge _ _ q17 _ _ q13 q140 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q143 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q145 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q147 :)
      exact Transfer.doneClose _ _ q149); clear p ballast_le_nat a L; intro capture p capture capture capture capture L a)
  intro c x h
  change (↑(c.P.pp ^ (a : ℤ)) : c.P.F) • x ∈ L c
  rw [zpow_natCast,pp_pow]
  exact algebraMap_smul c.P.F (c.P.pi ^ a) x ▸ (L c).smul_mem _ h

lemma ballast_anti {a b} (l : a ≤ b) (L : z.soil p) :
    z.ballast b ◃ L ≤ z.ballast a ◃ L := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕˢ, b = a + n := by (suffices q0 : ∀ {a b : ℤ}, a ≤ b → ∃ n, b = a + Nat.cast n from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q30 := fun (q1 : ShelfModel.Stage) => have q28 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 a q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ q2
                                                   (@Transfer.Prog.models_empty q1) q3 :); have q26 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 b q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ b _ q4 q6 q5 :);
                                                   have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q25 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) =>
                                                   have q21 := (fun (q11 : Obj.El (fixed ℕ)) (q12 : Reidx q9.stage) (q13 : ShelfModel.Sample → ℕ) (q14 : Rep q12.stage q11 q13) => have q15 := (@instAddHy._proof_1 ℤ Int.instAdd a
                                                   (hnatCast q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ a _ (fun i => q2 (q9.run (q12.run i))) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx
                                                   (Rep.reidx q3 q9) q12) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ q13 (@Transfer.Prog.models_empty q12.stage) q14 :);
                                                   have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q11) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q11) _
                                                   (fun i => Nat.cast (q13 i)) q16 q18 :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q9) q12) (Transfer.Prog.rep_read _ _ _ _ _ q15 _ q19) :) :);
                                                   have q22 := (@Transfer.tr_ex q9.stage (fixed ℕ) (fun i => ℕ) (fun n => b = a + hnatCast n) (fun i n => q4 (q9.run i) = q2 (q9.run i) + Nat.cast n) (@Transfer.tr_std q9.stage Type ℕ) q21 :);
                                                   have q24 := (Transfer.finish _ _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q10 q23)) :); (Transfer.doneBase q9.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q25 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q28 :)
                                                 exact Transfer.doneClose _ _ q30); clear a b l; intro a b l); exact ⟨(b-a).toNat,by omega⟩
  rw [ballast_add,Wind.mul,Wind.le_iff]; exact z.ballast_le_nat ..

/-- Wind of musical beat index. -/
abbrev stroke (r : ℕˢ) : z.Wind p := z.gust (z.rhythm r)

lemma stroke_add (r s) : z.stroke (p := p) (r+s) = z.stroke r * z.stroke s := by
  rw [← z.gust_dplus]; unfold stroke
  congr 1
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (r s : ℕ), (fun (c : Atlas.Chip (capture_3 p)) =>
     (r + s) * Atlas.Chip.beat c) = (fun (c : Atlas.Chip (capture_3 p)) => r * Atlas.Chip.beat c) + fun (c : Atlas.Chip (capture_3 p)) => s * Atlas.Chip.beat c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      let q60 := Pulse z p
      have q99 := fun (q32 : ShelfModel.Stage) => have q97 := (fun (q33 : ShelfModel.Sample → StationField) (q34 : Rep q32 z.k q33) => have q41 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q33
        (@Transfer.Prog.models_empty q32) q34 :); have q95 := (fun (q35 : ShelfModel.Sample → Nat.Primes) (q36 : Rep q32 p q35) => have q93 := (fun (q37 : ShelfModel.Sample → ℕ) (q38 : Rep q32 z.n q37) =>
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q37 q41 q38 :); have q91 := (fun (q39 : ShelfModel.Sample → ℝ) (q40 : Rep q32 z.bar q39) => have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q39 q42 q40 :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q43 :); have q90 := (fun (q45 : Reidx q32)
        (q46 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q33 (q45.run i)) p (q37 (q45.run i)) (q39 (q45.run i))) (q47 : Rep q45.stage (maps z) q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q33 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q34 q45) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q35 (q45.run i)) q48
        (Rep.reidx q36 q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q37 (q45.run i)) q49 (Rep.reidx q38 q45) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q39 (q45.run i)) q50 (Rep.reidx q40 q45) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q46 q51 q47 :); have q53 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q46 i (q35 (q45.run i))))
        (@Transfer.Prog.models_empty q45.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q54 (@Transfer.tr_std q45.stage Type ℕ) :);
        have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q55 :); have q89 := (fun (q57 : Reidx q45.stage) (q58 : (i : ShelfModel.Sample) → Atlas.Chip (q46 (q57.run i) (q35 (q45.run (q57.run i)))) → ℕ)
        (q59 : Rep q57.stage (I := q60) (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q33 (q45.run (q57.run i))) (p := q35 (q45.run (q57.run i))) (q46 (q57.run i) (q35 (q45.run (q57.run i)))) → ℕ) (rhythm z r) q58) =>
        have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q33 (q45.run (q57.run i))) (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q34 q45) q57) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q35 (q45.run (q57.run i))) q61 (Rep.reidx (Rep.reidx q36 q45) q57) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q37 (q45.run (q57.run i))) q62 (Rep.reidx (Rep.reidx q38 q45) q57) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q39 (q45.run (q57.run i))) q63 (Rep.reidx
        (Rep.reidx q40 q45) q57) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q46 (q57.run i)) q64 (@Rep.reidx _ q17 _ _ q46 q47 q57) :);
        have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q46 (q57.run i) (q35
        (q45.run (q57.run i))))) (@Transfer.Prog.models_empty q57.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q67 (@Transfer.tr_std q57.stage Type ℕ) :);
        have q69 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q68 :); have q88 := (fun (q70 : Reidx q57.stage) (q71 : (i : ShelfModel.Sample) → Atlas.Chip (q46 (q57.run (q70.run i)) (q35 (q45.run (q57.run (q70.run i))))) → ℕ)
        (q72 : Rep q70.stage (I := q60) (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q33 (q45.run (q57.run (q70.run i)))) (p := q35 (q45.run (q57.run (q70.run i)))) (q46 (q57.run (q70.run i)) (q35 (q45.run (q57.run
        (q70.run i))))) → ℕ) (rhythm z s) q71) => have q73 := (Rep.reidx (Rep.reidx (Rep.reidx q38 q45) q57) q70 :); have q74 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q45) q57) q70 :); have q75 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q33 (q45.run (q57.run (q70.run i)))) (@Transfer.Prog.models_empty q70.stage) q74 :); have q76 := (Rep.reidx (Rep.reidx (Rep.reidx q36 q45) q57) q70 :);
        have q77 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q35 (q45.run (q57.run (q70.run i)))) q75 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q37 (q45.run
        (q57.run (q70.run i)))) q77 q73 :); have q79 := (Rep.reidx (Rep.reidx (Rep.reidx q40 q45) q57) q70 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q39 (q45.run (q57.run
        (q70.run i)))) q78 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q46 (q57.run (q70.run i))) q80 (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ q46 q47 q57) q70) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q60 _ (rhythm z r) _ (fun i => q58 (q70.run i)) q81 (@Rep.reidx _ q60 _ _ q58 q59 q70) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q60 _ (rhythm z s) _ q71 q82 q72 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i =>
        Atlas.Chip (q46 (q57.run (q70.run i)) (q35 (q45.run (q57.run (q70.run i)))))) (@Transfer.Prog.models_empty q70.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q84 (@Transfer.tr_std q70.stage Type ℕ) :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q87 := (@Transfer.Prog.fits q70.stage
        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ)) (fun ρ =>
        Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip
        (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q60 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q60 (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z r)) (rhythm z s)) q60 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q33 (q45.run
        (q57.run (q70.run i)))⟩, q35 (q45.run (q57.run (q70.run i)))⟩, q37 (q45.run (q57.run (q70.run i)))⟩, q39 (q45.run (q57.run (q70.run i)))⟩, q46 (q57.run (q70.run i))⟩, q58 (q70.run i)⟩, q71 i⟩) q83 q86 :);
        (Transfer.doneBase q70.stage _ q87 :) :); (Transfer.discharge _ _ q60 _ _ q69 q88 :) :); (Transfer.discharge _ _ q60 _ _ q56 q89 :) :); (Transfer.discharge _ _ q17 _ _ q44 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32 Type ℝ) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type Nat.Primes) q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 1) StationField) q97 :)
      have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q119 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q117 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q115 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q114 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q22 (Rep.reidx q5 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q23 (Rep.reidx q7 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q24 (Rep.reidx q9 q14) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q25 q16 :); have q112 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : Rep q14.stage r q18) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ r _ q18 (@Transfer.Prog.models_empty q14.stage) q19 :); have q100 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p r) _ (@Transfer.Prog.models_push _ _ _ _ _ r _ q18 q26 q19) :);
        have q101 := (@Transfer.Prog.models_push q14.stage ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q60
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z r) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, q4 (q14.run i)⟩, q6
        (q14.run i)⟩, q8 (q14.run i)⟩, q15 i⟩) (fun i c => q18 i * Atlas.Chip.beat c) q26 q100 :); have q110 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q14.stage s q20) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ s _ q20 q27 q21 :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat r s) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (r + s) _ (fun i =>
        q18 i + q20 i) q26 q29 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p (r + s)) _ q30 :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p s) _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ q20 q26 q21) :); have q103 := (@Transfer.Prog.models_push q14.stage
        ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × (Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ)) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → ℕ) q60
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2) → ℕ) q60 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (rhythm z r)) (rhythm z s) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q14.run i)⟩, q4 (q14.run i)⟩, q6 (q14.run i)⟩, q8 (q14.run i)⟩, q15 i⟩, fun c =>
        q18 i * Atlas.Chip.beat c⟩) (fun i c => q20 i * Atlas.Chip.beat c) q101 q102 :); have q104 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q99) _ q103 :); have q105 := (Transfer.tr_eq _ _ (rhythm z (r + s)) (dplus z
        (rhythm z r) (rhythm z s)) _ _ q31 q104 :); have q108 := (fun (q106 : ShelfModel.Sample) => @q0 (q2 (q14.run q106)) (q4 (q14.run q106)) (q6 (q14.run q106)) (q8 (q14.run q106)) (q15 q106) (q18 q106) (q20 q106) :);
        (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q105 q108) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage Type ℕ) q112 :) :); (Transfer.discharge _ _ q17 _ _ q13 q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q121 :)
      exact Transfer.doneClose _ _ q123); clear p stroke_add r s; intro capture p capture capture capture r s); funext; exact add_mul ..

lemma stroke_anti {r s} (l : r ≤ s) (L : z.soil p) :
    z.stroke s ◃ L ≤ z.stroke r ◃ L :=
  z.gust_anti (by (suffices q0 : ∀ {r s : ℕ}, r ≤ s → ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (c : Atlas.Chip (capture_3 p)), (fun c =>
                     r * Atlas.Chip.beat c) c ≤ (fun c => s * Atlas.Chip.beat c) c from (by
                      set_option backward.isDefEq.respectTransparency false in
                      rename_i qi1
                      let q34 := chip z p
                      have q79 := fun (q1 : ShelfModel.Stage) => have q77 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 r q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ q2
                        (@Transfer.Prog.models_empty q1) q3 :); have q75 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 s q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ q4 q6 q5 :);
                        have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q74 : (∀ (q9 : Reidx q1), (∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) → Transfer.Need q9.stage (Transfer.charge
                                                                                                    (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (std ℝ) z.bar) (std ℕ) z.n) (std Nat.Primes) p)
                                                                                                    (std StationField) z.k) (∀ (x : Obj.El q34), ieval (rhythm z r) x ≤ ieval (rhythm z s) x)) := (fun (q9 : Reidx q1)
                        (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) ≤ q4 (q9.run i)) => let q11 := (q9.stage :); have q72 := (fun (q12 : ShelfModel.Sample → StationField) (q13 : Rep q11 z.k q12) =>
                        have q20 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q12 (@Transfer.Prog.models_empty q11) q13 :); have q70 := (fun (q14 : ShelfModel.Sample → Nat.Primes)
                        (q15 : Rep q11 p q14) => have q68 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q11 z.n q16) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q16 q20 q17 :); have q66 := (fun
                        (q18 : ShelfModel.Sample → ℝ) (q19 : Rep q11 z.bar q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q18 q21 q19 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ =>
                        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q22 :); have q65 := (fun (q24 : Reidx q11) (q25 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q12 (q24.run i)) p (q16 (q24.run i)) (q18 (q24.run i)))
                        (q26 : Rep q24.stage (maps z) q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q12 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
                        (Rep.reidx q13 q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q14 (q24.run i)) q27 (Rep.reidx q15 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ z.n _ (fun i => q16 (q24.run i)) q28 (Rep.reidx q17 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q18 (q24.run i)) q29 (Rep.reidx q19 q24) :);
                        have q31 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q25 q30 q26 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                        (ρ.2 ρ.1.1.1.2)) _ _ q31 :); have q59 := (fun (q33 : Obj.El q34) (q35 : Reidx q24.stage) (q36 : (i : ShelfModel.Sample) → Atlas.Chip (q25 (q35.run i) (q14 (q24.run (q35.run i))))) (q37 : Rep q35.stage q33 q36) =>
                        have q38 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q12 (q24.run (q35.run i))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q13 q24) q35) :);
                        have q39 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q14 (q24.run (q35.run i))) q38 (Rep.reidx (Rep.reidx q15 q24) q35) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                        (fixed ℕ) _ z.n _ (fun i => q16 (q24.run (q35.run i))) q39 (Rep.reidx (Rep.reidx q17 q24) q35) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q18 (q24.run (q35.run i))) q40
                        (Rep.reidx (Rep.reidx q19 q24) q35) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q25 (q35.run i)) q41
                        (@Rep.reidx _ _ _ _ q25 q26 q35) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type)
                        (GermKit.U.standard Type) _ q34 _ (fun i => Atlas.Chip (q25 (q35.run i) (q14 (q24.run (q35.run i))))) (@Transfer.Prog.models_empty q35.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type)
                        (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q44 (@Transfer.tr_std q35.stage Type ℕ) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ r _ (fun i => q2 (q9.run (q24.run (q35.run i)))) q42
                        (Rep.reidx (Rep.reidx (Rep.reidx q3 q9) q24) q35) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p r) _ q46 :); have q48 := (@Transfer.Prog.models_push q35.stage
                        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q34 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                        (GermKit.U.standard Type) Transfer.Prog.empty q34) (fixed ℕ)) (rhythm z r) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q25 (q35.run i) (q14 (q24.run (q35.run i))))⟩, ℕ⟩) (fun i c => q2 (q9.run (q24.run
                        (q35.run i))) * Atlas.Chip.beat c) q45 q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q34 _ q33 _ q36 q48 q37 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q34 (fixed ℕ)
                        (rhythm z r) q33) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (rhythm z r) q33) _ (fun i => q2 (q9.run (q24.run (q35.run i))) * Atlas.Chip.beat (q36 i))
                        (@Transfer.Prog.models_empty q35.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ s _ (fun i => q4 (q9.run (q24.run (q35.run i)))) q42 (Rep.reidx (Rep.reidx
                        (Rep.reidx q5 q9) q24) q35) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@rhythm._proof_1 qi1 z p s) _ q52 :); have q54 := (@Transfer.Prog.models_push q35.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                        ρ.1.2 → ρ.2) (Arr q34 (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q34)
                        (fixed ℕ)) (rhythm z s) (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q25 (q35.run i) (q14 (q24.run (q35.run i))))⟩, ℕ⟩) (fun i c => q4 (q9.run (q24.run (q35.run i))) * Atlas.Chip.beat c) q45 q53 :);
                        have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q34 _ q33 _ q36 q54 q37 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q34 (fixed ℕ) (rhythm z s) q33) _ q55 :);
                        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval (rhythm z s) q33) _ (fun i => q4 (q9.run (q24.run (q35.run i))) * Atlas.Chip.beat (q36 i)) q51 q56 :); (Transfer.Prog.tr_readProp _ (fun ρ =>
                        ρ.1.2 ≤ ρ.2) _ _ q57 :) :); have q60 := (@Transfer.tr_all q24.stage q34 (fun i => Atlas.Chip (q25 i (q14 (q24.run i)))) (fun c => ieval (rhythm z r) c ≤ ieval (rhythm z s) c) (fun i c => q2 (q9.run
                        (q24.run i)) * Atlas.Chip.beat c ≤ q4 (q9.run (q24.run i)) * Atlas.Chip.beat c) q32 q59 :); have q63 := (fun (q61 : ShelfModel.Sample) => @q0 _ _ (q10 (q24.run q61)) (q12 (q24.run q61)) (q14 (q24.run q61)) (q16
                        (q24.run q61)) (q18 (q24.run q61)) (q25 q61) :); (Transfer.doneBase q24.stage _ (Transfer.finish _ _ q60 q63) :) :); (Transfer.discharge _ _ (atlases z) _ _ q23 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _
                        (@Transfer.tr_std q11 Type ℝ) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type ℕ) q68 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 Type Nat.Primes) q70 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11 (Type 1) StationField) q72 :) :); (Transfer.dischargeProof _ _ _ l _ q8 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q75 :) :);
                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q77 :)
                      exact Transfer.doneClose _ _ q79); clear p stroke_anti r s l L; intro r s l capture p capture capture capture); exact fun _ => Nat.mul_le_mul_right _ l) _


end Params
end OAI.NumberTheory.RankCircuits.Square
