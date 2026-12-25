-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Depth
public import OAI.Internal.ProofLocalInstance

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

structure Atlas (k₀ : StationField) (p : Nat.Primes) (n : ℕ) (b : ℝ) where
  g : Mesh p
  J : ℤ
  window : b ≤ rho p J
  P (v : FinEmb k₀.K p) : WPrism v J
  fine : g.err ≤ Real.exp (-n)
  tiny (v) : (P v).μ ≤ Real.exp (-n)


variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

instance [PrismAPI] : Nonempty (Atlas k₀ p n b) := by
  have pos := Real.exp_pos (-n)
  obtain ⟨g,hg⟩ := Mesh.fine p pos
  obtain ⟨J,hJ⟩ := rho_high p b
  choose P h using fun v : FinEmb k₀.K p => PrismAPI.fine v J _ pos
  exact ⟨⟨g,J,hJ,P,hg,fun v => (h v).le⟩⟩

def k (_A : Atlas k₀ p n b) := ⌈b^2*n/ell p⌉₊

structure Chip where
  v : FinEmb k₀.K p
  i : A.g.Tile

namespace Chip
variable {A} (c : A.Chip)

abbrev P := A.P c.v
abbrev cell := A.g.cell c.i
def beat := A.g.depth c.P (b/4*n) c.i
def D : c.P.Pane := ⟨A.k,8*c.beat⟩

lemma fits : c.cell.b * (2*b*n) ≤ c.D.d * c.P.μ := by
  simp only [D,Nat.cast_mul,Nat.cast_ofNat,beat]
  linarith [A.g.depth_fit c.P (b/4*n) c.i]

end Chip

def scanner (v) {S} (E : Spectrum.Frame S) : Scanner A.g (A.P v) S where
  E := E
  k := A.k
  d i := (⟨v,i⟩ : A.Chip).D.d

lemma fits (v) {S} (E : Spectrum.Frame S) : (A.scanner v E).Fits (2*b*n) :=
  fun i => (⟨v,i⟩ : A.Chip).fits

end Atlas

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def atlases := Transfer.Prog.readType ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty
  (delta% z.toAmbient.1)) (delta% z.toSettings.9)) (delta% z.toSettings.6))

def maps : z.atlases := @Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (fun ρ => (x : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2) x (delta% (delta% ρ.1).2) (delta% ρ.2)) (fun
  (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) => fun (x11 : Nat.Primes) => @Classical.ofNonempty (Atlas (delta% (delta% (delta% ρ.1).1).2) x11 (delta% (delta% ρ.1).2) (delta% ρ.2)) (((fun hpb0 hpb1 => (by
                            (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             exact @Atlas.instNonemptyOfPrismAPI hpb0.fst.fst.snd hpb1 hpb0.fst.snd hpb0.snd qi1))) : ∀ (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (x : Nat.Primes), Nonempty (Atlas (delta% (delta% (delta% ρ.1).1).2) x (delta% (delta% ρ.1).2) (delta% ρ.2))) ρ x11)) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (atlases z) (by
                            (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1
                             have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                               (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                               (fixed ℕ) _ z.n _ q4 q8 q5 :); have q13 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
                               have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (x : Nat.Primes) → Atlas ρ.1.1.2 x ρ.1.2 ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (fun ρ =>
                               (x : Nat.Primes) → Atlas ρ.1.1.2 x ρ.1.2 ρ.2) (fun ρ x => Classical.ofNonempty) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
                               ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.n) z.bar) (atlases z) (fun i =>
                               ⟨⟨⟨PUnit.unit, q2 i⟩, q4 i⟩, q6 i⟩) q10 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
                               (@Transfer.tr_std q1 Type ℕ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q17 :)
                             exact Transfer.doneClose _ _ q19))

def platesOf (p : HPrime) := Transfer.Prog.readType ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
  (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9))
  (delta% z.toSettings.6))

def atlas (p : HPrime) : z.platesOf p := Transfer.Prog.read ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Nat.Primes)
  (fun ρ => Atlas (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) (delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% ρ.1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × ℕ)
  (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1))
  (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) p) (platesOf z p) (by
                                             (set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 _
                                              have q36 := fun (q1 : ShelfModel.Stage) => have q34 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q30 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
                                                have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q29 := (fun (q12 : Reidx q1)
                                                (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage (maps z) q13) => have q17 := (Transfer.Prog.models_push _
                                                (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q18 := (Transfer.Prog.models_push _ (fun ρ =>
                                                ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q17 (Rep.reidx q5 q12) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q18
                                                (Rep.reidx q7 q12) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q19 q14 :); have q27 := (fun
                                                (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q20 q16 :);
                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q17 q16 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4
                                                (q12.run i)) q22 (Rep.reidx q5 q12) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q23 (Rep.reidx q7 q12) :);
                                                have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q24 :); have q26 := (@Transfer.Prog.fits q12.stage
                                                ((_ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2)) × Nat.Primes) (fun ρ => Atlas ρ.1.1.1.1.2 ρ.2 ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
                                                ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push
                                                ((_ : (_ : (_ : PUnit.{1}) × StationField) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × ℕ)
                                                (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                                (fixed StationField) Transfer.Prog.empty z.k) z.n) z.bar) (maps z)) p) (platesOf z p) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q4 (q12.run i)⟩, q6 (q12.run i)⟩, q13 i⟩, q15 i⟩) q21 q25 :);
                                                (Transfer.doneBase q12.stage _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Nat.Primes) q27 :) :); (Transfer.discharge _ _ (atlases z) _ _ q11 q29 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q34 :)
                                              exact Transfer.doneClose _ _ q36))

def chip (p : HPrime) := Transfer.Prog.readType ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)))
  (fun ρ => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push
  ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
  (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z))

end Params



end OAI.NumberTheory.RankCircuits.Square
