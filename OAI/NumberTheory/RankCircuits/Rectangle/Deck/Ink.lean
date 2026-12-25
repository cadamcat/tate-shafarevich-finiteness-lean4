-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Rod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096


namespace Atlas

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ} {I : Type}
variable (A : Atlas k₀ p n b)

def fee (X Y : A.Land I) (v : FinEmb k₀.K p) :=
  ∑ i, (A.g.cell i).mu * len X Y ⟨v,i⟩
def crates (j : ℕ) (I : Type) : A.Land I :=
  fun c => lanes I (c.P.crate j c.D.d)

end Atlas

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

abbrev soil (p) := z.Land p z.L
abbrev yarn (c : z.Cell p) := z.vec c z.L
abbrev Flag (p) := IPred (z.chip p)

section
variable {I : NSA.Obj.{0}}

open DeskTheory
abbrev costs (p : HPrime) := z.k.fin p ⟶ᵢ ℝˢ

def tab (a : z.costs p) : ℝˢ :=
  Transfer.Prog.read ((_ : (_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × (FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2) → ℝ)) × Type) × ℕ) (fun ρ => ℝ) (fun ρ => (∑ v, wt
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K * (delta% (delta% (delta% ρ.1).1).2) v) / (Nat.cast (Module.finrank ℚ (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2).K) * Nat.cast (Nat.card
    (delta% (delta% ρ.1).2)) * Nat.cast (delta% ρ.2) * Nat.cast (delta% ρ.2))) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × (FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2) → ℝ)) × Type) (fun ρ => ℕ)
    (fixed ℕ) (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × (FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2) → ℝ)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
    ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => FinEmb (delta% (delta% ρ.1).2).K (delta% ρ.2) → ℝ) (costs z p) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
    (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) a) (delta% z.toSettings.12)) (delta% z.toSettings.9)) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q30 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 z.L q4) => have q28 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q26 := (fun
         (q8 : ShelfModel.Sample → Nat.Primes) (q9 : Rep q1 p q8) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q8 q10 q9 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
         FinEmb ρ.1.2.K ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin z.k p) _ (fun i => FinEmb (q2 i).K (q8 i)) (@Transfer.Prog.models_empty q1) q12 :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q13 (@Transfer.tr_std q1 Type ℝ) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :);
         have q25 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → FinEmb (q2 (q16.run i)).K (q8 (q16.run i)) → ℝ) (q18 : Rep q16.stage a q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx q3 q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q8 (q16.run i)) q19
         (Rep.reidx q9 q16) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.2.K ρ.2 → ℝ) (costs z p) _ a _ q17 q20 q18 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
         (fun i => q4 (q16.run i)) q21 (Rep.reidx q5 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q16.run i)) q22 (Rep.reidx q7 q16) :); have q24 := (Transfer.Prog.fits _ (fun ρ => ℝ)
         (fun ρ => (∑ v, wt ρ.1.1.1.1.2.K * ρ.1.1.2 v) / (Nat.cast (Module.finrank ℚ ρ.1.1.1.1.2.K) * Nat.cast (Nat.card ρ.1.2) * Nat.cast ρ.2 * Nat.cast ρ.2)) _ (fixed ℝ) _ q23 (@Transfer.tr_std q16.stage Type ℝ) :);
         (Transfer.doneBase q16.stage _ q24 :) :); (Transfer.discharge _ _ (costs z p) _ _ q15 q25 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q26 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q32 :)
       exact Transfer.doneClose _ _ q34))

def crates (j : ℕˢ) : z.Land p I :=
  Transfer.Prog.read ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × ℕ) × Type)
    (fun ρ => Atlas.Land ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% ρ.2)) (fun ρ => Atlas.crates ((delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
    (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) j) I) (parcel z p I) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q42 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q40 := (fun
         (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q38 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) =>
         let q15 := (q12.stage :); fun (q14 : Rep q15 (maps z) q13) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q15)
         (Rep.reidx q3 q12) :); have q36 := (fun (q16 : ShelfModel.Sample → Nat.Primes) (q17 : Rep q15 p q16) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q16 q22 q17 :);
         have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q23 (Rep.reidx q5 q12) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q24
         (Rep.reidx q7 q12) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q25 q14 :); have q34 := (fun (q18 : ShelfModel.Sample → ℕ)
         (q19 : Rep q15 j q18) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q18 q26 q19 :); have q32 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15 I q20) => have q28 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ I _ q20 q27 q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q20 q26 q21 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land
         (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q31 := (@Transfer.Prog.fits q15 ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) × Type)
         (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.2) (fun ρ => Atlas.crates (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
         ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
         (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
         (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) j) I) (parcel z p I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q16 i⟩, q4 (q12.run i)⟩, q6
         (q12.run i)⟩, q13 i⟩, q18 i⟩, q20 i⟩) q28 q30 :); (Transfer.doneBase q15 _ q31 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q32 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q15 Type ℕ) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Nat.Primes) q36 :) :); (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first
         (GermKit.U.standard Type) I) (fixed ℕ) j) hPrimes p) (Transfer.Prog.Fits ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) × Type)
         (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.2) (fun ρ => Atlas.crates (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
         ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
         ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
         (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
         (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) j) I) (parcel z p I)) (atlases z) (maps z) (fun i => (p : Nat.Primes) → Atlas (q2 i) p (q4 i)
         (q6 i)) q11 q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q44 :)
       exact Transfer.doneClose _ _ q46))

lemma crates_master : z.crates (I := I) (p := p) (z.countMaster p) = z.sea := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {I : Type}, Atlas.crates
     (capture_3 p) ⌈capture_2 ^ 2 * Nat.cast capture_1 / Real.log (Nat.cast p.val)⌉₊ I = Atlas.sea (capture_3 p) I from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q64 := fun (q19 : ShelfModel.Stage) => have q62 := (fun (q20 : ShelfModel.Sample → StationField) (q21 : Rep q19 z.k q20) => have q26 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q20
        (@Transfer.Prog.models_empty q19) q21 :); have q60 := (fun (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 z.n q22) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q22 q26 q23 :); have q58 := (fun
        (q24 : ShelfModel.Sample → ℝ) (q25 : Rep q19 z.bar q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q24 q27 q25 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q28 :); have q56 := (fun (q30 : Reidx q19) (q31 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q20 (q30.run i)) p (q22 (q30.run i)) (q24 (q30.run i))) =>
        let q33 := (q30.stage :); fun (q32 : Rep q33 (maps z) q31) => have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q20 (q30.run i)) (@Transfer.Prog.models_empty q33)
        (Rep.reidx q21 q30) :); have q54 := (fun (q34 : ShelfModel.Sample → Nat.Primes) (q35 : Rep q33 p q34) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q34 q40 q35 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q22 (q30.run i)) q41 (Rep.reidx q23 q30) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q24 (q30.run i)) q42
        (Rep.reidx q25 q30) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q31 q43 q32 :); have q52 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q33
        (countMaster z p) q36) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (countMaster z p) _ q36 q44 q37 :); have q50 := (fun (q38 : ShelfModel.Sample → Type) (q39 : Rep q33 I q38) =>
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q38 q45 q39 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q38 q44 q39 :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q47 :); have q49 := (@Transfer.Prog.fits q33
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) × Type) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.2) (fun ρ => Atlas.crates
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (countMaster z p)) I) (parcel z p I) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q20 (q30.run i)⟩, q34 i⟩, q22
        (q30.run i)⟩, q24 (q30.run i)⟩, q31 i⟩, q36 i⟩, q38 i⟩) q46 q48 :); (Transfer.doneBase q33 _ q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 (Type 1) Type) q50 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q33 Type ℕ) q52 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q33 Type Nat.Primes) q54 :) :); (@Transfer.discharge.{1} q19 (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first
        (GermKit.U.standard Type) I) (fixed ℕ) (countMaster z p)) hPrimes p) (Transfer.Prog.Fits
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) × Type) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.2) (fun ρ => Atlas.crates
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℕ) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) (countMaster z p)) I) (parcel z p I)) (atlases z) (maps z) (fun i => (p : Nat.Primes) → Atlas (q20 i) p
        (q22 i) (q24 i)) q29 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℝ) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q60 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 (Type 1) StationField) q62 :)
      have q70 := @instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 z.bar
      have q96 := fun (q1 : ShelfModel.Stage) => have q94 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q92 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q90 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q88 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q87 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q65 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q65 (Rep.reidx q5 q14) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q66 (Rep.reidx q7 q14) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q67 (Rep.reidx q9 q14) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q68 q16 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q9 q14) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (wideMaster z) _ (fun i => q8 (q14.run i) ^ 2 :) (@Transfer.Prog.models_empty q14.stage) (Transfer.Prog.rep_read _ _ _ _ _ q70 _ q71) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q72 (Rep.reidx q7 q14) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q73
        (Rep.reidx q5 q14) :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (step._proof_1 z p (wideMaster z)) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (countMaster z p) _ (fun i => ⌈q8
        (q14.run i) ^ 2 * Nat.cast (q6 (q14.run i)) / Real.log (Nat.cast (q4 (q14.run i)).val)⌉₊ :) q69 q75 :); have q85 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q14.stage I q17) => have q77 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ I _ q17 q76 q18 :); have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q64) _ q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (@sea._proof_1 qi1 z p I) _
        (@Transfer.Prog.models_push _ _ _ _ _ I _ q17 q69 q18) :); have q80 := (Transfer.tr_eq _ _ (crates z (countMaster z p)) (sea z) _ _ q78 q79 :); have q83 := (fun (q81 : ShelfModel.Sample) => @q0 (q2 (q14.run q81)) (q4 (q14.run q81))
        (q6 (q14.run q81)) (q8 (q14.run q81)) (q15 q81) (q17 q81) :); (Transfer.doneBase q14.stage _ (Transfer.finish _ _ q80 q83) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q85 :) :);
        (Transfer.discharge _ _ (atlases z) _ _ q13 q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q88 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q90 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q94 :)
      exact Transfer.doneClose _ _ q96); clear p I crates_master; intro capture p capture capture capture I); rfl

set_option maxHeartbeats 4000000 in
def req (X Y : z.Land p I) : z.costs p :=
  Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) p
    (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) × Atlas.Land ((delta% ρ.2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2)) × Atlas.Land ((delta% (delta% ρ.1).2)
    (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => FinEmb (delta% (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).1).2).K
    (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2) → ℝ) (fun ρ => Atlas.fee ((delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) p (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) × Atlas.Land ((delta% ρ.2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2))
    (fun ρ => Atlas.Land ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)) (parcel z p I) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) p (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2))) (fun ρ => Atlas.Land ((delta% ρ.2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2)) (delta% (delta% ρ.1).2)) (parcel z p I) (Transfer.Prog.push
    ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) p (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2)) (atlases z) (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
    ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
    (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) I) (maps z)) X) Y) (costs z p) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1
       have q66 := fun (q1 : ShelfModel.Stage) => have q64 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q62 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q60 := (fun
         (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q59 := (fun (q12 : Reidx q1) (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage
         (maps z) q13) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q57 := (fun
         (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q19 q16 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q20 (Rep.reidx q5 q12) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q21 (Rep.reidx q7 q12) :);
         have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q22 q14 :); have q55 := (fun (q17 : ShelfModel.Sample → Type) (q18 : Rep q12.stage I q17) =>
         have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q17 q23 q18 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q24 :); have q53 := (fun
         (q26 : Reidx q12.stage) (q27 : (i : ShelfModel.Sample) → Atlas.Land (q13 (q26.run i) (q15 (q26.run i))) (q17 (q26.run i))) (q28 : Rep q26.stage X q27) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ z.k _ (fun i => q2 (q12.run (q26.run i))) (@Transfer.Prog.models_empty q26.stage) (Rep.reidx (Rep.reidx q3 q12) q26) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
         q15 (q26.run i)) q29 (Rep.reidx q16 q26) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run (q26.run i))) q30 (Rep.reidx (Rep.reidx q5 q12) q26) :);
         have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run (q26.run i))) q31 (Rep.reidx (Rep.reidx q7 q12) q26) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q13 (q26.run i)) q32 (@Rep.reidx _ _ _ _ q13 q14 q26) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
         (fun i => q17 (q26.run i)) q33 (Rep.reidx q18 q26) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q34 :); have q51 := (fun (q36 : Reidx q26.stage)
         (q37 : (i : ShelfModel.Sample) → Atlas.Land (q13 (q26.run (q36.run i)) (q15 (q26.run (q36.run i)))) (q17 (q26.run (q36.run i)))) (q38 : Rep q36.stage Y q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField)
         (fixed StationField) _ z.k _ (fun i => q2 (q12.run (q26.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q26) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
         Nat.Primes) hPrimes _ p _ (fun i => q15 (q26.run (q36.run i))) q39 (Rep.reidx (Rep.reidx q16 q26) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run (q26.run (q36.run i)))) q40
         (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q26) q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run (q26.run (q36.run i)))) q41 (Rep.reidx (Rep.reidx
         (Rep.reidx q7 q12) q26) q36) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q17 (q26.run (q36.run i))) q42 (Rep.reidx (Rep.reidx q18 q26) q36) :);
         have q44 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2) (atlases z) _ (maps z) _ (fun i => q13 (q26.run (q36.run i))) q43 (@Rep.reidx _ _ _ _ _
         (@Rep.reidx _ _ _ _ q13 q14 q26) q36) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) (parcel z p I) _ X _ (fun i => q27 (q36.run i)) q44 (@Rep.reidx _ _ _ X q27 q28 q36) :);
         have q46 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) (parcel z p I) _ Y _ q37 q45 q38 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin z.k p) _
         (fun i => FinEmb (q2 (q12.run (q26.run (q36.run i)))).K (q15 (q26.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q26) q36)) (Rep.reidx (Rep.reidx q16 q26) q36))) :); have q48 := (Transfer.Prog.models_push _
         (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q47 (@Transfer.tr_std q36.stage Type ℝ) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :);
         have q50 := (@Transfer.Prog.fits q36.stage ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2)) × Atlas.Land
         (ρ.2 ρ.1.1.1.1.2) ρ.1.2) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) (fun ρ => FinEmb ρ.1.1.1.1.1.1.1.2.K ρ.1.1.1.1.1.1.2 → ℝ) (fun ρ => Atlas.fee (ρ.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
         ((ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2)) × Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Land
         (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) (parcel z p I) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2)) (fun ρ =>
         Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) (parcel z p I) (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2) (atlases z)
         (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
         (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
         StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) I) (maps z)) X) Y) (costs z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run (q26.run (q36.run i)))⟩, q15 (q26.run (q36.run i))⟩, q4 (q12.run (q26.run
         (q36.run i)))⟩, q6 (q12.run (q26.run (q36.run i)))⟩, q17 (q26.run (q36.run i))⟩, q13 (q26.run (q36.run i))⟩, q27 (q36.run i)⟩, q37 i⟩) q46 q49 :); (Transfer.doneBase q36.stage _ q50 :) :); (Transfer.discharge _ _
         (parcel z p I) _ _ q35 q51 :) :); (Transfer.discharge _ _ (parcel z p I) _ _ q25 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage (Type 1) Type) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q12.stage Type Nat.Primes) q57 :) :); (Transfer.discharge _ _ (atlases z) _ _ q11 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q1 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q64 :)
       exact Transfer.doneClose _ _ q66))

lemma total_req (X Y : z.Land p I) : z.tab (z.req X Y) = z.vol X Y := by
  (suffices q0 : ∀ (fld : StationField) (kit : Kit fld.K) (L : Type) (n : ℕ), 0 < n → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L)
     (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {I : Type} (X Y : Atlas.Land (maps p) I), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he;
     (∑ v, wt fld.K * Atlas.fee (maps p) X Y v) / (Nat.cast (Module.finrank ℚ fld.K) * Nat.cast (Nat.card L) * Nat.cast n * Nat.cast n) = (Atlas.measure (maps p)).eval fun x => Atlas.len X Y x / (Atlas.Chip.cell x).b / (Nat.cast
     (Module.finrank ℚ fld.K) * Nat.cast (Nat.card L) * Nat.cast n * Nat.cast n) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q15 := GermKit.U.standard Type
      let q16 := z.toSettings
      let q17 := q16.L
      let q31 := fixed ℝ
      let q57 := atlases z
      let q58 := maps z
      let q86 := parcel z p I
      have q131 := fun (q98 : ShelfModel.Stage) => have q129 := (fun (q99 : ShelfModel.Sample → StationField) (q100 : Rep q98 q5 q99) => have q107 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ q99
        (@Transfer.Prog.models_empty q98) q100 :); have q127 := (fun (q101 : ShelfModel.Sample → Type) (q102 : Rep q98 q17 q101) => have q125 := (fun (q103 : ShelfModel.Sample → ℕ) (q104 : Rep q98 q16.n q103) => have q123 := (fun
        (q105 : ShelfModel.Sample → Nat.Primes) (q106 : Rep q98 p q105) => have q108 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ p _ q105 q107 q106 :); have q109 := (Transfer.Prog.rep_readType _ (fun ρ =>
        FinEmb ρ.1.2.K ρ.2) _ _ q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (NF.fin q5 p) _ (fun i => FinEmb (q99 i).K (q105 i)) (@Transfer.Prog.models_empty q98) q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q31 _ (fun i => ℝ) q110 (@Transfer.tr_std q98 Type ℝ) :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q111 :); have q122 := (fun
        (q113 : Reidx q98) (q114 : (i : ShelfModel.Sample) → FinEmb (q99 (q113.run i)).K (q105 (q113.run i)) → ℝ) (q115 : Rep q113.stage (req z X Y) q114) => have q116 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q99 (q113.run i)) (@Transfer.Prog.models_empty q113.stage) (Rep.reidx q100 q113) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q105 (q113.run i)) q116 (Rep.reidx q106 q113) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.2.K ρ.2 → ℝ) (costs z p) _ (req z X Y) _ q114 q117 q115 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16.L _ (fun i => q101 (q113.run i)) q118
        (Rep.reidx q102 q113) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q103 (q113.run i)) q119 (Rep.reidx q104 q113) :); have q121 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
        (∑ v, wt ρ.1.1.1.1.2.K * ρ.1.1.2 v) / (Nat.cast (Module.finrank ℚ ρ.1.1.1.1.2.K) * Nat.cast (Nat.card ρ.1.2) * Nat.cast ρ.2 * Nat.cast ρ.2)) _ q31 _ q120 (@Transfer.tr_std q113.stage Type ℝ) :);
        (Transfer.doneBase q113.stage _ q121 :) :); (Transfer.discharge _ _ (costs z p) _ _ q112 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 Type Nat.Primes) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q98 Type ℕ) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) Type) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q98 (Type 1) StationField) q129 :)
      have q201 := fun (q135 : ShelfModel.Stage) => have q199 := (fun (q136 : ShelfModel.Sample → StationField) (q137 : Rep q135 q5 q136) => have q142 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q136
        (@Transfer.Prog.models_empty q135) q137 :); have q197 := (fun (q138 : ShelfModel.Sample → ℕ) (q139 : Rep q135 q16.n q138) => have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ q138 q142 q139 :);
        have q195 := (fun (q140 : ShelfModel.Sample → ℝ) (q141 : Rep q135 q16.bar q140) => have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ q140 q143 q141 :); have q145 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q144 :); have q194 := (fun (q146 : Reidx q135) (q147 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q136 (q146.run i)) p (q138 (q146.run i)) (q140 (q146.run i)))
        (q148 : Rep q146.stage q58 q147) => have q153 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q136 (q146.run i)) (@Transfer.Prog.models_empty q146.stage) (Rep.reidx q137 q146) :); have q192 := (fun
        (q149 : ShelfModel.Sample → Nat.Primes) (q150 : Rep q146.stage p q149) => have q154 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q149 q153 q150 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q16.n _ (fun i => q138 (q146.run i)) q154 (Rep.reidx q139 q146) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q140 (q146.run i)) q155 (Rep.reidx q141 q146) :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ q147 q156 q148 :); have q190 := (fun (q151 : ShelfModel.Sample → Type) (q152 : Rep q146.stage I q151) =>
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ q151 q157 q152 :); have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q158 :); have q189 := (fun (q160 : Reidx q146.stage)
        (q161 : (i : ShelfModel.Sample) → Atlas.Land (q147 (q160.run i) (q149 (q160.run i))) (q151 (q160.run i))) (q162 : Rep q160.stage X q161) => have q163 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q136
        (q146.run (q160.run i))) (@Transfer.Prog.models_empty q160.stage) (Rep.reidx (Rep.reidx q137 q146) q160) :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q149 (q160.run i)) q163
        (Rep.reidx q150 q160) :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q138 (q146.run (q160.run i))) q164 (Rep.reidx (Rep.reidx q139 q146) q160) :); have q166 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q140 (q146.run (q160.run i))) q165 (Rep.reidx (Rep.reidx q141 q146) q160) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _
        (fun i => q147 (q160.run i)) q166 (@Rep.reidx _ q57 _ q58 q147 q148 q160) :); have q168 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q151 (q160.run i)) q167 (Rep.reidx q152 q160) :);
        have q169 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q168 :); have q188 := (fun (q170 : Reidx q160.stage) (q171 : (i : ShelfModel.Sample) → Atlas.Land (q147 (q160.run (q170.run i)) (q149
        (q160.run (q170.run i)))) (q151 (q160.run (q170.run i)))) (q172 : Rep q170.stage Y q171) => have q173 := (Rep.reidx (Rep.reidx (Rep.reidx q139 q146) q160) q170 :); have q174 := (Rep.reidx (Rep.reidx
        (Rep.reidx q137 q146) q160) q170 :); have q175 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q136 (q146.run (q160.run (q170.run i)))) (@Transfer.Prog.models_empty q170.stage) q174 :);
        have q176 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q149 (q160.run (q170.run i))) q175 (Rep.reidx (Rep.reidx q150 q160) q170) :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q16.n _ (fun i => q138 (q146.run (q160.run (q170.run i)))) q176 q173 :); have q178 := (Rep.reidx (Rep.reidx (Rep.reidx q141 q146) q160) q170 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _
        (fun i => q140 (q146.run (q160.run (q170.run i)))) q177 q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q151 (q160.run (q170.run i))) q179 (Rep.reidx (Rep.reidx q152 q160) q170) :);
        have q181 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2) q57 _ q58 _ (fun i => q147 (q160.run (q170.run i))) q180 (@Rep.reidx _ q57 _ q58 _
        (@Rep.reidx _ q57 _ q58 q147 q148 q160) q170) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) q86 _ X _ (fun i => q161 (q170.run i)) q181 (@Rep.reidx _ q86 _ X q161 q162 q170) :);
        have q183 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) q86 _ Y _ q171 q182 q172 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ (NF.fin q5 p) _ (fun i => FinEmb (q136
        (q146.run (q160.run (q170.run i)))).K (q149 (q160.run (q170.run i)))) (@Transfer.Prog.models_empty q170.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ (@Transfer.Prog.models_empty q170.stage) q174) (Rep.reidx (Rep.reidx q150 q160) q170))) :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q31 _ (fun i => ℝ) q184
        (@Transfer.tr_std q170.stage Type ℝ) :); have q186 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q185 :); have q187 := (@Transfer.Prog.fits q170.stage
        ((ρ : (ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2)) × Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) (fun ρ => FinEmb ρ.1.1.1.1.1.1.1.2.K ρ.1.1.1.1.1.1.2 → ℝ) (fun ρ => Atlas.fee (ρ.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2)) × Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) q86 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) × ((p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2)) (fun ρ => Atlas.Land
        (ρ.2 ρ.1.1.1.1.2) ρ.1.2) q86 (Transfer.Prog.push ((_ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × Type) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2) q57 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => Type) q15 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q31 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) I) q58) X) Y) (costs z p) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q136 (q146.run (q160.run (q170.run i)))⟩, q149 (q160.run (q170.run i))⟩, q138 (q146.run (q160.run
        (q170.run i)))⟩, q140 (q146.run (q160.run (q170.run i)))⟩, q151 (q160.run (q170.run i))⟩, q147 (q160.run (q170.run i))⟩, q161 (q170.run i)⟩, q171 i⟩) q183 q186 :); (Transfer.doneBase q170.stage _ q187 :) :);
        (Transfer.discharge _ _ q86 _ _ q169 q188 :) :); (Transfer.discharge _ _ q86 _ _ q159 q189 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q146.stage (Type 1) Type) q190 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q146.stage Type Nat.Primes) q192 :) :); (Transfer.discharge _ _ q57 _ _ q145 q194 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q135 Type ℝ) q195 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q135 Type ℕ) q197 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q135 (Type 1) StationField) q199 :)
      let q216 := chip z p
      let q217 := opackOn (HFinset.pred (HMeasure.supp (cloud z p))) (density z X Y)
      let q247 : (Hy ℝ) := hnatCast q16.n
      let q248 := hcard q17
      let q249 : (Hy ℝ) := hnatCast q248
      let q250 := NF.dg q5 * q249
      have q251 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q249
      have q267 := @density._proof_1 qi1 z p I X Y
      have q268 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv
      have q321 := fun (q1 : ShelfModel.Stage) => have q319 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q317 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), q2 (q6.run i) = q2 (q6.run i)) =>
        have q315 := (fun (q8 : Reidx q6.stage) (q9 : (i : ShelfModel.Sample) → Kit (q2 (q6.run (q8.run i))).K) (q10 : Rep q8.stage z.kit q9) => have q313 := (fun (q11 : Reidx q8.stage) (q12 : ∀ (i : ShelfModel.Sample), q9 (q11.run i) = q9
        (q11.run i)) => have q311 := (fun (q13 : ShelfModel.Sample → Type) (q14 : Rep q11.stage q17 q13) => have q309 := (fun (q18 : Reidx q11.stage) (q19 : ∀ (i : ShelfModel.Sample), q13 (q18.run i) = q13 (q18.run i)) =>
        have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q8) q11) q18 :); have q307 := (fun (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q18.stage q16.n q20) => have q305 := (fun (q22 : Reidx q18.stage)
        (q23 : ∀ (i : ShelfModel.Sample), q20 (q22.run i) = q20 (q22.run i)) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℕ 0) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run i)) q24 (Rep.reidx q21 q22) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q303 := (fun
        (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < q20 (q22.run (q27.run i))) => have q40 := (Rep.reidx (Rep.reidx (Rep.reidx q14 q18) q22) q27 :); have q301 := (fun (q29 : ShelfModel.Sample → ℝ)
        (q30 : Rep q27.stage q16.bar q29) => have q299 := (fun (q32 : Reidx q27.stage) (q33 : ∀ (i : ShelfModel.Sample), q29 (q32.run i) = q29 (q32.run i)) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q34 q22) q27) q32 :);
        have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ q5 _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run i)))))))) (@Transfer.Prog.models_empty q32.stage) q35 :);
        have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q36 :); have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q21 q22) q27) q32 :); have q297 := (fun (q38 : Reidx q32.stage)
        (q39 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run i))))))))).K) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q17 _ (fun i => q13
        (q18.run (q22.run (q27.run (q32.run (q38.run i)))))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q40 q32) q38) :); have q42 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q41 :); have q295 := (fun
        (q43 : Reidx q38.stage) (q44 : ∀ (i : ShelfModel.Sample), Finite (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run i)))))))) => have q51 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q32) q38) q43 :); have q293 := (fun
        (q45 : Reidx q43.stage) (q46 : ∀ (i : ShelfModel.Sample), Nonempty (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run i))))))))) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run i))))))))))) (@Transfer.Prog.models_empty q45.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q35 q38) q43) q45) :); have q49 := (Rep.reidx (Rep.reidx (Rep.reidx q48 q38) q43) q45 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run
        (q38.run (q43.run (q45.run i))))))) q47 q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run i))))) q50 (Rep.reidx q51 q45) :);
        have q53 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q52 :); have q292 := (fun (q54 : Reidx q45.stage) (q55 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q6.run (q8.run
        (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run i)))))))))))) p (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run i)))))))) (q29 (q32.run (q38.run (q43.run (q45.run
        (q54.run i))))))) (q56 : Rep q54.stage q58 q55) => have q63 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q35 q38) q43) q45) q54 :); have q290 := (fun (q59 : Reidx q54.stage)
        (q60 : ∀ (i : ShelfModel.Sample), q55 (q59.run i) = q55 (q59.run i)) => have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run
        (q43.run (q45.run (q54.run (q59.run i))))))))))))) (@Transfer.Prog.models_empty q59.stage) (Rep.reidx q63 q59) :); have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run
        (q38.run (q43.run (q45.run (q54.run (q59.run i))))))))) q64 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q49 q54) q59) :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run i))))))) q65 (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _ (Rep.reidx q51 q45) q54) q59) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _
        (fun i => q55 (q59.run i)) q66 (@Rep.reidx _ q57 _ q58 q55 q56 q59) :); have q211 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (Rep.reidx q40 q32) q38) q43) q45) q54) q59 :);
        have q288 := (fun (q61 : ShelfModel.Sample → Nat.Primes) (q62 : Rep q59.stage p q61) => have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q61 q67 q62 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _
        (@atlas._proof_1 qi1 z p) _ q68 :); have q70 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q69 q69 :); have q287 := (fun (q71 : Reidx q59.stage) (q72 : ∀ (i : ShelfModel.Sample), q55 (q59.run (q71.run i)) (q61
        (q71.run i)) = q55 (q59.run (q71.run i)) (q61 (q71.run i))) => have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run (q71.run i)))))))))))))) (@Transfer.Prog.models_empty q71.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q61 (q71.run i)) q75 (Rep.reidx q62 q71) :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q49 q54) q59) q71 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run
        (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run i)))))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run i)))))))) q78 (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _ (Rep.reidx q51 q45) q54) q59) q71) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q55 (q59.run (q71.run i))) q79 (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 q55 q56 q59) q71) :); have q285 := (fun (q73 : ShelfModel.Sample → Type)
        (q74 : Rep q71.stage I q73) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ q73 q80 q74 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q81 :); have q284 := (fun
        (q83 : Reidx q71.stage) (q84 : (i : ShelfModel.Sample) → Atlas.Land (q55 (q59.run (q71.run (q83.run i))) (q61 (q71.run (q83.run i)))) (q73 (q83.run i))) (q85 : Rep q83.stage X q84) => have q87 := (Transfer.Prog.models_push _
        (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run i))))))))))))))) (@Transfer.Prog.models_empty q83.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) q83) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q61 (q71.run (q83.run i))) q87 (Rep.reidx
        (Rep.reidx q62 q71) q83) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run i))))))))))) q88
        (@Rep.reidx _ _ _ _ _ q77 q83) :); have q90 := (Rep.reidx (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _ (@Rep.reidx _ q31 _ _ _ (Rep.reidx q51 q45) q54) q59) q71) q83 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run i))))))))) q89 q90 :); have q92 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q55 (q59.run (q71.run (q83.run i)))) q91 (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 q55 q56 q59) q71) q83) :);
        have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q73 (q83.run i)) q92 (Rep.reidx q74 q83) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q93 :);
        have q283 := (fun (q95 : Reidx q83.stage) (q96 : (i : ShelfModel.Sample) → Atlas.Land (q55 (q59.run (q71.run (q83.run (q95.run i)))) (q61 (q71.run (q83.run (q95.run i))))) (q73 (q83.run (q95.run i)))) (q97 : Rep q95.stage Y q96) =>
        have q132 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run
        (q95.run i)))))))))))))))) (@Transfer.Prog.models_empty q95.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) q83) q95) :); have q133 := (Rep.reidx (Rep.reidx
        (Rep.reidx q62 q71) q83) q95 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q61 (q71.run (q83.run (q95.run i)))) q132 q133 :); have q202 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))) q134 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q77 q83) q95) :);
        have q203 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))) q202 (Rep.reidx q90 q95) :);
        have q204 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q73 (q83.run (q95.run i))) q203 (Rep.reidx (Rep.reidx q74 q83) q95) :); have q205 := (Rep.reidx (@Rep.reidx _ q57 _ q58 _ (@Rep.reidx _ q57 _ q58 _
        (@Rep.reidx _ q57 _ q58 q55 q56 q59) q71) q83) q95 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.1.2 p ρ.1.1.2 ρ.1.2) q57 _ q58 _ (fun i => q55 (q59.run (q71.run (q83.run
        (q95.run i))))) q204 q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.2 ρ.1.1.1.1.2) ρ.1.2) q86 _ X _ (fun i => q84 (q95.run i)) q206 (@Rep.reidx _ q86 _ X q84 q85 q95) :);
        have q208 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.1.2) ρ.1.1.2) q86 _ Y _ q96 q207 q97 :); have q209 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q201) _ q208 :);
        have q210 := (@Transfer.Prog.models_push q95.stage ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => FinEmb ρ.1.2.K ρ.2 → ℝ) (costs z p) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
        (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q4 Transfer.Prog.empty q5) p) (req z X Y) (fun i => ⟨⟨PUnit.unit, q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run
        (q71.run (q83.run (q95.run i)))))))))))))))⟩, q61 (q71.run (q83.run (q95.run i)))⟩) (fun i => Atlas.fee (q55 (q59.run (q71.run (q83.run (q95.run i)))) (q61 (q71.run (q83.run (q95.run i))))) (q84 (q95.run i)) (q96 i)) q134 q209 :);
        have q212 := (Rep.reidx (Rep.reidx (Rep.reidx q211 q71) q83) q95 :); have q213 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q16.L _ (fun i => q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run
        (q59.run (q71.run (q83.run (q95.run i))))))))))))) q210 q212 :); have q214 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run
        (q71.run (q83.run (q95.run i)))))))))))) q213 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q77 q83) q95) :); have q215 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q131) _ q214 :);
        have q218 := (Transfer.Prog.rep_read _ _ _ _ _ (@cloud._proof_1 qi1 z p) _ (@Transfer.Prog.models_push _ _ _ q57 _ q58 _ _ q203 q205) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ q216 _ (fun i => Atlas.Chip
        (q55 (q59.run (q71.run (q83.run (q95.run i)))) (q61 (q71.run (q83.run (q95.run i)))))) (@Transfer.Prog.models_empty q95.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q57 _ q58 _ _ q203 q205)) :);
        have q220 := (@Transfer.Prog.models_push q95.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q216) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q15 Transfer.Prog.empty q216) (cloud z p) (fun i =>
        ⟨PUnit.unit, Atlas.Chip (q55 (q59.run (q71.run (q83.run (q95.run i)))) (q61 (q71.run (q83.run (q95.run i)))))⟩) (fun i => Atlas.measure (q55 (q59.run (q71.run (q83.run (q95.run i)))) (q61 (q71.run (q83.run
        (q95.run i)))))) q219 q218 :); have q269 : (∀ (q221 : Obj.El q216) (q222 : Reidx q95.stage) (q223 : (i : ShelfModel.Sample) → Atlas.Chip (k₀ := q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run
                                         (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))))) (p := q61 (q71.run (q83.run (q95.run (q222.run i))))) (q55 (q59.run (q71.run (q83.run (q95.run (q222.run i))))) (q61
                                         (q71.run (q83.run (q95.run (q222.run i))))))), Rep q222.stage (α := fun (i : ShelfModel.Sample) => Atlas.Chip (k₀ := q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run
                                         (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))))) (p := q61 (q71.run (q83.run (q95.run (q222.run i))))) (q55 (q59.run (q71.run (q83.run (q95.run (q222.run i))))) (q61
                                         (q71.run (q83.run (q95.run (q222.run i))))))) q221 q223 → Rep q222.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun
                                         (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HDiv.hDiv (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) q31
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) q31 Transfer.Prog.empty (Transfer.Prog.read
                                         ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun
                                         (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => ℝ) (fun
                                         (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => Atlas.len
                                         (k₀ := ρ.1.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.2) (A := ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) (I := ρ.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                         ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun
                                         (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) => Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q216 (Transfer.Prog.push
                                         ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun
                                         (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) => Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q86 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                         (fun (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) => Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q86 (Transfer.Prog.push
                                         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun
                                         (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) => Type) q15 (Transfer.Prog.push
                                         ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) =>
                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun
                                         (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) => ℝ) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun
                                         (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => Nat.Primes) hPrimes
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) q58) I) X) Y) q221) q31 (q267 q221) / Cell.freq q221)) (area z)) q31 (q268
                                         (Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
                                         (k₀ := ρ.1.1.1.1.1.2) (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun
                                         (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => ℝ) (fun
                                         (ρ : (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) => Atlas.len
                                         (k₀ := ρ.1.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.1.2) (b := ρ.1.1.1.1.1.2) (A := ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) (I := ρ.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
                                         ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun
                                         (ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) => Atlas.Chip (k₀ := ρ.1.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.1.2) (n := ρ.1.1.1.1.1.2) (b := ρ.1.1.1.1.2) (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q216 (Transfer.Prog.push
                                         ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun
                                         (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) => Atlas.Land (k₀ := ρ.1.1.1.1.1.1.2) (p := ρ.1.1.1.1.1.2) (n := ρ.1.1.1.1.2) (b := ρ.1.1.1.2)
                                         (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q86 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
                                         (fun (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) => Atlas.Land (k₀ := ρ.1.1.1.1.1.2)
                                         (p := ρ.1.1.1.1.2) (n := ρ.1.1.1.2) (b := ρ.1.1.2) (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q86 (Transfer.Prog.push
                                         ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun
                                         (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) => Type) q15 (Transfer.Prog.push
                                         ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) =>
                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun
                                         (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) => ℝ) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun
                                         (ρ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun (ρ : (_ : PUnit.{1}) × StationField) => Nat.Primes) hPrimes
                                         (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) q58) I) X) Y) q221) q31 (q267 q221) / Cell.freq q221) (area z))) fun
                                         (i : ShelfModel.Sample) => HDiv.hDiv (α := ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () (Atlas.len (q84 (q95.run (q222.run i))) (q96 (q222.run i))
                                         (q223 i) / (Atlas.Chip.cell (q223 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run
                                         (q71.run (q83.run (q95.run (q222.run i))))))))))))))))).K)) (Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
                                         (q222.run i)))))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))) * Nat.cast (q20 (q22.run
                                         (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))).1.2 (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun
                                         (ρ : Unit) => ℝ) () (Atlas.len (q84 (q95.run (q222.run i))) (q96 (q222.run i)) (q223 i) / (Atlas.Chip.cell (q223 i)).b)) (HMul.hMul (α := ℝ) (Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run
                                         (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))))).K)) (Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run
                                         (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i)))))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run
                                         (q71.run (q83.run (q95.run (q222.run i))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
                                         (q222.run i))))))))))))))).2) := (fun (q221 : Obj.El q216) (q222 : Reidx q95.stage) (q223 : (i : ShelfModel.Sample) → Atlas.Chip (q55 (q59.run (q71.run (q83.run (q95.run (q222.run i))))) (q61
        (q71.run (q83.run (q95.run (q222.run i))))))) (q224 : Rep q222.stage q221 q223) => have q225 := (@density._proof_1 qi1 z p I X Y q221 :); let q226 := (Transfer.Prog.read
        ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q216 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q86 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q86 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q15 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q31
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) q16.n) q16.bar) q58) I) X) Y) q221) q31 q225 :); let q227 := (q226 / Cell.freq q221 :); have q228 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q227 (area z) :);
        have q229 := (@instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q226 (Cell.freq q221) :); have q230 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q63 q59) q71) q83) q95) q222 :);
        have q231 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
        (q222.run i))))))))))))))))) (@Transfer.Prog.models_empty q222.stage) q230 :); have q232 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q61 (q71.run (q83.run (q95.run (q222.run i))))) q231
        (Rep.reidx q133 q222) :); have q233 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
        (q222.run i))))))))))))) q232 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q77 q83) q95) q222) :); have q234 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q16.bar _ (fun i => q29 (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))) q233 (@Rep.reidx _ q31 _ _ _ (Rep.reidx q90 q95) q222) :); have q235 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q57 _ q58 _ (fun i => q55 (q59.run (q71.run (q83.run (q95.run (q222.run i)))))) q234 (@Rep.reidx _ q57 _ q58 _ q205 q222) :); have q236 := (Rep.reidx (Rep.reidx
        (Rep.reidx q74 q83) q95) q222 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Type) q15 _ I _ (fun i => q73 (q83.run (q95.run (q222.run i)))) q235 q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q86 _ X _ (fun i => q84 (q95.run (q222.run i))) q237 (@Rep.reidx _ q86 _ X _ (@Rep.reidx _ q86 _ X q84 q85 q95) q222) :); have q239 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q86 _ Y _ (fun i => q96 (q222.run i)) q238 (@Rep.reidx _ q86 _ Y q96 q97 q222) :); have q240 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q216 _ q221 _ q223 q239 q224 :); have q241 := (@Transfer.Prog.models_empty q222.stage :); have q242 := (Transfer.Prog.rep_read _ _ _ _ _ q225 _ q240 :); have q243 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q31 _ q226 _ (fun i => Atlas.len (q84 (q95.run (q222.run i))) (q96 (q222.run i)) (q223 i)) q241 q242 :); have q244 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p q221) _
        (@Transfer.Prog.models_push _ _ _ q216 _ q221 _ q223 q235 q224) :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (Cell.freq q221) _ (fun i => (Atlas.Chip.cell (q223 i)).b) q243 q244 :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q227 _ (fun i => Atlas.len (q84 (q95.run (q222.run i))) (q96 (q222.run i)) (q223 i) / (Atlas.Chip.cell (q223 i)).b) (@Transfer.Prog.models_empty q222.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q229 _ q245) :); have q252 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q241 q230) :); have q253 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q31 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
        (q222.run i))))))))))))))))).K)) q241 q252 :); have q254 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q17) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q15 _ q17 _ _ q241 (@Rep.reidx _ q15 _ _ _ q212 q222)) :);
        have q255 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q248 _ (fun i => Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
        (q222.run i))))))))))))))) q241 q254 :); have q256 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q248) _ q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q249 _ (fun i => Nat.cast
        (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i)))))))))))))))) q253 q256 :); have q258 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q250 _
        (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))))).K) * Nat.cast (Nat.card (q13
        (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i)))))))))))))))) q241 (Transfer.Prog.rep_read _ _ _ _ _ q251 _ q257) :);
        have q259 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q16.n _ (fun i => q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))) q241
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q77 q83) q95) q222) :); have q260 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q16.n) _ q259 :);
        have q261 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q247 _ (fun i => Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i)))))))))))))) q258 q260 :);
        have q262 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q250 q247) _ q261 :); have q263 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run
        (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run
        (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
        (q222.run i)))))))))))))) q241 q262 :); have q264 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ q247 _ (fun i => Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run
        (q222.run i)))))))))))))) q263 q260 :); have q265 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q247) _ q264 :); have q266 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q31 _ (area z) _ (fun i =>
        Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run
        (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i))))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run
        (q95.run (q222.run i))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run (q222.run i)))))))))))))) q246 q265 :);
        (Transfer.Prog.rep_read _ _ _ _ _ q228 _ q266 :) :); have q270 := (opackOn_rep q216 _ (density z X Y) _ _ (fun i x => Atlas.len (q84 (q95.run i)) (q96 i) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run
        (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run
        (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run
        (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))))) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q57 _ q58 _ _ q203 q205)) (@Transfer.tr_std q95.stage Type ℝ) q269
        (HFinset.pred (HMeasure.supp (cloud z p))) :); have q271 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q216 q31) _ q217 _ (fun i x => Atlas.len (q84 (q95.run i)) (q96 i) x / (Atlas.Chip.cell x).b / (Nat.cast
        (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run
        (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run
        (q95.run i)))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run i)))))))))))))) q220 q270 :); have q272 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HMeasure.eval._proof_1 q216 (cloud z p) q217) _ q271 :); have q273 := (Transfer.tr_eq _ _ (tab z (req z X Y)) (vol z X Y) _ _ q215 q272 :);
        have q281 : (∀ (q274 : ShelfModel.Sample), let a₀ := q55 (q59.run (q71.run (q83.run (q95.run q274)))) (q61 (q71.run (q83.run (q95.run q274)))); let this := q39 (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run
          (q95.run q274))))))); let this := q44 (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274)))))); let this := Fintype.ofFinite (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run
          (q83.run (q95.run q274))))))))))))); let this := q46 (q54.run (q59.run (q71.run (q83.run (q95.run q274))))); (∑ v, wt (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run
          (q71.run (q83.run (q95.run q274)))))))))))))))).K * Atlas.fee (q55 (q59.run (q71.run (q83.run (q95.run q274)))) (q61 (q71.run (q83.run (q95.run q274))))) (q84 (q95.run q274)) (q96 q274) v) / (Nat.cast (Module.finrank ℚ (q2 (q6.run
          (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run
          (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274)))))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274)))))))))))) * Nat.cast (q20 (q22.run
          (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274))))))))))))) = (Atlas.measure (q55 (q59.run (q71.run (q83.run (q95.run q274)))) (q61 (q71.run (q83.run (q95.run q274)))))).eval
          fun x => Atlas.len (q84 (q95.run q274)) (q96 q274) x / (Atlas.Chip.cell x).b / (Nat.cast (Module.finrank ℚ (q2 (q6.run (q8.run (q11.run (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run
          (q83.run (q95.run q274)))))))))))))))).K) * Nat.cast (Nat.card (q13 (q18.run (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274)))))))))))))) * Nat.cast (q20 (q22.run (q27.run
          (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run (q95.run q274)))))))))))) * Nat.cast (q20 (q22.run (q27.run (q32.run (q38.run (q43.run (q45.run (q54.run (q59.run (q71.run (q83.run
          (q95.run q274)))))))))))))) := (fun (q274 : ShelfModel.Sample) => let q275 := (q71.run (q83.run (q95.run q274)) :); let q276 := (q54.run (q59.run q275) :); let q277 := (q45.run q276 :); let q278 := (q43.run q277 :);
        let q279 := (q32.run (q38.run q278) :); (@q0 _ (q9 (q11.run (q18.run (q22.run (q27.run q279))))) _ _ (q28 q279) (q29 q279) (q39 q278) (q44 q277) (q46 q276) (q55 (q59.run q275)) (q61 q275) (q73 (q83.run (q95.run q274))) (q84
        (q95.run q274)) (q96 q274) :) :); (Transfer.doneBase q95.stage _ (Transfer.finish _ _ q273 q281) :) :); (Transfer.discharge _ _ q86 _ _ q94 q283 :) :); (Transfer.discharge _ _ q86 _ _ q82 q284 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q71.stage (Type 1) Type) q285 :) :); (Transfer.dischargeProof _ _ _ rfl _ q70 q287 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q59.stage Type Nat.Primes) q288 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q57 _ q58 q58 q55 q55 q56 q56) q290 :) :); (Transfer.discharge _ _ q57 _ _ q53 q292 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.nonempty q16) _ (@Transfer.tr_nonempty _ q17 _ (@Rep.reidx _ q15 _ _ _ (Rep.reidx (Rep.reidx q40 q32) q38) q43)) q293 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q16) _
        (Transfer.tr_fact (IsHFinite q17) _ q42) q295 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q37 q297 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q30 q30) q299 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℝ) q301 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos q16) _ q26 q303 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q21 q21) q305 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18.stage Type ℕ) q307 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q14 q14) q309 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q11.stage (Type 1) Type) q311 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q9 q9 q10 q10) q313 :) :); (Transfer.discharge _ _ (NF.kits q5) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q6))) q315 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q317 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q319 :)
      exact Transfer.doneClose _ _ q321); clear p I total_req X Y; intro fld kit L n hn bar _ _ _ maps p I X Y a₀ _ _ _ _)
  rw [Atlas.measure_eval, Finset.sum_div]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Atlas.fee,mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← mul_div_assoc, mul_comm (a₀.g.cell i).b, mul_assoc _ (a₀.g.cell i).b,
    mul_div_cancel₀ _ (a₀.g.cell i).pos'.ne']

end

variable {z} {K L M N : z.soil p}
variable {c : z.Cell p}

variable {r s t : z.Pen p}

-- Notation: product, action.
instance : One (z.Pen p) := ⟨.id⟩
instance : Mul (z.Pen p) := ⟨Rod.comp⟩

namespace Rod

lemma ext (h : ∀ (c : z.Cell p) (x : z.yarn c), r.hit x = s.hit x) : r = s := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
     (capture_4 : Type) {r s : Atlas.Rod (capture_3 p) capture_4 capture_4}, (∀ (c : Atlas.Chip (capture_3 p)) (x : Atlas.Chip.Vec c capture_4), Atlas.Rod.hit r x = Atlas.Rod.hit s x) → r = s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      let q20 := z.L
      let q32 := rods z p q20 q20
      have q111 := fun (q1 : ShelfModel.Stage) => have q109 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q107 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q105 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q103 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q102 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q21 (Rep.reidx q5 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q22 (Rep.reidx q7 q14) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q23 (Rep.reidx q9 q14) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q24 q16 :); have q100 := (fun (q18 : ShelfModel.Sample → Type) (q19 : Rep q14.stage q20 q18) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ q18 q25 q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ q18 q26 q19 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q27 :); have q99 := (fun (q29 : Reidx q14.stage) (q30 : (i : ShelfModel.Sample) → Atlas.Rod (q15 (q29.run i) (q4 (q14.run (q29.run i)))) (q18 (q29.run i)) (q18 (q29.run i)))
        (q31 : Rep q29.stage r q30) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
        (Rep.reidx q3 q14) q29) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q29.run i))) q33 (Rep.reidx (Rep.reidx q5 q14) q29) :); have q35 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q29.run i))) q34 (Rep.reidx (Rep.reidx q7 q14) q29) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q29.run i))) q35
        (Rep.reidx (Rep.reidx q9 q14) q29) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q29.run i)) q36 (@Rep.reidx _ q17 _ _ q15 q16 q29) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q29.run i)) q37 (Rep.reidx q19 q29) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q29.run i)) q38 (Rep.reidx q19 q29) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q39 :); have q98 := (fun
        (q41 : Reidx q29.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Rod (q15 (q29.run (q41.run i)) (q4 (q14.run (q29.run (q41.run i))))) (q18 (q29.run (q41.run i))) (q18 (q29.run (q41.run i)))) (q43 : Rep q41.stage s q42) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q29.run (q41.run i)))) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q14) q29) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q29.run (q41.run i)))) q44 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q29) q41) :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q29.run (q41.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q29) q41) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q29.run (q41.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q29) q41) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _
        (maps z) _ (fun i => q15 (q29.run (q41.run i))) q47 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q29) q41) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q48 :); have q90 := (fun
        (q50 : Cell z p) (q51 : Reidx q41.stage) (q52 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q29.run (q41.run (q51.run i))) (q4 (q14.run (q29.run (q41.run (q51.run i))))))) (q53 : Rep q51.stage q50 q52) => have q54 := (Rep.reidx
        (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q29) q41) q51 :); have q55 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q29) q41) q51 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q29) q41) q51 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q29.run (q41.run (q51.run i))))) (@Transfer.Prog.models_empty q51.stage) q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q29.run (q41.run (q51.run i))))) q57 q55 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
        (q14.run (q29.run (q41.run (q51.run i))))) q58 q54 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q29) q41) q51 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run
        (q29.run (q41.run (q51.run i))))) q59 q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q29.run (q41.run (q51.run i)))) q61
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q29) q41) q51) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ q50 _ q52 q62 q53 :);
        have q64 := (Rep.reidx (Rep.reidx (Rep.reidx q19 q29) q41) q51 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q29.run (q41.run (q51.run i)))) q63 q64 :);
        have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q65 :); have q88 := (fun (q67 : Obj.El (yarn z q50)) (q68 : Reidx q51.stage) (q69 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q52 (q68.run i)) (q18
        (q29.run (q41.run (q51.run (q68.run i)))))) (q70 : Rep q68.stage q67 q69) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q29.run (q41.run (q51.run
        (q68.run i)))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ _ _ _ _ q56 q68) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q29.run (q41.run (q51.run
        (q68.run i)))))) q71 (Rep.reidx q55 q68) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q29.run (q41.run (q51.run (q68.run i)))))) q72 (Rep.reidx q54 q68) :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q29.run (q41.run (q51.run (q68.run i)))))) q73 (@Rep.reidx _ _ _ _ _ q60 q68) :); have q75 := (Rep.reidx (@Rep.reidx _ q17 _ _ _
        (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q29) q41) q51) q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q29.run (q41.run
        (q51.run (q68.run i))))) q74 q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q29.run (q41.run (q51.run (q68.run i))))) q76 (Rep.reidx q64 q68) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q20 _ (fun i => q18 (q29.run (q41.run (q51.run (q68.run i))))) q77 (Rep.reidx q64 q68) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q32 _ r _ (fun i => q30 (q41.run (q51.run (q68.run i)))) q78 (@Rep.reidx _ q32 _ r _ (@Rep.reidx _ q32 _ r _ (@Rep.reidx _ q32 _ r q30 q31 q41) q51) q68) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ q50 _ (fun i => q52 (q68.run i)) q79 (@Rep.reidx _ _ _ q50 q52 q53 q68) :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec z q50 q20) _ q67 _ q69 q80 q70 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@hit._proof_1 qi1 z p q20 q20 q50 r q67) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q32 _ s _ (fun i => q42 (q51.run (q68.run i))) q78 (@Rep.reidx _ q32 _ s _ (@Rep.reidx _ q32 _ s q42 q43 q51) q68) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ q50 _ (fun i => q52 (q68.run i)) q83 (Rep.reidx q53 q68) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec z q50 q20) _ q67 _ q69 q84 q70 :);
        have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@hit._proof_1 qi1 z p q20 q20 q50 s q67) _ q85 :); (Transfer.tr_eq _ _ (hit r q67) (hit s q67) _ _ q82 q86 :) :); (@Transfer.tr_all q51.stage (yarn z q50) (fun i => Atlas.Chip.Vec
        (q52 i) (q18 (q29.run (q41.run (q51.run i))))) (fun x => hit r x = hit s x) (fun i x => Atlas.Rod.hit (q30 (q41.run (q51.run i))) x = Atlas.Rod.hit (q42 (q51.run i)) x) q66 q88 :) :); have q91 := (Transfer.tr_all (chip z p) _
        (fun c => ∀ (x : Obj.El (yarn z c)), hit r x = hit s x) (fun i c => ∀ (x : Atlas.Chip.Vec c (q18 (q29.run (q41.run i)))), Atlas.Rod.hit (q30 (q41.run i)) x = Atlas.Rod.hit (q42 i) x) q49 q90 :); have q97 := (fun
        (q92 : Reidx q41.stage) (q93 : ∀ (i : ShelfModel.Sample) (c : Atlas.Chip (q15 (q29.run (q41.run (q92.run i))) (q4 (q14.run (q29.run (q41.run (q92.run i))))))) (x : Atlas.Chip.Vec c (q18 (q29.run (q41.run
        (q92.run i))))), Atlas.Rod.hit (q30 (q41.run (q92.run i))) x = Atlas.Rod.hit (q42 (q92.run i)) x) => have q95 := (fun (q94 : ShelfModel.Sample) => q0 _ _ _ _ _ (q93 q94) :); have q96 := (Transfer.finish _ _
        (@Transfer.tr_eq _ q32 _ r s _ _ (@Rep.reidx _ q32 _ r _ (@Rep.reidx _ q32 _ r q30 q31 q41) q92) (@Rep.reidx _ q32 _ s q42 q43 q92)) q95 :); (Transfer.doneBase q92.stage _ q96 :) :); (Transfer.dischargeProof _ _ _ h _ q91 q97 :) :);
        (Transfer.discharge _ _ q32 _ _ q40 q98 :) :); (Transfer.discharge _ _ q32 _ _ q28 q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage (Type 1) Type) q100 :) :); (Transfer.discharge _ _ q17 _ _ q13 q102 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q109 :)
      exact Transfer.doneClose _ _ q111); clear p r s ext h; intro capture p capture capture capture capture r s h); funext c; exact LinearMap.ext (h c)

@[simp] lemma one_hit (x : z.yarn c) : (1 : z.Pen p).hit x = x := id_hit ..
@[simp] lemma mul_hit (r s : z.Pen p) (x : z.yarn c) : (r*s).hit x = r.hit (s.hit x) := comp_hit ..

instance : Monoid (z.Pen p) where
  one_mul _ := ext (by simp)
  mul_one _ := ext (by simp)
  mul_assoc _ _ _ := ext (by simp)


lemma sends_one : (1 : z.Pen p).Sends K L ↔ K ≤ L := by simp [Sends,Land.le_iff]

lemma Sends.mul (h : r.Sends L M) (k : s.Sends K L) : (r*s).Sends K M := by
  intro _ _ m; rw [mul_hit]; exact h (k m)

lemma Sends.add (h : r.Sends K L) (k : s.Sends K L) : (r+s).Sends K L := by
  intro _ _ m; rw [add_hit]; exact (h m).add (k m)

lemma Sends.sub (h : r.Sends K L) (k : s.Sends K L) : (r-s).Sends K L := by
  intro _ _ m; rw [sub_hit]; exact (h m).sub (k m)

lemma Sends.sup (h : r.Sends K M) (k : r.Sends L M) : r.Sends (K ⊔ L) M :=
  r.pull_iff.mp (sup_le h.pull k.pull)
lemma Sends.inf (h : r.Sends K L) (k : r.Sends K M) : r.Sends K (L ⊓ M) :=
  r.send_iff.mp (le_inf h.send k.send)

variable (r s)

lemma mul_pull (L) : (r*s).pull L = s.pull (r.pull L) := by
  apply le_antisymm <;> simp [Land.le_iff]

lemma mul_send (L) : (r*s).send L = r.send (s.send L) := by
  apply eq_of_forall_ge_iff; intro M
  rw [adjoint,adjoint,adjoint,mul_pull]

lemma one_send (L) : (1 : z.Pen p).send L = L :=
  eq_of_forall_ge_iff (fun _ => (send_iff _).trans sends_one)


lemma one_pull (L) : (1 : z.Pen p).pull L = L :=
  eq_of_forall_le_iff (fun _ => (pull_iff _).trans sends_one)

end Rod


end Params
end OAI.NumberTheory.RankCircuits.Square
