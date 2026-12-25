-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Twin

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

def polaris {I : Type} (s t : Stamp) : A.Rod I I :=
  fun c => (c.room s).polar (c.room t) • LinearMap.id

lemma polaris_comm {I : Type} (s t : Stamp) (r : A.Rod I I) :
    Rod.comp (A.polaris s t) r = Rod.comp r (A.polaris s t) := by
  funext c; apply LinearMap.ext; intro x
  exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
    (r c) ((c.room s).polar (c.room t)) x).symm

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def polaris (s t : Slot) : z.Pen p := Transfer.Prog.read ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Atlas.polaris ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2))
  (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Type) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z)) (delta% z.toSettings.12)) s) t) (rods z p z.L z.L) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1
                                           have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                             (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q48 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                             (fixed ℕ) _ z.n _ q4 q8 q5 :); have q46 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
                                             have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q44 := (fun (q12 : Reidx q1)
                                             (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) => let q15 := (q12.stage :); fun (q14 : Rep q15 (maps z) q13) =>
                                             have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q15) (Rep.reidx q3 q12) :); have q42 := (fun
                                             (q16 : ShelfModel.Sample → Nat.Primes) (q17 : Rep q15 p q16) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q16 q24 q17 :);
                                             have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q25 (Rep.reidx q5 q12) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                             (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q26 (Rep.reidx q7 q12) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                             (maps z) _ q13 q27 q14 :); have q40 := (fun (q18 : ShelfModel.Sample → Stamp) (q19 : Rep q15 s q18) => have q38 := (fun (q20 : ShelfModel.Sample → Stamp) (q21 : Rep q15 t q20) => have q36 := (fun
                                             (q22 : ShelfModel.Sample → Type) (q23 : Rep q15 z.L q22) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q22 q28 q23 :);
                                             have q30 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q18 q29 q19 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q20 q30 q21 :);
                                             have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q22 q28 q23 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                             (GermKit.U.standard Type) _ z.L _ q22 q32 q23 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q33 :); have q35 := (@Transfer.Prog.fits q15
                                             ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
                                             (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
                                             ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp)
                                             (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) (fixed Stamp)
                                             (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                             (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) z.L) s) t) (rods z p z.L z.L) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q12.run i)⟩, q16 i⟩, q4 (q12.run i)⟩, q6
                                             (q12.run i)⟩, q13 i⟩, q22 i⟩, q18 i⟩, q20 i⟩) q31 q34 :); (Transfer.doneBase q15 _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 (Type 1) Type) q36 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stamp) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15 Type Stamp) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                             (@Transfer.tr_std q15 Type Nat.Primes) q42 :) :); (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first
                                             (GermKit.U.standard Type) z.L) (fixed Stamp) t) (fixed Stamp) s) hPrimes p) (Transfer.Prog.Fits
                                             ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
                                             (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
                                             ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp)
                                             (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) (fixed Stamp)
                                             (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
                                             (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push
                                             ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ)
                                             (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
                                             (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) z.L) s) t) (rods z p z.L z.L)) (atlases z) (maps z) (fun i => (p : Nat.Primes) → Atlas (q2 i) p (q4 i)
                                             (q6 i)) q11 q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q48 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q50 :)
                                           exact Transfer.doneClose _ _ q52))

lemma polaris_comm (s t) (r : z.Pen p) : z.polaris s t * r = r * z.polaris s t := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (s t : Stamp) (r : Atlas.Rod (maps p) L L), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he;
     Atlas.Rod.comp (Atlas.polaris (maps p) s t) r = Atlas.Rod.comp r (Atlas.polaris (maps p) s t) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := z.L
      let q52 := atlases z
      let q84 := rods z p q13 q13
      let q85 : (Pen z p) := polaris z s t
      have q146 := fun (q95 : ShelfModel.Stage) => have q144 := (fun (q96 : ShelfModel.Sample → StationField) (q97 : Rep q95 z.k q96) => have q102 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q96
        (@Transfer.Prog.models_empty q95) q97 :); have q142 := (fun (q98 : ShelfModel.Sample → ℕ) (q99 : Rep q95 z.n q98) => have q103 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q98 q102 q99 :); have q140 := (fun
        (q100 : ShelfModel.Sample → ℝ) (q101 : Rep q95 z.bar q100) => have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q100 q103 q101 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q104 :); have q138 := (fun (q106 : Reidx q95) (q107 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q96 (q106.run i)) p (q98 (q106.run i)) (q100 (q106.run i))) =>
        let q109 := (q106.stage :); fun (q108 : Rep q109 (maps z) q107) => have q118 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q96 (q106.run i)) (@Transfer.Prog.models_empty q109)
        (Rep.reidx q97 q106) :); have q136 := (fun (q110 : ShelfModel.Sample → Nat.Primes) (q111 : Rep q109 p q110) => have q119 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q110 q118 q111 :);
        have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q98 (q106.run i)) q119 (Rep.reidx q99 q106) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q100
        (q106.run i)) q120 (Rep.reidx q101 q106) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ q107 q121 q108 :); have q134 := (fun
        (q112 : ShelfModel.Sample → Stamp) (q113 : Rep q109 s q112) => have q132 := (fun (q114 : ShelfModel.Sample → Stamp) (q115 : Rep q109 t q114) => have q130 := (fun (q116 : ShelfModel.Sample → Type) (q117 : Rep q109 q13 q116) =>
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q116 q122 q117 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q112 q123 q113 :);
        have q125 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q114 q124 q115 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ q116 q122 q117 :);
        have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ q116 q126 q117 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q127 :);
        have q129 := (@Transfer.Prog.fits q109 ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) s) t) q84 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q96 (q106.run i)⟩, q110 i⟩, q98 (q106.run i)⟩, q100
        (q106.run i)⟩, q107 i⟩, q116 i⟩, q112 i⟩, q114 i⟩) q125 q128 :); (Transfer.doneBase q109 _ q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 (Type 1) Type) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q109 Type Stamp) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 Type Stamp) q134 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q109 Type Nat.Primes) q136 :) :);
        (@Transfer.discharge.{1} q95 (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (GermKit.U.standard Type) q13) (fixed Stamp) t) (fixed Stamp) s) hPrimes p) (Transfer.Prog.Fits
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) s) t) q84) q52 (maps z) (fun i => (p : Nat.Primes) → Atlas (q96 i) p (q98 i) (q100 i)) q105 q138 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q95 Type ℝ) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 Type ℕ) q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q95 (Type 1) StationField) q144 :)
      have q203 := fun (q1 : ShelfModel.Stage) => have q201 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q199 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q197 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q195 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q193 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage q13 q11) => have q191 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q14 :); have q189 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q187 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q185 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q18) q23 :); have q183 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q181 := (fun (q27 : Reidx q23.stage) (q28 : ∀ (i : ShelfModel.Sample), q25 (q27.run i) = q25 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q18) q23) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q27 :); have q179 := (fun (q33 : Reidx q27.stage)
        (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _
        (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :);
        have q177 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q27) q33) q38 :);
        have q175 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q174 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
        (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q25 (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))
        (q51 : Rep q49.stage (maps z) q50) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q172 := (fun (q53 : Reidx q49.stage)
        (q54 : ∀ (i : ShelfModel.Sample), q50 (q53.run i) = q50 (q53.run i)) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q57 q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run
        (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25
        (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))) q59 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run i)) q60 (@Rep.reidx _ q52 _ _ q50 q51 q53) :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q35 q27) q33) q38) q40) q49) q53 :); have q170 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q53.stage p q55) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q55 q61 q56 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q63 q63 :); have q169 := (fun (q65 : Reidx q53.stage)
        (q66 : ∀ (i : ShelfModel.Sample), q50 (q53.run (q65.run i)) (q55 (q65.run i)) = q50 (q53.run (q65.run i)) (q55 (q65.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
        q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) q71 (Rep.reidx q56 q65) :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) q65 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))))) q72 q73 :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))) q74 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q53) q65) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run i))) q75 (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i))))))))))) q76
        (Rep.reidx q77 q65) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
        (q65.run i))))))))))) q78 (Rep.reidx q77 q65) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q79 :); have q167 := (fun (q67 : ShelfModel.Sample → Stamp)
        (q68 : Rep q65.stage s q67) => have q165 := (fun (q69 : ShelfModel.Sample → Stamp) (q70 : Rep q65.stage t q69) => have q164 := (fun (q81 : Reidx q65.stage) (q82 : (i : ShelfModel.Sample) → Atlas.Rod (q50 (q53.run (q65.run
        (q81.run i))) (q55 (q65.run (q81.run i)))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
        (q49.run (q53.run (q65.run (q81.run i))))))))))))) (q83 : Rep q81.stage r q82) => have q86 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run
        (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i))))))))))))))) (@Transfer.Prog.models_empty q81.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) q81) :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run (q81.run i))) q86 (Rep.reidx (Rep.reidx q56 q65) q81) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i))))))))))) q87 (@Rep.reidx _ _ _ _ _ q73 q81) :); have q89 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q53) q65) q81 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run
        (q81.run i))))))))) q88 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run (q81.run i)))) q90 (@Rep.reidx _ q52 _ _ _
        (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) q81) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run
        (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))) q91 (@Rep.reidx _ _ _ _ _ (Rep.reidx q77 q65) q81) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run
        (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))) q92 (@Rep.reidx _ _ _ _ _ (Rep.reidx q77 q65) q81) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))) q93 (@Rep.reidx _ _ _ _ _ (Rep.reidx q77 q65) q81) :);
        have q147 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))) q91
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q77 q65) q81) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q67 (q81.run i)) q147 (Rep.reidx q68 q81) :); have q149 := (Transfer.Prog.models_push _
        (fun ρ => Stamp) (fixed Stamp) _ t _ (fun i => q69 (q81.run i)) q148 (Rep.reidx q70 q81) :); have q150 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q146) _ q149 :); have q151 := (@Transfer.Prog.models_push q81.stage
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) q84
        (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) q13) q85 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
        (q53.run (q65.run (q81.run i))))))))))))))⟩, q55 (q65.run (q81.run i))⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i))))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run
        (q53.run (q65.run (q81.run i))))))))⟩, q50 (q53.run (q65.run (q81.run i)))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))⟩, q11 (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q81.run i)))))))))))⟩) (fun i => Atlas.polaris
        (q50 (q53.run (q65.run (q81.run i))) (q55 (q65.run (q81.run i)))) (q67 (q81.run i)) (q69 (q81.run i))) q94 q150 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod
        (ρ.1.1.1.1.2 ρ.1.1.1.1.1.1.1.2) ρ.1.1.1.2 ρ.1.1.2) q84 _ r _ q82 q151 q83 :); have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.comp._proof_1 qi1 z p q13 q13 q13 q85 r) _ q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Rod.comp._proof_1 qi1 z p q13 q13 q13 r q85) _ (@Transfer.Prog.models_push _ _ _ q84 _ q85 _ _ (@Transfer.Prog.models_push _ _ _ q84 _ r _ q82 q94 q83) q150) :); have q155 := (Transfer.tr_eq _ _ (q85 * r)
        (r * q85) _ _ q153 q154 :); have q162 : (∀ (q156 : ShelfModel.Sample), let a₀ := q50 (q53.run (q65.run (q81.run q156))) (q55 (q65.run (q81.run q156))); let this := q34 (q38.run (q40.run (q49.run (q53.run (q65.run
                                      (q81.run q156)))))); let this := q39 (q40.run (q49.run (q53.run (q65.run (q81.run q156))))); let this := Fintype.ofFinite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
                                      (q53.run (q65.run (q81.run q156)))))))))))); let this := q41 (q49.run (q53.run (q65.run (q81.run q156)))); Atlas.Rod.comp (Atlas.polaris (q50 (q53.run (q65.run (q81.run q156))) (q55 (q65.run
                                      (q81.run q156)))) (q67 (q81.run q156)) (q69 (q81.run q156))) (q82 q156) = Atlas.Rod.comp (q82 q156) (Atlas.polaris (q50 (q53.run (q65.run (q81.run q156))) (q55 (q65.run (q81.run q156)))) (q67
                                      (q81.run q156)) (q69 (q81.run q156)))) := (fun (q156 : ShelfModel.Sample) => let q157 := (q53.run (q65.run (q81.run q156)) :); let q158 := (q40.run (q49.run q157) :); let q159 := (q38.run q158 :);
        let q160 := (q27.run (q33.run q159) :); (@q0 _ (q7 (q9.run (q14.run (q18.run (q23.run q160))))) _ _ (q24 q160) (q25 q160) (q34 q159) (q39 q158) (q41 (q49.run q157)) (q50 q157) (q55 (q65.run (q81.run q156))) (q67 (q81.run q156)) (q69
        (q81.run q156)) (q82 q156) :) :); (Transfer.doneBase q81.stage _ (Transfer.finish _ _ q155 q162) :) :); (Transfer.discharge _ _ q84 _ _ q80 q164 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q65.stage Type Stamp) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type Stamp) q167 :) :); (Transfer.dischargeProof _ _ _ rfl _ q64 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q53.stage Type Nat.Primes) q170 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q52 _ _ _ q50 q50 q51 q51) q172 :) :); (Transfer.discharge _ _ q52 _ _ q48 q174 :) :); (Transfer.dischargeProof _ _ _
        (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q13 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q35 q27) q33) q38)) q175 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact
        (IsHFinite q13) _ q37) q177 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q32 q179 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q181 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q183 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q185 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q187 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q189 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q191 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q193 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q195 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q197 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q199 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q201 :)
      exact Transfer.doneClose _ _ q203); clear p polaris_comm s t r; intro fld kit L n hn bar _ _ _ maps p s t r a₀ _ _ _ _); exact Atlas.polaris_comm _ s t r

variable {z} {s t : Slot}

namespace SplitJoint
open Land
variable (h : z.SplitJoint s t p) {c : z.Cell p}
include h

set_option maxHeartbeats 4000000 in
lemma residue (x : z.yarn c) :
    x - (z.polaris s t).hit x ∈ₗ z.ghost s := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {s t : Stamp}, Atlas.SplitJoint (maps p) s t → ∀ {c : Atlas.Chip (maps p)} (x : Atlas.Chip.Vec c L), let a₀ := maps p; let this := hl; let this := hf;
     let this := Fintype.ofFinite L; let this := he; Atlas.landHas (Atlas.ghost (maps p) s) (Atlas.vecSub x (Atlas.Rod.hit (Atlas.polaris (maps p) s t) x)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q14 := z.L
      let q28 := fixed ℝ
      let q54 := atlases z
      let q55 := maps z
      let q72 := fixed Stamp
      let q124 := Rod.hit (polaris z s t) x
      have q125 := @Rod.hit._proof_1 qi1 z p q14 q14 c (polaris z s t) x
      let q157 := rods z p q14 q14
      have q178 := fun (q126 : ShelfModel.Stage) => have q176 := (fun (q127 : ShelfModel.Sample → StationField) (q128 : Rep q126 z.k q127) => have q133 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q127
        (@Transfer.Prog.models_empty q126) q128 :); have q174 := (fun (q129 : ShelfModel.Sample → ℕ) (q130 : Rep q126 z.n q129) => have q134 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q129 q133 q130 :); have q172 := (fun
        (q131 : ShelfModel.Sample → ℝ) (q132 : Rep q126 z.bar q131) => have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ q131 q134 q132 :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q135 :); have q170 := (fun (q137 : Reidx q126) (q138 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q127 (q137.run i)) p (q129 (q137.run i)) (q131 (q137.run i))) =>
        let q140 := (q137.stage :); fun (q139 : Rep q140 q55 q138) => have q149 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q127 (q137.run i)) (@Transfer.Prog.models_empty q140) (Rep.reidx q128 q137) :);
        have q168 := (fun (q141 : ShelfModel.Sample → Nat.Primes) (q142 : Rep q140 p q141) => have q150 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q141 q149 q142 :); have q151 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q129 (q137.run i)) q150 (Rep.reidx q130 q137) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q131 (q137.run i)) q151 (Rep.reidx q132 q137) :);
        have q153 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ q138 q152 q139 :); have q166 := (fun (q143 : ShelfModel.Sample → Stamp) (q144 : Rep q140 s q143) => have q164 := (fun
        (q145 : ShelfModel.Sample → Stamp) (q146 : Rep q140 t q145) => have q162 := (fun (q147 : ShelfModel.Sample → Type) (q148 : Rep q140 q14 q147) => have q154 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q147 q153 q148 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ s _ q143 q154 q144 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ q145 q155 q146 :);
        have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ q147 q153 q148 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ q147 q158 q148 :);
        have q160 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q159 :); have q161 := (@Transfer.Prog.fits q140
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) s) t) q157 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q127 (q137.run i)⟩, q141 i⟩, q129 (q137.run i)⟩, q131 (q137.run i)⟩, q138 i⟩, q147 i⟩, q143 i⟩, q145 i⟩) q156 q160 :);
        (Transfer.doneBase q140 _ q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 (Type 1) Type) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type Stamp) q164 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type Stamp) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q140 Type Nat.Primes) q168 :) :); (@Transfer.discharge.{1} q126 (Transfer.charge (Transfer.charge
        (Transfer.charge (Transfer.charge ShelfModel.Stage.first (GermKit.U.standard Type) q14) q72 t) q72 s) hPrimes p) (Transfer.Prog.Fits
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) s) t) q157) q54 q55 (fun i => (p : Nat.Primes) → Atlas (q127 i) p (q129 i) (q131 i)) q136 q170 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q126 Type ℝ) q172 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q126 Type ℕ) q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q126 (Type 1) StationField) q176 :)
      let q185 := vec z c q14
      have q241 := fun (q1 : ShelfModel.Stage) => have q239 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q237 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q235 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q233 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q231 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14 q12) => have q229 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
        have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q227 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage z.n q17) => have q225 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ 0) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q223 := (fun
        (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q15) q19) q24 :); have q221 := (fun (q26 : ShelfModel.Sample → ℝ)
        (q27 : Rep q24.stage z.bar q26) => have q219 := (fun (q29 : Reidx q24.stage) (q30 : ∀ (i : ShelfModel.Sample), q26 (q29.run i) = q26 (q29.run i)) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q19) q24) q29 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run i)))))))) (@Transfer.Prog.models_empty q29.stage) q32 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q33 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q29 :); have q217 := (fun (q35 : Reidx q29.stage)
        (q36 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run i))))))))).K) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _
        (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q37 q29) q35) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q38 :);
        have q215 := (fun (q40 : Reidx q35.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run i)))))))) => have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q29) q35) q40 :);
        have q213 := (fun (q42 : Reidx q40.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q35) q40) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run
        (q35.run (q40.run (q42.run i))))))) q44 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run i))))) q47 (Rep.reidx q48 q42) :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q212 := (fun (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run
        (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))))))) p (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))) (q26 (q29.run (q35.run (q40.run (q42.run
        (q51.run i))))))) (q53 : Rep q51.stage q55 q52) => have q60 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) q51 :); have q210 := (fun (q56 : Reidx q51.stage)
        (q57 : ∀ (i : ShelfModel.Sample), q52 (q56.run i) = q52 (q56.run i)) => have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run
        (q40.run (q42.run (q51.run (q56.run i))))))))))))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q60 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run
        (q35.run (q40.run (q42.run (q51.run (q56.run i))))))))) q61 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run
        (q42.run (q51.run (q56.run i))))))) q62 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _
        (fun i => q52 (q56.run i)) q63 (@Rep.reidx _ q54 _ q55 q52 q53 q56) :); have q104 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q29) q35) q40) q42) q51) q56 :);
        have q208 := (fun (q58 : ShelfModel.Sample → Nat.Primes) (q59 : Rep q56.stage p q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q58 q64 q59 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
        (@atlas._proof_1 qi1 z p) _ q65 :); have q67 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q66 q66 :); have q207 := (fun (q68 : Reidx q56.stage) (q69 : ∀ (i : ShelfModel.Sample), q52 (q56.run (q68.run i)) (q58
        (q68.run i)) = q52 (q56.run (q68.run i)) (q58 (q68.run i))) => have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run
        (q42.run (q51.run (q56.run (q68.run i)))))))))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q58 (q68.run i)) q75 (Rep.reidx q59 q68) :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q56) q68 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run
        (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run i)))))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run
        (q68.run i)))))))) q78 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) q68) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run i))) q79 (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) :); have q205 := (fun (q70 : ShelfModel.Sample → Stamp)
        (q71 : Rep q68.stage s q70) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ s _ q70 q80 q71 :); have q203 := (fun (q73 : ShelfModel.Sample → Stamp) (q74 : Rep q68.stage t q73) =>
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ q73 q81 q74 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.SplitJoint (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q82 :); have q202 := (fun
        (q84 : Reidx q68.stage) (q85 : ∀ (i : ShelfModel.Sample), Atlas.SplitJoint (q52 (q56.run (q68.run (q84.run i))) (q58 (q68.run (q84.run i)))) (q70 (q84.run i)) (q73 (q84.run i))) => have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run i))))))))))))))) (@Transfer.Prog.models_empty q84.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q84) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q84.run i))) q86 (Rep.reidx
        (Rep.reidx q59 q68) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run i))))))))))) q87
        (@Rep.reidx _ _ _ _ _ q77 q84) :); have q89 := (Rep.reidx (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) q68) q84 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run i))))))))) q88 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q84.run i)))) q90 (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q84) :);
        have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q91 :); have q201 := (fun (q93 : Reidx q84.stage) (q94 : (i : ShelfModel.Sample) → Atlas.Chip (q52 (q56.run (q68.run (q84.run (q93.run i)))) (q58
        (q68.run (q84.run (q93.run i)))))) (q95 : Rep q93.stage c q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run
        (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i)))))))))))))))) (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q84) q93) :);
        have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q68) q84) q93 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q84.run (q93.run i)))) q96 q97 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i)))))))))))) q98 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q77 q84) q93) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i)))))))))) q99
        (@Rep.reidx _ q28 _ _ _ q89 q93) :); have q101 := (Rep.reidx (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q84) q93 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q84.run (q93.run i))))) q100 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2))
        (chip z p) _ c _ q94 q102 q95 :); have q105 := (Rep.reidx (Rep.reidx (Rep.reidx q104 q68) q84) q93 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run
        (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i))))))))))))) q103 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q106 :); have q200 := (fun
        (q108 : Reidx q93.stage) (q109 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q94 (q108.run i)) (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))))
        (q110 : Rep q108.stage x q109) => have q111 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q84) q93) q108 :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))))))
        (@Transfer.Prog.models_empty q108.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q84.run (q93.run (q108.run i))))) q112 (Rep.reidx q97 q108) :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))) q113
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q77 q84) q93) q108) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run
        (q68.run (q84.run (q93.run (q108.run i))))))))))) q114 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ q89 q93) q108) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))) q115 (@Rep.reidx _ q54 _ q55 _ q101 q108) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))) q116 (@Rep.reidx _ _ _ _ _ q105 q108) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ (fun i => q94 (q108.run i)) q117 (@Rep.reidx _ _ _ c q94 q95 q108) :); have q119 := (Rep.reidx (Rep.reidx
        (Rep.reidx q71 q84) q93) q108 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run
        (q84.run (q93.run (q108.run i)))))))))))))) q116 (@Rep.reidx _ _ _ _ _ q105 q108) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ s _ (fun i => q70 (q84.run (q93.run (q108.run i)))) q120 q119 :);
        have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ghost._proof_1 qi1 z p s) _ q121 :); have q123 := (@Transfer.Prog.models_push q108.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel z p q14) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) c) (ghost z s) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run
        (q84.run (q93.run (q108.run i))))))))))))))))⟩, q58 (q68.run (q84.run (q93.run (q108.run i))))⟩, q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))⟩, q26
        (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))⟩, q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run
        (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩, q94 (q108.run i)⟩) (fun i => Atlas.ghost (q52 (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run (q108.run i)))))) (q70
        (q84.run (q93.run (q108.run i))))) q118 q122 :); have q179 := (Rep.reidx (Rep.reidx (Rep.reidx q74 q84) q93) q108 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ (fun i => q73 (q84.run (q93.run
        (q108.run i)))) q121 q179 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q178) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run
        (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))) q117 (@Rep.reidx _ _ _ _ _ q105 q108) :); have q183 := (@Transfer.Prog.models_push q108.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q157
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) q14) (polaris z s t) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run
        (q68.run (q84.run (q93.run (q108.run i))))))))))))))))⟩, q58 (q68.run (q84.run (q93.run (q108.run i))))⟩, q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run
        (q108.run i))))))))))))⟩, q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))⟩, q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))⟩, q12 (q15.run (q19.run (q24.run
        (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩, q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run
        (q108.run i)))))))))))))⟩) (fun i => Atlas.polaris (q52 (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run (q108.run i)))))) (q70 (q84.run (q93.run (q108.run i)))) (q73 (q84.run (q93.run
        (q108.run i))))) q182 q181 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ (fun i => q94 (q108.run i)) q183 (@Rep.reidx _ _ _ c q94 q95 q108) :);
        have q186 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) q185 _ x _ q109 q184 q110 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q185 _ x _ q109 q118 q110 :);
        have q188 := (@Transfer.Prog.models_push q108.stage ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip
        (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Chip.Vec ρ.2 ρ.1.2) (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q185 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Chip.Vec ρ.2 ρ.1.2) q185
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) c) x) q124 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run
        (q84.run (q93.run (q108.run i))))))))))))))))⟩, q58 (q68.run (q84.run (q93.run (q108.run i))))⟩, q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))⟩, q26
        (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))⟩, q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run
        (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩, q94 (q108.run i)⟩, q109 i⟩) (fun i => Atlas.Rod.hit (Atlas.polaris (q52 (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run
        (q108.run i)))))) (q70 (q84.run (q93.run (q108.run i)))) (q73 (q84.run (q93.run (q108.run i))))) (q109 i)) q187 (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q186) :); have q189 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instSubElVec._proof_1 qi1 z p q14 c x q124) _ q188 :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) q185 _ (x - q124) _ (fun i => Atlas.vecSub (q109 i) (Atlas.Rod.hit (Atlas.polaris (q52
        (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run (q108.run i)))))) (q70 (q84.run (q93.run (q108.run i)))) (q73 (q84.run (q93.run (q108.run i))))) (q109 i))) q123 q189 :);
        have q191 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q190 :);
        have q198 : (∀ (q192 : ShelfModel.Sample), let a₀ := q52 (q56.run (q68.run (q84.run (q93.run (q108.run q192))))) (q58 (q68.run (q84.run (q93.run (q108.run q192))))); let this := q36 (q40.run (q42.run (q51.run (q56.run (q68.run
          (q84.run (q93.run (q108.run q192)))))))); let this := q41 (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q192))))))); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run
          (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q192)))))))))))))); let this := q43 (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q192)))))); Atlas.landHas (Atlas.ghost (q52 (q56.run (q68.run (q84.run
          (q93.run (q108.run q192))))) (q58 (q68.run (q84.run (q93.run (q108.run q192)))))) (q70 (q84.run (q93.run (q108.run q192))))) (Atlas.vecSub (q109 q192) (Atlas.Rod.hit (Atlas.polaris (q52 (q56.run (q68.run (q84.run (q93.run
          (q108.run q192))))) (q58 (q68.run (q84.run (q93.run (q108.run q192)))))) (q70 (q84.run (q93.run (q108.run q192)))) (q73 (q84.run (q93.run (q108.run q192))))) (q109 q192)))) := (fun (q192 : ShelfModel.Sample) =>
        let q193 := (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q192))))) :); let q194 := (q42.run q193 :); let q195 := (q40.run q194 :); let q196 := (q29.run (q35.run q195) :); (@q0 _ (q8 (q10.run (q15.run (q19.run
        (q24.run q196))))) _ _ (q25 q196) _ (q36 q195) (q41 q194) (q43 q193) _ _ _ _ (q85 (q93.run (q108.run q192))) (q94 (q108.run q192)) (q109 q192) :) :); have q199 := (Transfer.finish (Holds (ghost z s) (x - q124)) _ q191 q198 :);
        (Transfer.doneBase q108.stage _ q199 :) :); (Transfer.discharge _ _ (yarn z c) _ _ q107 q200 :) :); (Transfer.discharge _ _ (chip z p) _ _ q92 q201 :) :); (Transfer.dischargeProof _ _ _ h _ q83 q202 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage Type Stamp) q203 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage Type Stamp) q205 :) :); (Transfer.dischargeProof _ _ _ rfl _ q67 q207 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage Type Nat.Primes) q208 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q54 _ q55 q55 q52 q52 q53 q53) q210 :) :);
        (Transfer.discharge _ _ q54 _ _ q50 q212 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q14 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q29) q35) q40)) q213 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q14) _ q39) q215 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q34 q217 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q219 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q221 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q23 q223 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q225 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q227 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q229 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q231 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q233 :) :);
        (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q235 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q237 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q239 :)
      exact Transfer.doneClose _ _ q241); clear p s t h c residue x; intro fld kit L n hn bar _ _ _ maps p s t h c x a₀ _ _ _ _)
  refine mem_lanes.mpr (fun i => c.P.mem_I.mpr ?_)
  change c.P.atX _ (_ - c.P.focusOn _ _ * x i) = _
  rw [map_sub,map_mul,(Fork.focus (h c)).1,one_mul,sub_self]

set_option maxHeartbeats 4000000 in
lemma residue' (x : z.yarn c) :
    (z.polaris s t).hit x ∈ₗ z.ghost t := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {s t : Stamp}, Atlas.SplitJoint (maps p) s t → ∀ {c : Atlas.Chip (maps p)} (x : Atlas.Chip.Vec c L), let a₀ := maps p; let this := hl; let this := hf;
     let this := Fintype.ofFinite L; let this := he; Atlas.landHas (Atlas.ghost (maps p) t) (Atlas.Rod.hit (Atlas.polaris (maps p) s t) x) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q14 := z.L
      let q28 := fixed ℝ
      let q54 := atlases z
      let q55 := maps z
      let q72 := fixed Stamp
      let q124 : (Pen z p) := polaris z s t
      let q156 := rods z p q14 q14
      have q177 := fun (q125 : ShelfModel.Stage) => have q175 := (fun (q126 : ShelfModel.Sample → StationField) (q127 : Rep q125 z.k q126) => have q132 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q126
        (@Transfer.Prog.models_empty q125) q127 :); have q173 := (fun (q128 : ShelfModel.Sample → ℕ) (q129 : Rep q125 z.n q128) => have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q128 q132 q129 :); have q171 := (fun
        (q130 : ShelfModel.Sample → ℝ) (q131 : Rep q125 z.bar q130) => have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ q130 q133 q131 :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q134 :); have q169 := (fun (q136 : Reidx q125) (q137 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q126 (q136.run i)) p (q128 (q136.run i)) (q130 (q136.run i))) =>
        let q139 := (q136.stage :); fun (q138 : Rep q139 q55 q137) => have q148 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q126 (q136.run i)) (@Transfer.Prog.models_empty q139) (Rep.reidx q127 q136) :);
        have q167 := (fun (q140 : ShelfModel.Sample → Nat.Primes) (q141 : Rep q139 p q140) => have q149 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q140 q148 q141 :); have q150 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q128 (q136.run i)) q149 (Rep.reidx q129 q136) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q130 (q136.run i)) q150 (Rep.reidx q131 q136) :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ q137 q151 q138 :); have q165 := (fun (q142 : ShelfModel.Sample → Stamp) (q143 : Rep q139 s q142) => have q163 := (fun
        (q144 : ShelfModel.Sample → Stamp) (q145 : Rep q139 t q144) => have q161 := (fun (q146 : ShelfModel.Sample → Type) (q147 : Rep q139 q14 q146) => have q153 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ z.L _ q146 q152 q147 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ s _ q142 q153 q143 :); have q155 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ q144 q154 q145 :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ q146 q152 q147 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ q146 q157 q147 :);
        have q159 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q158 :); have q160 := (@Transfer.Prog.fits q139
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) s) t) q156 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q126 (q136.run i)⟩, q140 i⟩, q128 (q136.run i)⟩, q130 (q136.run i)⟩, q137 i⟩, q146 i⟩, q142 i⟩, q144 i⟩) q155 q159 :);
        (Transfer.doneBase q139 _ q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 (Type 1) Type) q161 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type Stamp) q163 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type Stamp) q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q139 Type Nat.Primes) q167 :) :); (@Transfer.discharge.{1} q125 (Transfer.charge (Transfer.charge
        (Transfer.charge (Transfer.charge ShelfModel.Stage.first (GermKit.U.standard Type) q14) q72 t) q72 s) hPrimes p) (Transfer.Prog.Fits
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) q72 (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) s) t) q156) q54 q55 (fun i => (p : Nat.Primes) → Atlas (q126 i) p (q128 i) (q130 i)) q135 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q125 Type ℝ) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 Type ℕ) q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q125 (Type 1) StationField) q175 :)
      have q238 := fun (q1 : ShelfModel.Stage) => have q236 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q234 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q232 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q230 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q228 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14 q12) => have q226 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
        have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q224 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage z.n q17) => have q222 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ 0) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q220 := (fun
        (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q15) q19) q24 :); have q218 := (fun (q26 : ShelfModel.Sample → ℝ)
        (q27 : Rep q24.stage z.bar q26) => have q216 := (fun (q29 : Reidx q24.stage) (q30 : ∀ (i : ShelfModel.Sample), q26 (q29.run i) = q26 (q29.run i)) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q19) q24) q29 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run i)))))))) (@Transfer.Prog.models_empty q29.stage) q32 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q33 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q29 :); have q214 := (fun (q35 : Reidx q29.stage)
        (q36 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run i))))))))).K) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _
        (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q37 q29) q35) :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q38 :);
        have q212 := (fun (q40 : Reidx q35.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run i)))))))) => have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q27 q29) q35) q40 :);
        have q210 := (fun (q42 : Reidx q40.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q35) q40) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run
        (q35.run (q40.run (q42.run i))))))) q44 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run i))))) q47 (Rep.reidx q48 q42) :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q209 := (fun (q51 : Reidx q42.stage) (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run
        (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))))))) p (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))) (q26 (q29.run (q35.run (q40.run (q42.run
        (q51.run i))))))) (q53 : Rep q51.stage q55 q52) => have q60 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) q51 :); have q207 := (fun (q56 : Reidx q51.stage)
        (q57 : ∀ (i : ShelfModel.Sample), q52 (q56.run i) = q52 (q56.run i)) => have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run
        (q40.run (q42.run (q51.run (q56.run i))))))))))))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q60 q56) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run
        (q35.run (q40.run (q42.run (q51.run (q56.run i))))))))) q61 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run
        (q42.run (q51.run (q56.run i))))))) q62 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _
        (fun i => q52 (q56.run i)) q63 (@Rep.reidx _ q54 _ q55 q52 q53 q56) :); have q104 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q29) q35) q40) q42) q51) q56 :);
        have q205 := (fun (q58 : ShelfModel.Sample → Nat.Primes) (q59 : Rep q56.stage p q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q58 q64 q59 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _
        (@atlas._proof_1 qi1 z p) _ q65 :); have q67 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q66 q66 :); have q204 := (fun (q68 : Reidx q56.stage) (q69 : ∀ (i : ShelfModel.Sample), q52 (q56.run (q68.run i)) (q58
        (q68.run i)) = q52 (q56.run (q68.run i)) (q58 (q68.run i))) => have q75 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run
        (q42.run (q51.run (q56.run (q68.run i)))))))))))))) (@Transfer.Prog.models_empty q68.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i =>
        q58 (q68.run i)) q75 (Rep.reidx q59 q68) :); have q77 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q56) q68 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run
        (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run i)))))))))) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run
        (q68.run i)))))))) q78 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) q68) :); have q80 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run i))) q79 (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) :); have q202 := (fun (q70 : ShelfModel.Sample → Stamp)
        (q71 : Rep q68.stage s q70) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ s _ q70 q80 q71 :); have q200 := (fun (q73 : ShelfModel.Sample → Stamp) (q74 : Rep q68.stage t q73) =>
        have q82 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ q73 q81 q74 :); have q83 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.SplitJoint (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q82 :); have q199 := (fun
        (q84 : Reidx q68.stage) (q85 : ∀ (i : ShelfModel.Sample), Atlas.SplitJoint (q52 (q56.run (q68.run (q84.run i))) (q58 (q68.run (q84.run i)))) (q70 (q84.run i)) (q73 (q84.run i))) => have q86 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run i))))))))))))))) (@Transfer.Prog.models_empty q84.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q84) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q84.run i))) q86 (Rep.reidx
        (Rep.reidx q59 q68) q84) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run i))))))))))) q87
        (@Rep.reidx _ _ _ _ _ q77 q84) :); have q89 := (Rep.reidx (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) q68) q84 :); have q90 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run i))))))))) q88 q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q84.run i)))) q90 (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q84) :);
        have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q91 :); have q198 := (fun (q93 : Reidx q84.stage) (q94 : (i : ShelfModel.Sample) → Atlas.Chip (q52 (q56.run (q68.run (q84.run (q93.run i)))) (q58
        (q68.run (q84.run (q93.run i)))))) (q95 : Rep q93.stage c q94) => have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run
        (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i)))))))))))))))) (@Transfer.Prog.models_empty q93.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q84) q93) :);
        have q97 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q68) q84) q93 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q84.run (q93.run i)))) q96 q97 :);
        have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i)))))))))))) q98 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q77 q84) q93) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i)))))))))) q99
        (@Rep.reidx _ q28 _ _ _ q89 q93) :); have q101 := (Rep.reidx (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q84) q93 :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q84.run (q93.run i))))) q100 q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2))
        (chip z p) _ c _ q94 q102 q95 :); have q105 := (Rep.reidx (Rep.reidx (Rep.reidx q104 q68) q84) q93 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run
        (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run i))))))))))))) q103 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.2) _ _ q106 :); have q197 := (fun
        (q108 : Reidx q93.stage) (q109 : (i : ShelfModel.Sample) → Atlas.Chip.Vec (q94 (q108.run i)) (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))))
        (q110 : Rep q108.stage x q109) => have q111 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q84) q93) q108 :); have q112 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))))))
        (@Transfer.Prog.models_empty q108.stage) q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q84.run (q93.run (q108.run i))))) q112 (Rep.reidx q97 q108) :);
        have q114 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))) q113
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q77 q84) q93) q108) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ z.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run
        (q68.run (q84.run (q93.run (q108.run i))))))))))) q114 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ q89 q93) q108) :); have q116 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))) q115 (@Rep.reidx _ q54 _ q55 _ q101 q108) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))) q116 (@Rep.reidx _ _ _ _ _ q105 q108) :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ (fun i => q94 (q108.run i)) q117 (@Rep.reidx _ _ _ c q94 q95 q108) :); have q119 := (Rep.reidx (Rep.reidx
        (Rep.reidx q74 q84) q93) q108 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run
        (q84.run (q93.run (q108.run i)))))))))))))) q116 (@Rep.reidx _ _ _ _ _ q105 q108) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ (fun i => q73 (q84.run (q93.run (q108.run i)))) q120 q119 :);
        have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ghost._proof_1 qi1 z p t) _ q121 :); have q123 := (@Transfer.Prog.models_push q108.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel z p q14) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) c) (ghost z t) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run
        (q84.run (q93.run (q108.run i))))))))))))))))⟩, q58 (q68.run (q84.run (q93.run (q108.run i))))⟩, q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))⟩, q26
        (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))⟩, q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run
        (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩, q94 (q108.run i)⟩) (fun i => Atlas.ghost (q52 (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run (q108.run i)))))) (q73
        (q84.run (q93.run (q108.run i))))) q118 q122 :); have q178 := (Rep.reidx (Rep.reidx (Rep.reidx q71 q84) q93) q108 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ s _ (fun i => q70 (q84.run (q93.run
        (q108.run i)))) q120 q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q72 _ t _ (fun i => q73 (q84.run (q93.run (q108.run i)))) q179 q119 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q177) _ q180 :); have q182 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q14 _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run
        (q68.run (q84.run (q93.run (q108.run i)))))))))))))) q117 (@Rep.reidx _ _ _ _ _ q105 q108) :); have q183 := (@Transfer.Prog.models_push q108.stage
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q156
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) q14) q124 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run
        (q93.run (q108.run i))))))))))))))))⟩, q58 (q68.run (q84.run (q93.run (q108.run i))))⟩, q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))⟩, q26 (q29.run
        (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))⟩, q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))⟩, q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run
        (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩, q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩) (fun i => Atlas.polaris (q52
        (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run (q108.run i)))))) (q70 (q84.run (q93.run (q108.run i)))) (q73 (q84.run (q93.run (q108.run i))))) q182 q181 :);
        have q184 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ (fun i => q94 (q108.run i)) q183 (@Rep.reidx _ _ _ c q94 q95 q108) :); have q185 := (Transfer.Prog.models_push _ (fun ρ =>
        Atlas.Chip.Vec ρ.2 ρ.1.1.1.2) (vec z c q14) _ x _ q109 q184 q110 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.hit._proof_1 qi1 z p q14 q14 c q124 x) _ q185 :); have q187 := (@Transfer.Prog.models_push q108.stage
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (fun ρ => Atlas.Chip.Vec ρ.1.2 ρ.1.1.2) (vec z c q14) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2)
        (parcel z p q14) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p)
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q28
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty z.k) p) z.n) z.bar) q55) q14) c) (ghost z t)) (Rod.hit q124 x) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run
        (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))))))))⟩, q58 (q68.run (q84.run (q93.run (q108.run i))))⟩, q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run
        (q108.run i))))))))))))⟩, q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i))))))))))⟩, q52 (q56.run (q68.run (q84.run (q93.run (q108.run i)))))⟩, q12 (q15.run (q19.run (q24.run
        (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run i)))))))))))))⟩, q94 (q108.run i)⟩, Atlas.ghost (q52 (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run
        (q108.run i)))))) (q73 (q84.run (q93.run (q108.run i))))⟩) (fun i => Atlas.Rod.hit (Atlas.polaris (q52 (q56.run (q68.run (q84.run (q93.run (q108.run i))))) (q58 (q68.run (q84.run (q93.run (q108.run i)))))) (q70 (q84.run (q93.run
        (q108.run i)))) (q73 (q84.run (q93.run (q108.run i))))) (q109 i)) q123 q186 :); have q188 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.landHas ρ.1.2 ρ.2) _ _ q187 :);
        have q195 : (∀ (q189 : ShelfModel.Sample), let a₀ := q52 (q56.run (q68.run (q84.run (q93.run (q108.run q189))))) (q58 (q68.run (q84.run (q93.run (q108.run q189))))); let this := q36 (q40.run (q42.run (q51.run (q56.run (q68.run
          (q84.run (q93.run (q108.run q189)))))))); let this := q41 (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q189))))))); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run
          (q42.run (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q189)))))))))))))); let this := q43 (q51.run (q56.run (q68.run (q84.run (q93.run (q108.run q189)))))); Atlas.landHas (Atlas.ghost (q52 (q56.run (q68.run (q84.run
          (q93.run (q108.run q189))))) (q58 (q68.run (q84.run (q93.run (q108.run q189)))))) (q73 (q84.run (q93.run (q108.run q189))))) (Atlas.Rod.hit (Atlas.polaris (q52 (q56.run (q68.run (q84.run (q93.run (q108.run q189))))) (q58 (q68.run
          (q84.run (q93.run (q108.run q189)))))) (q70 (q84.run (q93.run (q108.run q189)))) (q73 (q84.run (q93.run (q108.run q189))))) (q109 q189))) := (fun (q189 : ShelfModel.Sample) => let q190 := (q51.run (q56.run (q68.run (q84.run
        (q93.run (q108.run q189))))) :); let q191 := (q42.run q190 :); let q192 := (q40.run q191 :); let q193 := (q29.run (q35.run q192) :); (@q0 _ (q8 (q10.run (q15.run (q19.run (q24.run q193))))) _ _ (q25 q193) _ (q36 q192) (q41 q191)
        (q43 q190) _ _ _ _ (q85 (q93.run (q108.run q189))) (q94 (q108.run q189)) (q109 q189) :) :); have q196 := (Transfer.finish (Holds (ghost z t) (Rod.hit q124 x)) _ q188 q195 :); (Transfer.doneBase q108.stage _ q196 :) :);
        (Transfer.discharge _ _ (yarn z c) _ _ q107 q197 :) :); (Transfer.discharge _ _ (chip z p) _ _ q92 q198 :) :); (Transfer.dischargeProof _ _ _ h _ q83 q199 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68.stage Type Stamp) q200 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68.stage Type Stamp) q202 :) :); (Transfer.dischargeProof _ _ _ rfl _ q67 q204 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q56.stage Type Nat.Primes) q205 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q54 _ q55 q55 q52 q52 q53 q53) q207 :) :); (Transfer.discharge _ _ q54 _ _ q50 q209 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q14 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q29) q35) q40)) q210 :) :); (Transfer.dischargeProof _ _ _
        (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite q14) _ q39) q212 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q34 q214 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q216 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q218 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q23 q220 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q222 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q224 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q226 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q228 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q230 :) :);
        (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q232 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q234 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q236 :)
      exact Transfer.doneClose _ _ q238); clear p s t h c residue' x; intro fld kit L n hn bar _ _ _ maps p s t h c x a₀ _ _ _ _)
  refine mem_lanes.mpr (fun i => c.P.mem_I.mpr ?_)
  change c.P.atX _ (c.P.focusOn _ _ * x i) = _
  rw [map_mul,(Fork.focus (h c)).2,zero_mul]

lemma pull_polaris : (z.polaris s t).pull (z.joint (p := p) s t) = z.slit s t := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ), ∀ (x13 : IsTotallyComplex fld.K), ∀ (x14 : Finite L), ∀ (x15 : Nonempty L), ∀ (maps : (p : Nat.Primes) → Atlas fld p n bar), ∀ {x17 : Nat.Primes}, ∀ {x18 : Stamp}, ∀ {x19 : Stamp}, (Atlas.SplitJoint
     (maps x17) x18 x19) → let a₀ : Atlas fld x17 n bar := maps x17; let this : @IsTotallyComplex fld.K fld.field := x13; let this : Finite L := x14; let this : Fintype L := @Fintype.ofFinite L this; let this : Nonempty L := x15; @Eq
     (@Atlas.Land fld x17 n bar (maps x17) L) (@Atlas.Rod.pull fld x17 n bar (maps x17) L L (@Atlas.polaris fld x17 n bar (maps x17) L x18 x19) (@Atlas.joint fld x17 n bar (maps x17) L x18 x19)) (@Atlas.slit fld x17 n bar
     (maps x17) L x18 x19) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := z.L
      let q52 := atlases z
      have q82 := @Rod.pull._proof_1 qi1 z p q13 q13 (polaris z s t) (joint z s t)
      let q123 := rods z p q13 q13
      have q144 := fun (q92 : ShelfModel.Stage) => have q142 := (fun (q93 : ShelfModel.Sample → StationField) (q94 : Rep q92 z.k q93) => have q99 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q93
        (@Transfer.Prog.models_empty q92) q94 :); have q140 := (fun (q95 : ShelfModel.Sample → ℕ) (q96 : Rep q92 z.n q95) => have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q95 q99 q96 :); have q138 := (fun
        (q97 : ShelfModel.Sample → ℝ) (q98 : Rep q92 z.bar q97) => have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q97 q100 q98 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q101 :); have q136 := (fun (q103 : Reidx q92) (q104 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q93 (q103.run i)) p (q95 (q103.run i)) (q97 (q103.run i))) =>
        let q106 := (q103.stage :); fun (q105 : Rep q106 (maps z) q104) => have q115 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q93 (q103.run i)) (@Transfer.Prog.models_empty q106)
        (Rep.reidx q94 q103) :); have q134 := (fun (q107 : ShelfModel.Sample → Nat.Primes) (q108 : Rep q106 p q107) => have q116 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q107 q115 q108 :);
        have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q95 (q103.run i)) q116 (Rep.reidx q96 q103) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q97
        (q103.run i)) q117 (Rep.reidx q98 q103) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ q104 q118 q105 :); have q132 := (fun (q109 : ShelfModel.Sample → Stamp)
        (q110 : Rep q106 s q109) => have q130 := (fun (q111 : ShelfModel.Sample → Stamp) (q112 : Rep q106 t q111) => have q128 := (fun (q113 : ShelfModel.Sample → Type) (q114 : Rep q106 q13 q113) => have q120 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ q113 q119 q114 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q109 q120 q110 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ t _ q111 q121 q112 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ q113 q119 q114 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q13 _ q113 q124 q114 :); have q126 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q125 :); have q127 := (@Transfer.Prog.fits q106
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) s) t) q123 (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q93 (q103.run i)⟩, q107 i⟩, q95 (q103.run i)⟩, q97
        (q103.run i)⟩, q104 i⟩, q113 i⟩, q109 i⟩, q111 i⟩) q122 q126 :); (Transfer.doneBase q106 _ q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 (Type 1) Type) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q106 Type Stamp) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type Stamp) q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106 Type Nat.Primes) q134 :) :);
        (@Transfer.discharge.{1} q92 (Transfer.charge (Transfer.charge (Transfer.charge (Transfer.charge ShelfModel.Stage.first (GermKit.U.standard Type) q13) (fixed Stamp) t) (fixed Stamp) s) hPrimes p) (Transfer.Prog.Fits
        ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) × Stamp) (fun ρ => Atlas.Rod
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.1.2) (fun ρ => Atlas.polaris (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) s) t) q123) q52 (maps z) (fun i => (p : Nat.Primes) → Atlas (q93 i) p (q95 i) (q97 i)) q102 q136 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q92 Type ℝ) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q140 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) StationField) q142 :)
      have q197 := fun (q1 : ShelfModel.Stage) => have q195 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q193 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2 (q4.run i)) =>
        have q191 := (fun (q6 : Reidx q4.stage) (q7 : (i : ShelfModel.Sample) → Kit (q2 (q4.run (q6.run i))).K) (q8 : Rep q6.stage z.kit q7) => have q189 := (fun (q9 : Reidx q6.stage) (q10 : ∀ (i : ShelfModel.Sample), q7 (q9.run i) = q7
        (q9.run i)) => have q187 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q9.stage q13 q11) => have q185 := (fun (q14 : Reidx q9.stage) (q15 : ∀ (i : ShelfModel.Sample), q11 (q14.run i) = q11 (q14.run i)) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q6) q9) q14 :); have q183 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q181 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q179 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q14) q18) q23 :); have q177 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q175 := (fun (q27 : Reidx q23.stage) (q28 : ∀ (i : ShelfModel.Sample), q25 (q27.run i) = q25 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q18) q23) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q27 :); have q173 := (fun (q33 : Reidx q27.stage)
        (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _
        (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :);
        have q171 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q27) q33) q38 :);
        have q169 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q168 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q4.run (q6.run
        (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q25 (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))
        (q51 : Rep q49.stage (maps z) q50) => have q57 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q30 q33) q38) q40) q49 :); have q166 := (fun (q53 : Reidx q49.stage)
        (q54 : ∀ (i : ShelfModel.Sample), q50 (q53.run i) = q50 (q53.run i)) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run
        (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))))))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx q57 q53) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run
        (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25
        (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run i))))))) q59 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run i)) q60 (@Rep.reidx _ q52 _ _ q50 q51 q53) :); have q89 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q35 q27) q33) q38) q40) q49) q53 :); have q164 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q53.stage p q55) => have q62 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q55 q61 q56 :);
        have q63 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q62 :); have q64 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q63 q63 :); have q163 := (fun (q65 : Reidx q53.stage)
        (q66 : ∀ (i : ShelfModel.Sample), q50 (q53.run (q65.run i)) (q55 (q65.run i)) = q50 (q53.run (q65.run i)) (q55 (q65.run i))) => have q71 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i =>
        q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))))))))) (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) q71 (Rep.reidx q56 q65) :); have q73 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q53) q65 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))))) q72 q73 :); have q75 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run i)))))))) q74 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q53) q65) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run i))) q75 (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) :);
        have q161 := (fun (q67 : ShelfModel.Sample → Stamp) (q68 : Rep q65.stage s q67) => have q77 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q67 q76 q68 :); have q159 := (fun (q69 : ShelfModel.Sample → Stamp)
        (q70 : Rep q65.stage t q69) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q69 q77 q70 :); have q79 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.SplitJoint
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q78 :); have q158 := (fun (q80 : Reidx q65.stage) (q81 : ∀ (i : ShelfModel.Sample), Atlas.SplitJoint (q50 (q53.run (q65.run (q80.run i))) (q55 (q65.run (q80.run i)))) (q67 (q80.run i)) (q69
        (q80.run i))) => have q83 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
        (q65.run (q80.run i))))))))))))))) (@Transfer.Prog.models_empty q80.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q57 q53) q65) q80) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q55 (q65.run (q80.run i))) q83 (Rep.reidx (Rep.reidx q56 q65) q80) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run
        (q53.run (q65.run (q80.run i))))))))))) q84 (@Rep.reidx _ _ _ _ _ q73 q80) :); have q86 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q53) q65) q80 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i))))))))) q85 q86 :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 _ (maps z) _ (fun i => q50 (q53.run (q65.run (q80.run i)))) q87 (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ _ (@Rep.reidx _ q52 _ _ q50 q51 q53) q65) q80) :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i)))))))))))) q88 (Rep.reidx
        (Rep.reidx q89 q65) q80) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q13 _ (fun i => q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run
        (q80.run i)))))))))))) q90 (Rep.reidx (Rep.reidx q89 q65) q80) :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q144) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q88 (Rep.reidx (Rep.reidx q89 q65) q80)) (@Rep.reidx _ _ _ s q67 q68 q80)) (@Rep.reidx _ _ _ t q69 q70 q80)) :);
        have q146 := (@Transfer.Prog.models_push q80.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q123 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type)
        (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push
        ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
        (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (polaris z s t) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run
        (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i))))))))))))))⟩, q55 (q65.run (q80.run i))⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
        (q65.run (q80.run i))))))))))⟩, q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i))))))))⟩, q50 (q53.run (q65.run (q80.run i)))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
        (q49.run (q53.run (q65.run (q80.run i)))))))))))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i)))))))))))⟩) (fun i => Atlas.polaris (q50 (q53.run (q65.run (q80.run i)))
        (q55 (q65.run (q80.run i)))) (q67 (q80.run i)) (q69 (q80.run i))) q91 q145 :); have q147 := (Transfer.Prog.rep_read _ _ _ _ _ (@joint._proof_1 qi1 z p s t) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q88 (Rep.reidx (Rep.reidx q89 q65) q80)) (@Rep.reidx _ _ _ s q67 q68 q80)) (@Rep.reidx _ _ _ t q69 q70 q80)) :);
        have q148 := (@Transfer.Prog.models_push q80.stage ((ρ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) × Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2) (parcel z p q13) (Transfer.Prog.push
        ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q123
        (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q52 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
        (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) (fixed StationField) Transfer.Prog.empty z.k) p) z.n) z.bar) (maps z)) q13) q13) (polaris z s t)) (joint z s t) (fun i => ⟨⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i))))))))))))))⟩, q55 (q65.run (q80.run i))⟩, q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i))))))))))⟩, q25 (q27.run (q33.run
        (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i))))))))⟩, q50 (q53.run (q65.run (q80.run i)))⟩, q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i)))))))))))⟩, q11
        (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run i)))))))))))⟩, Atlas.polaris (q50 (q53.run (q65.run (q80.run i))) (q55 (q65.run (q80.run i)))) (q67 (q80.run i)) (q69 (q80.run i))⟩)
        (fun i => Atlas.joint (q50 (q53.run (q65.run (q80.run i))) (q55 (q65.run (q80.run i)))) (q67 (q80.run i)) (q69 (q80.run i))) q146 q147 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@slit._proof_1 qi1 z p s t) _
        (@Transfer.Prog.models_push _ _ _ _ _ t _ _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q88 (Rep.reidx (Rep.reidx q89 q65) q80)) (@Rep.reidx _ _ _ s q67 q68 q80))
        (@Rep.reidx _ _ _ t q69 q70 q80)) :); have q150 := (Transfer.tr_eq _ _ (Rod.pull (polaris z s t) (joint z s t)) (slit z s t) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q148) q149 :);
        have q156 : (∀ (q151 : ShelfModel.Sample), let a₀ : Atlas (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151))))))))))))))) (q55 (q65.run
                                                     (q80.run q151))) (q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151))))))))))) (q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run
                                                     (q65.run (q80.run q151))))))))) := q50 (q53.run (q65.run (q80.run q151))) (q55 (q65.run (q80.run q151)));
          let this : IsTotallyComplex (q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151))))))))))))))).K := q34 (q38.run (q40.run (q49.run (q53.run (q65.run
          (q80.run q151)))))); let this : Finite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151)))))))))))) := q39 (q40.run (q49.run (q53.run (q65.run (q80.run q151)))));
          let this : Fintype (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151)))))))))))) := Fintype.ofFinite (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
          (q49.run (q53.run (q65.run (q80.run q151)))))))))))); let this : Nonempty (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151)))))))))))) := q41 (q49.run (q53.run (q65.run
          (q80.run q151)))); Eq (α := Atlas.Land (k₀ := q2 (q4.run (q6.run (q9.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151))))))))))))))) (p := q55 (q65.run (q80.run q151)))
          (q50 (q53.run (q65.run (q80.run q151))) (q55 (q65.run (q80.run q151)))) (q11 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q53.run (q65.run (q80.run q151))))))))))))) (Atlas.Rod.pull (Atlas.polaris (q50
          (q53.run (q65.run (q80.run q151))) (q55 (q65.run (q80.run q151)))) (q67 (q80.run q151)) (q69 (q80.run q151))) (Atlas.joint (q50 (q53.run (q65.run (q80.run q151))) (q55 (q65.run (q80.run q151)))) (q67 (q80.run q151)) (q69
          (q80.run q151)))) (Atlas.slit (q50 (q53.run (q65.run (q80.run q151))) (q55 (q65.run (q80.run q151)))) (q67 (q80.run q151)) (q69 (q80.run q151)))) := (fun (q151 : ShelfModel.Sample) => let q152 := (q40.run (q49.run (q53.run
        (q65.run (q80.run q151)))) :); let q153 := (q38.run q152 :); let q154 := (q27.run (q33.run q153) :); (q0 _ (q7 (q9.run (q14.run (q18.run (q23.run q154))))) _ _ (q24 q154) _ (q34 q153) (q39 q152) (q41 (q49.run (q53.run (q65.run
        (q80.run q151))))) _ (q81 q151) :) :); (Transfer.doneBase q80.stage _ (Transfer.finish _ _ q150 q156) :) :); (Transfer.dischargeProof _ _ _ h _ q79 q158 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q65.stage Type Stamp) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65.stage Type Stamp) q161 :) :); (Transfer.dischargeProof _ _ _ rfl _ q64 q163 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q53.stage Type Nat.Primes) q164 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q52 _ _ _ q50 q50 q51 q51) q166 :) :); (Transfer.discharge _ _ q52 _ _ q48 q168 :) :); (Transfer.dischargeProof _ _ _
        (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ q13 _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q35 q27) q33) q38)) q169 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact
        (IsHFinite q13) _ q37) q171 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q32 q173 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q175 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q177 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q179 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q181 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q183 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q12 q12) q185 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage (Type 1) Type) q187 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q7 q7 q8 q8) q189 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q4))) q191 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q193 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q195 :)
      exact Transfer.doneClose _ _ q197); clear p s t h pull_polaris; intro fld kit L n hn bar _ _ _ maps p s t h a₀ _ _ _ _); funext c; apply Submodule.ext; intro x
  change _ ∈ lanes _ _ ↔ _ ∈ lanes _ _
  rw [mem_lanes,mem_lanes]
  exact forall_congr' (fun _ => Fork.lands (h c))

lemma sends_polaris :
    (z.polaris (p := p) s t).Sends (z.plain s) (z.freejoint s t) := by
  intro _ x hx
  refine holds_inf.mpr ⟨?_,(h.residue' x).mono (z.ghost_le ..)⟩
  simpa using hx.sub ((h.residue x).mono (z.ghost_le ..))

lemma sends_sum :
    (z.polaris (p := p) s t + z.polaris t s).Sends (z.joint s t) (z.joint s t) := by
  intro _ x hx; rw [Rod.add_hit]
  have d : x - ((z.polaris s t).hit x + (z.polaris t s).hit x) ∈ₗ z.ghost s ⊓ z.ghost t := by
    rw [holds_inf]
    constructor
    · rw [← sub_sub]; exact (h.residue x).sub (h.swap.residue' x)
    · rw [add_comm,← sub_sub]; exact (h.swap.residue x).sub (h.residue' x)
  simpa using hx.sub (d.mono (by rw [h.joint_eq]; exact le_sup_right))

lemma slit_fill : z.slit (p := p) s t ≤ z.ghost s ⊔ (z.joint s t ⊓ z.ghost t) := by
  rw [← h.pull_polaris,le_iff]
  intro _ x hx
  exact holds_sup.mpr ⟨_,_,h.residue x,
    holds_inf.mpr ⟨(z.polaris s t).from_pull _ hx,h.residue' x⟩,sub_add_cancel ..⟩

lemma polaris_onto :
    z.freejoint (p := p) s t ≤ z.joint s t ⊔ (z.polaris s t).send (z.plain s) := by
  rw [le_iff]
  intro _ x hx
  obtain ⟨xs,xt⟩ := holds_inf.mp hx
  rw [z.plain_eq,holds_sup] at xt
  obtain ⟨a,b,ea,tb,rfl⟩ := xt
  have ja := ea.mono (z.earth_joint s t)
  have bs : b ∈ₗ z.plain s := by simpa using xs.sub (ja.mono (z.joint_plain ..))
  have jb := holds_inf.mpr ⟨h.residue b,tb.sub (h.residue' b)⟩
  exact holds_sup.mpr ⟨_,_,ja.add (jb.mono (by rw [h.joint_eq]; exact le_sup_right)),
    (z.polaris s t).into _ bs,by abel⟩

lemma polaris_mono {a b} (l : a ≤ s) (m : b ≤ t) (g : z.SplitJoint a b p) (K) :
    (z.polaris (p := p) s t - z.polaris a b).Sends K (z.joint a b) := by
  intro _ x _; rw [Rod.sub_hit,g.joint_eq]
  refine Holds.mono (holds_inf.mpr ⟨?_,?_⟩) le_sup_right
  · convert (g.residue x).sub ((h.residue x).mono (z.ghost_mono l)) using 1
    abel
  · exact ((h.residue' x).mono (z.ghost_mono m)).sub (g.residue' x)

end SplitJoint

end Params
end OAI.NumberTheory.RankCircuits.Square
