-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Film
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Cut
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Rainbow

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Params) {p : HPrime}

lemma density_inf (K L : z.soil p) (c) :
    z.density (K ⊓ L) L c = z.density K L c := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (K L : Atlas.Land (capture_3 p) capture_4) (c : Atlas.Chip
     (capture_3 p)), Atlas.len (Atlas.landInf K L) L c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = Atlas.len K L c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q12 := fixed ℝ
      let q20 := atlases z
      let q23 := z.L
      let q34 := parcel z p q23
      let q55 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) q23
      have q56 := @density._proof_1 qi1 z p q23 (K ⊓ L) L c
      let q57 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q55 (K ⊓ L)) L) c) q12 q56
      let q58 := q57 / Cell.freq c
      have q59 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q58 (area z)
      have q60 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q57 (Cell.freq c)
      let q83 : (Hy ℝ) := hnatCast z.n
      let q84 := hcard q23
      let q85 : (Hy ℝ) := hnatCast q84
      let q86 := NF.dg q5 * q85
      have q87 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q85
      have q103 := @density._proof_1 qi1 z p q23 K L c
      let q104 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 q55 K) L) c) q12 q103
      let q105 := q104 / Cell.freq c
      have q106 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q105 (area z)
      have q107 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q104 (Cell.freq c)
      have q134 := fun (q1 : ShelfModel.Stage) => have q132 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q130 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q128 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q126 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q125 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
        (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24 (Rep.reidx q7 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q123 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage q23 q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q29 :); have q122 := (fun (q31 : Reidx q17.stage)
        (q32 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run i) (q6 (q17.run (q31.run i)))) (q21 (q31.run i))) (q33 : Rep q31.stage K q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
        (q17.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q3 q17) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run i))) q35 (Rep.reidx
        (Rep.reidx q7 q17) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run i))) q36 (Rep.reidx (Rep.reidx q9 q17) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run i))) q37 (Rep.reidx (Rep.reidx q11 q17) q31) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18
        (q31.run i)) q38 (@Rep.reidx _ q20 _ _ q18 q19 q31) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run i)) q39 (Rep.reidx q22 q31) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q40 :); have q121 := (fun (q42 : Reidx q31.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q31.run (q42.run i)) (q6 (q17.run
        (q31.run (q42.run i))))) (q21 (q31.run (q42.run i)))) (q44 : Rep q42.stage L q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run i))))
        (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run i)))) q45 (Rep.reidx
        (Rep.reidx (Rep.reidx q7 q17) q31) q42) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) :);
        have q48 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q31) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q31.run (q42.run i)))) q47 q48 :);
        have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run i))) q49 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :); have q120 := (fun (q52 : Reidx q42.stage) (q53 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q31.run (q42.run (q52.run i))) (q6 (q17.run
        (q31.run (q42.run (q52.run i))))))) (q54 : Rep q52.stage c q53) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q31) q42) q52 :); have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q31) q42) q52 :);
        have q63 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q31) q42) q52 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q31.run (q42.run (q52.run i)))))
        (@Transfer.Prog.models_empty q52.stage) q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q31.run (q42.run (q52.run i))))) q64 q62 :);
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q31.run (q42.run (q52.run i))))) q65 q61 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run
        (q31.run (q42.run (q52.run i))))) q66 (Rep.reidx q48 q52) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q31.run (q42.run (q52.run i)))) q67
        (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q31) q42) q52) :); have q69 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q31) q42) q52 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q52.run i)))) q68 q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ K _ (fun i => q32 (q42.run (q52.run i))) q70
        (@Rep.reidx _ q34 _ K _ (@Rep.reidx _ q34 _ K q32 q33 q42) q52) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i => q43 (q52.run i)) q71 (Rep.reidx q44 q52) :);
        have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMinLand._proof_1 qi1 z p q23 K L) _ q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q34 _ (K ⊓ L) _ (fun i => Atlas.landInf (q32
        (q42.run (q52.run i))) (q43 (q52.run i))) q70 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q34 _ L _ (fun i => q43 (q52.run i)) q74 (Rep.reidx q44 q52) :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q53 q75 q54 :); have q77 := (@Transfer.Prog.models_empty q52.stage :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ q56 _ q76 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q57 _ (fun i => Atlas.len (Atlas.landInf (q32 (q42.run (q52.run i))) (q43 (q52.run i))) (q43 (q52.run i))
        (q53 i)) q77 q78 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q53 q68 q54) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _
        (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q53 i)).b) q79 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q58 _ (fun i => Atlas.len (Atlas.landInf (q32 (q42.run (q52.run i))) (q43 (q52.run i))) (q43 (q52.run i))
        (q53 i) / (Atlas.Chip.cell (q53 i)).b) (@Transfer.Prog.models_empty q52.stage) (Transfer.Prog.rep_read _ _ _ _ _ q60 _ q81) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ q5 _ _ q77 q63) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q52.run i))))).K)) q77 q88 :);
        have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q31.run (q42.run (q52.run i)))) q77 q69 :); have q91 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q23) _ q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q84 _ (fun i => Nat.card (q21 (q31.run (q42.run (q52.run i))))) q77 q91 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q84) _ q92 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q85 _ (fun i => Nat.cast (Nat.card (q21 (q31.run (q42.run (q52.run i)))))) q89 q93 :);
        have q95 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q86 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q52.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q52.run i)))))) q77
        (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q94) :); have q96 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q77 q61) :);
        have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q83 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run (q52.run i)))))) q95 q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q86 q83) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q52.run i))))).K) * Nat.cast (Nat.card
        (q21 (q31.run (q42.run (q52.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q52.run i)))))) q77 q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q83 _ (fun i => Nat.cast (q8 (q17.run (q31.run (q42.run
        (q52.run i)))))) q99 q96 :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q83) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast
        (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q52.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q52.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q52.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run
        (q52.run i)))))) q82 q101 :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ q103 _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q53 q72 q54) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q104 _ (fun i => Atlas.len
        (q32 (q42.run (q52.run i))) (q43 (q52.run i)) (q53 i)) q77 q108 :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q53 i)).b) q109 q80 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q105 _ (fun i => Atlas.len (q32 (q42.run (q52.run i))) (q43 (q52.run i)) (q53 i) / (Atlas.Chip.cell (q53 i)).b) q77 (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q110) :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q31.run (q42.run (q52.run i))))).K) * Nat.cast (Nat.card (q21 (q31.run (q42.run (q52.run i))))) * Nat.cast
        (q8 (q17.run (q31.run (q42.run (q52.run i))))) * Nat.cast (q8 (q17.run (q31.run (q42.run (q52.run i)))))) q111 q101 :); have q113 := (Transfer.tr_eq _ _ (density z (K ⊓ L) L c) (density z K L c) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q102) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q112) :); have q118 := (fun (q114 : ShelfModel.Sample) => let q115 := (q31.run (q42.run (q52.run q114)) :); let q116 := (q17.run q115 :); (@q0
        (q2 q116) (q6 q116) (q8 q116) (q10 q116) (q18 q115) (q21 q115) (q32 (q42.run (q52.run q114))) (q43 (q52.run q114)) (q53 q114) :) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q113 q118) :) :); (Transfer.discharge _ _
        (chip z p) _ _ q51 q120 :) :); (Transfer.discharge _ _ q34 _ _ q41 q121 :) :); (Transfer.discharge _ _ q34 _ _ q30 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q123 :) :);
        (Transfer.discharge _ _ q20 _ _ q16 q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q128 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q132 :)
      exact Transfer.doneClose _ _ q134); clear p density_inf K L c; intro capture p capture capture capture capture K L c)
  simp [Atlas.len,len,rix_inf]

set_option maxHeartbeats 4000000 in
lemma density_pull (r : z.Pen p) (K L) (c) :
    z.density (r.pull K) L c = z.density K (r.send L) c := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (r : Atlas.Rod (capture_3 p) capture_4 capture_4)
     (K L : Atlas.Land (capture_3 p) capture_4) (c : Atlas.Chip (capture_3 p)), Atlas.len (Atlas.Rod.pull r K) L c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = Atlas.len K (Atlas.Rod.send r L) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q12 := fixed ℝ
      let q20 := atlases z
      let q23 := z.L
      let q35 := rods z p q23 q23
      let q46 := parcel z p q23
      let q70 := Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) (maps z)) q23
      have q71 := @density._proof_1 qi1 z p q23 (Rod.pull r K) L c
      let q72 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q46 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q46 q70 (Rod.pull r K)) L) c) q12 q71
      let q73 := q72 / Cell.freq c
      have q74 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q73 (area z)
      have q75 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q72 (Cell.freq c)
      let q98 : (Hy ℝ) := hnatCast z.n
      let q99 := hcard q23
      let q100 : (Hy ℝ) := hnatCast q99
      let q101 := NF.dg q5 * q100
      have q102 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q100
      let q117 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q46 q70 K
      have q118 := @density._proof_1 qi1 z p q23 K (Rod.send r L) c
      let q119 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q46 q117 (Rod.send r L)) c) q12 q118
      let q120 := q119 / Cell.freq c
      have q121 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q120 (area z)
      have q122 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q119 (Cell.freq c)
      have q154 := fun (q1 : ShelfModel.Stage) => have q152 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q150 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q148 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q146 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q145 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
        (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage (maps z) q18) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage)
        (Rep.reidx q3 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q24 (Rep.reidx q7 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q8 (q17.run i)) q25 (Rep.reidx q9 q17) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q26 (Rep.reidx q11 q17) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ q18 q27 q19 :); have q143 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q17.stage q23 q21) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q23 _ q21 q28 q22 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ q21 q29 q22 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q30 :); have q142 := (fun (q32 : Reidx q17.stage) (q33 : (i : ShelfModel.Sample) → Atlas.Rod (q18 (q32.run i) (q6 (q17.run (q32.run i)))) (q21 (q32.run i)) (q21 (q32.run i)))
        (q34 : Rep q32.stage r q33) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q17) q32) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run i))) q36 (Rep.reidx (Rep.reidx q7 q17) q32) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q8 (q17.run (q32.run i))) q37 (Rep.reidx (Rep.reidx q9 q17) q32) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run i))) q38 (Rep.reidx (Rep.reidx q11 q17) q32) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q32.run i)) q39 (@Rep.reidx _ q20 _ _ q18 q19 q32) :); have q41 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q32.run i)) q40 (Rep.reidx q22 q32) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q41 :); have q141 := (fun
        (q43 : Reidx q32.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q32.run (q43.run i)) (q6 (q17.run (q32.run (q43.run i))))) (q21 (q32.run (q43.run i)))) (q45 : Rep q43.stage K q44) =>
        have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q32) q43) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run (q43.run i)))) q47 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q32) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run i)))) q48 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q32) q43) :); have q50 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q17) q32) q43 :);
        have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run (q43.run i)))) q49 q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _
        (maps z) _ (fun i => q18 (q32.run (q43.run i))) q51 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q32) q43) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21
        (q32.run (q43.run i))) q52 (Rep.reidx (Rep.reidx q22 q32) q43) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q53 :); have q140 := (fun (q55 : Reidx q43.stage)
        (q56 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q32.run (q43.run (q55.run i))) (q6 (q17.run (q32.run (q43.run (q55.run i)))))) (q21 (q32.run (q43.run (q55.run i))))) (q57 : Rep q55.stage L q56) => have q58 := (Rep.reidx (Rep.reidx
        (Rep.reidx (Rep.reidx q9 q17) q32) q43) q55 :); have q59 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q32) q43) q55 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q17) q32) q43) q55 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run (q43.run (q55.run i))))) (@Transfer.Prog.models_empty q55.stage) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run (q43.run (q55.run i))))) q61 q59 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run
        (q55.run i))))) q62 q58 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run (q43.run (q55.run i))))) q63 (Rep.reidx q50 q55) :); have q65 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q32.run (q43.run (q55.run i)))) q64 (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q32) q43) q55) :);
        have q66 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q65 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx q22 q32) q43) q55 :); have q139 := (fun (q67 : Reidx q55.stage)
        (q68 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q32.run (q43.run (q55.run (q67.run i)))) (q6 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))))) (q69 : Rep q67.stage c q68) => have q76 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _ q60 q67) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))) q76 (Rep.reidx q59 q67) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q32.run (q43.run
        (q55.run (q67.run i)))))) q77 (Rep.reidx q58 q67) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))) q78 (@Rep.reidx _ q12 _ _ _
        (Rep.reidx q50 q55) q67) :); have q80 := (Rep.reidx (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ _ (@Rep.reidx _ q20 _ _ q18 q19 q32) q43) q55) q67 :); have q81 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ (maps z) _ (fun i => q18 (q32.run (q43.run (q55.run (q67.run i))))) q79 q80 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _
        (fun i => q21 (q32.run (q43.run (q55.run (q67.run i))))) q81 (Rep.reidx q82 q67) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23 _ (fun i => q21 (q32.run (q43.run (q55.run
        (q67.run i))))) q83 (Rep.reidx q82 q67) :); have q85 := (Rep.reidx (@Rep.reidx _ q35 _ r _ (@Rep.reidx _ q35 _ r q33 q34 q43) q55) q67 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q35 _ r _ (fun i => q33 (q43.run (q55.run (q67.run i)))) q84 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.2) q46 _ K _ (fun i => q44
        (q55.run (q67.run i))) q86 (@Rep.reidx _ q46 _ K _ (@Rep.reidx _ q46 _ K q44 q45 q55) q67) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.pull._proof_1 qi1 z p q23 q23 r K) _ q87 :);
        have q89 := (@Transfer.Prog.models_push q67.stage ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q46 q70 (Rod.pull r K) (fun i => ⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))⟩, q6 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))⟩, q8 (q17.run (q32.run (q43.run (q55.run
        (q67.run i)))))⟩, q10 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))⟩, q18 (q32.run (q43.run (q55.run (q67.run i))))⟩, q21 (q32.run (q43.run (q55.run (q67.run i))))⟩) (fun i => Atlas.Rod.pull (q33 (q43.run (q55.run
        (q67.run i)))) (q44 (q55.run (q67.run i)))) q83 q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q46 _ L _ (fun i => q56 (q67.run i)) q89 (@Rep.reidx _ q46 _ L q56 q57 q67) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q68 q90 q69 :); have q92 := (@Transfer.Prog.models_empty q67.stage :);
        have q93 := (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q91 :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q72 _ (fun i => Atlas.len (Atlas.Rod.pull (q33 (q43.run (q55.run (q67.run i)))) (q44 (q55.run (q67.run i))))
        (q56 (q67.run i)) (q68 i)) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q68 q81 q69) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q68 i)).b) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q73 _ (fun i => Atlas.len (Atlas.Rod.pull (q33 (q43.run (q55.run (q67.run i)))) (q44 (q55.run
        (q67.run i)))) (q56 (q67.run i)) (q68 i) / (Atlas.Chip.cell (q68 i)).b) (@Transfer.Prog.models_empty q67.stage) (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q96) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q92 (@Rep.reidx _ q4 _ _ _ q60 q67)) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run
        (q43.run (q55.run (q67.run i)))))).K)) q92 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q23) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q23 _ _ q92 (Rep.reidx q82 q67)) :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q99 _ (fun i => Nat.card (q21 (q32.run (q43.run (q55.run (q67.run i)))))) q92 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q99) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q100 _ (fun i => Nat.cast (Nat.card (q21 (q32.run (q43.run (q55.run (q67.run i))))))) q104 q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q101 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))).K) * Nat.cast (Nat.card (q21 (q32.run (q43.run (q55.run
        (q67.run i))))))) q92 (Transfer.Prog.rep_read _ _ _ _ _ q102 _ q108) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q92
        (Rep.reidx q58 q67)) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q98 _ (fun i => Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i))))))) q109 q110 :); have q112 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q101 q98) _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q55.run
        (q67.run i)))))).K) * Nat.cast (Nat.card (q21 (q32.run (q43.run (q55.run (q67.run i)))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i))))))) q92 q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ q98 _ (fun i => Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i))))))) q113 q110 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q98) _ q114 :);
        have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))).K) * Nat.cast (Nat.card (q21 (q32.run (q43.run (q55.run
        (q67.run i)))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i))))))) q97 q115 :); have q123 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Rod.send._proof_1 qi1 z p q23 q23 r L) _ (@Transfer.Prog.models_push _ _ _ q46 _ L _ _ q86 (@Rep.reidx _ q46 _ L q56 q57 q67)) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q46 _ K _
        (fun i => q44 (q55.run (q67.run i))) q83 (@Rep.reidx _ q46 _ K _ (@Rep.reidx _ q46 _ K q44 q45 q55) q67) :); have q125 := (@Transfer.Prog.models_push q67.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q46 q117 (Rod.send r L) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))⟩, q6 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))⟩, q8 (q17.run (q32.run (q43.run
        (q55.run (q67.run i)))))⟩, q10 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))⟩, q18 (q32.run (q43.run (q55.run (q67.run i))))⟩, q21 (q32.run (q43.run (q55.run (q67.run i))))⟩, q44 (q55.run (q67.run i))⟩) (fun i =>
        Atlas.Rod.send (q33 (q43.run (q55.run (q67.run i)))) (q56 (q67.run i))) q124 q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q68 q125 q69 :);
        have q127 := (Transfer.Prog.rep_read _ _ _ _ _ q118 _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q119 _ (fun i => Atlas.len (q44 (q55.run (q67.run i))) (Atlas.Rod.send (q33 (q43.run (q55.run (q67.run i))))
        (q56 (q67.run i))) (q68 i)) q92 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q68 i)).b) q128 q95 :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q12 _ q120 _ (fun i => Atlas.len (q44 (q55.run (q67.run i))) (Atlas.Rod.send (q33 (q43.run (q55.run (q67.run i)))) (q56 (q67.run i))) (q68 i) / (Atlas.Chip.cell (q68 i)).b) q92 (Transfer.Prog.rep_read _ _ _ _ _ q122 _ q129) :);
        have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))).K) * Nat.cast (Nat.card (q21 (q32.run (q43.run (q55.run
        (q67.run i)))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i)))))) * Nat.cast (q8 (q17.run (q32.run (q43.run (q55.run (q67.run i))))))) q130 q115 :); have q132 := (Transfer.tr_eq _ _ (density z (Rod.pull r K) L c)
        (density z K (Rod.send r L) c) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q74 _ q116) (Transfer.Prog.rep_read _ _ _ _ _ q121 _ q131) :); have q137 := (fun (q133 : ShelfModel.Sample) => let q134 := (q32.run (q43.run (q55.run
        (q67.run q133))) :); let q135 := (q17.run q134 :); (@q0 (q2 q135) (q6 q135) (q8 q135) (q10 q135) (q18 q134) (q21 q134) (q33 (q43.run (q55.run (q67.run q133)))) (q44 (q55.run (q67.run q133))) (q56 (q67.run q133)) (q68 q133) :) :);
        (Transfer.doneBase q67.stage _ (Transfer.finish _ _ q132 q137) :) :); (Transfer.discharge _ _ (chip z p) _ _ q66 q139 :) :); (Transfer.discharge _ _ q46 _ _ q54 q140 :) :); (Transfer.discharge _ _ q46 _ _ q42 q141 :) :);
        (Transfer.discharge _ _ q35 _ _ q31 q142 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17.stage (Type 1) Type) q143 :) :); (Transfer.discharge _ _ q20 _ _ q16 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q148 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q150 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q152 :)
      exact Transfer.doneClose _ _ q154); clear p density_pull r K L c; intro capture p capture capture capture capture r K L c)
  rw [Atlas.len,Atlas.len,Atlas.send_apply,Atlas.pull_apply,len,len,rix_comap]

lemma density_wind (a : z.Wind p) (K L) (c) :
    z.density (a ◃ K) (a ◃ L) c = z.density K L c := by
  rw [← a.send L,← density_pull,a.pull,a.inv]

lemma density_rim {x j} (h : z.Digits p j x) (c) :
    z.density (p := p) (z.rim j) z.stock c =ₐ[z.G.v] z.bar * (x / p.log) := by
  rw [rim,stock,← z.cross_6 h.bound,density_inf, ← density_sup, raise,
    ← sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
    density_sup, ←density_inf,
    show (6:ℕˢ)=2+4 by norm_num,z.wall_cross,z.density_wind,z.wall_density,mul_comm]
  exact (z.beats_bar p c).mul h.runs (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          let q2 := z.toSettings
                                          let q3 := Scale.v q2.G
                                          have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                          let q5 := Cell.height c (ieval (rhythm z 4) c)
                                          have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                          let q8 := q2.bar
                                          let q9 := Tropic.Step.one q7
                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q8 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                          let q11 := Scale.v q2.r
                                          have q12 := Tropic.Step.cmp_link q7 q11 q8 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                          let q13 := q5 - q8
                                          have q14 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q9 q13) (@Iff.refl _) (@beats_bar qi1 z p c)
                                          let q17 := Tropic.Step.two q7
                                          let q18 := Scale.v q2.h
                                          let q19 : (Tropic.Basis q7) := { base := 7, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q5) (Tropic.fork q7 2 (fun h => q13) fun h => q8)) (Tropic.fork q7 5
                                            (Tropic.fork q7 4 (fun h => q18) fun h => Tropic.Step.cost q7 q18) (Tropic.fork q7 6 (fun h => q3) fun h => Tropic.Step.cost q7 q3)) }
                                          let q20 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q3 q11) q18
                                          have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q20)
                                          have q22 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 3 q8 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 7 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                            (Tropic.Mag.rightMark _ _ _ _ q21)
                                          have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q19 0 q9 7 rfl rfl)
                                          have q26 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q7 q20 _ q18 (Tropic.Mag.rootMark q7 q20))
                                          have q27 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q18 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                          have q28 := Tropic.spot_intro q7 q19 5 (Tropic.Step.cost q7 q18) 7 rfl rfl
                                          have q29 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q7 q19 4 q18 7 rfl rfl) _ _ q28 (Tropic.Step.cost_lb q7 q18) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q7 q20)
                                          have q30 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q25) _ (Tropic.Mag.plus _ _ _ _ q26 _ q29)
                                          have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 4 q18 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (@Settings.on_h q2))) q12 _ q30 (@Tropic.checked q7 q19 _ 7 rfl rfl)
                                          have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q19 7 _ 7 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q21)
                                          have q33 := @Iff.mp _ (¬Tropic.Cmp q7 q18 q3 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                          have q34 := Tropic.spot_intro q7 q19 7 (Tropic.Step.cost q7 q3) 7 rfl rfl
                                          have q35 := Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q7 q19 6 q3 7 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q7 q3) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.twoMark q7 q20)
                                          have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q20 _ q25) _ (Tropic.Mag.plus _ _ _ _ q32 _ q35)
                                          have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q19 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 6 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                            (@Settings.on_h q2))) q12 _ q36 (@Tropic.checked q7 q19 _ 7 rfl rfl)
                                          have q45 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 4) c)
                                          have q54 := Tropic.checked q7 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 1)))))) 7 rfl rfl
                                          have q56 := fun (q1 : ¬Grow q3 q5 1) => have q39 := (fun (q16 : Tropic.Cmp q7 q17 q5 q8) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q19 1 q5 7 rfl rfl) _ _
                                            (Tropic.spot_intro q7 q19 3 q8 7 rfl rfl) q16 (Tropic.Step.cmp_z q7 q3 q5 q9 q1) (Tropic.Mag.twoMark q7 q20) :); have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (@Tropic.spot_intro q7 _ 0 q9 7 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q22 _ q23) (@Tropic.checked q7 q19 _ 7 rfl rfl) :);
                                            have q38 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q24 q31) q37 :); (Tropic.Mag.finish _ _ q38 :) :); have q40 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                            (Tropic.spot_intro q7 q19 3 q8 7 rfl rfl) q39 :); have q47 := (fun (q44 : Tropic.Good q7 true true q5) => Tropic.Step.cmp_z q7 q3 q5 q9 q1 (Tropic.Step.sign_zero q7 q5 q45 q44) :);
                                            have q49 := (fun (q15 : ¬Tropic.Promo q7 true q5 q13) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q19 2 q13 7 rfl rfl) q15 :); have q42 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 _ _ q5 _
                                            (@Tropic.Lin.radd q7 _ q13 _ (@Tropic.spot_intro q7 _ 2 q13 7 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 3 q8 7 rfl rfl) q5 _ (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl)
                                            (@Tropic.Op.subRow q7 q5 q8))) _ q42 :); (Tropic.Lin.finish q7 q19 true q5 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q7 _ 1 q5 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 7 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q43 0 (@Tropic.checked q7 q19 _ 7 rfl rfl) q47 :) :); have q50 := (Tropic.Step.promo_cmp _ _ _ _
                                            (Classical.byContradiction q49) :); have q51 := (Tropic.Step.cmp_link _ q17 _ _ q50 (Tropic.Step.cmp_z q7 q3 q5 q9 q1) :); have q52 := (Tropic.Mag.strong _ _ q3 _ _ _
                                            (Tropic.spot_intro q7 q19 2 q13 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 0 q9 7 rfl rfl) q14 q51 :); have q53 := (Tropic.Mag.weak _ _ _ q17 _ _ (Tropic.spot_intro q7 q19 1 q5 7 rfl rfl) _ _
                                            (Tropic.spot_intro q7 q19 2 q13 7 rfl rfl) q50 (Tropic.Step.cmp_z q7 q3 q5 q9 q1) (Tropic.Mag.twoMark q7 q3) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (Tropic.spot_intro q7 q19 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q7 q19 1 q5 7 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) q54 :); (Tropic.Mag.finish _ _ q55 :)
                                          exact Classical.byContradiction q56))
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := z.toSettings
         let q3 := Scale.v q2.G
         let q4 := runs z j
         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
         let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
         let q7 := q2.bar
         let q8 := Tropic.Step.one q6
         have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q7 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
         let q10 := Scale.v q2.r
         have q11 := Tropic.Step.cmp_link q6 q10 q7 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
         let q13 := Tropic.Step.two q6
         let q14 := HPrime.log p
         let q15 := x / q14
         let q16 := q4 - q15
         let q17 := Tropic.Op.sub q6 x q7
         have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q19 := Tropic.Op.inv q6 2
         let q20 : (Obj.El (fixed ℝ)) := 1 / 2
         let q21 := Tropic.Op.sub q6 q20 q14
         let q22 := Tropic.Op.inv q6 q14
         let q23 := Scale.v q2.h
         let q24 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => q16) fun h => q15)) (Tropic.fork q6 5
                                            (Tropic.fork q6 4 (fun h => q17) fun h => q7) (Tropic.fork q6 6 (fun h => x) fun h => q19))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q20) fun h => q21) (Tropic.fork q6 10
           (fun h => q14) fun h => q22)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q23) fun h => Tropic.Step.cost q6 q23) (Tropic.fork q6 14 (fun h => q3) fun h => Tropic.Step.cost q6 q3))) }
         have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 2 q16 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q4 19 rfl rfl) (Tropic.Op.subRow q6 q4 q15)
         have q26 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzNeg _ _ _ q25)
         have q29 := Tropic.Op.scaleMul _ _ _ q20 _ _ (Tropic.Op.divRow q6 q8 2) (Tropic.Op.oneRow q6)
         have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q24 8 q20 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 7 q19 19 rfl rfl) _ _ q29
         have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q24 9 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 10 q14 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 8 q20 19 rfl rfl) (Tropic.Op.subRow q6 q20 q14)
         have q32 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q31)
         have q34 := @Iff.mp _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 q20 q14) (And.left (HPrime.log_bounds p))
         have q35 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q6 q24 9 q21 19 rfl rfl) q34
         have q37 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
         have q39 := fun (q28 : ¬Tropic.Promo q6 true q19 q14) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 10 q14 19 rfl rfl) q28 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 10))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q35 :); (Tropic.Lin.finish q6 q24 true q19 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q6 q24 7 q19 19 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                 (Tropic.Pack.spot (Nat.pow 19 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) 0
                                                                                                 (@Tropic.checked q6 q24 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q37) :)
         have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
         have q43 := fun (q41 : Tropic.Good q6 false false q19) => Tropic.Op.scalePos _ _ _ _ q37 (Tropic.Step.of_zero _ _ true q41)
         have q44 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q24 10 q14 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 11 q22 19 rfl rfl) rfl (Tropic.Step.cmp_link _ q13 _ _ q40 q43)
         let q45 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q3 q10) q23
         have q46 := Tropic.Mag.ofUnit _ _ q45 _ (Tropic.Mag.negUnit _ _ _ q44)
         have q51 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q45 _ q23 (@Tropic.Mag.rootMark q6 q45))
         have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 5 q7 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9) q51
         have q56 := @Iff.mp _ (Tropic.Good q6 true true q17) (Tropic.Op.leSub q6 x q7) (And.right (Digits.strip h))
         have q57 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q6 q24 4 q17 19 rfl rfl) q56
         have q73 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.rscale q6 q24 q19 _ (Tropic.spot_intro q6 q24 7 q19 19 rfl rfl) q8 _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) 2 1 q37) _
           (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.rzTimes q6 q24 _ q30 2) _ (@Tropic.Lin.rzTimes q6 q24 _ q31 2)))
         have q76 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q24 9 q21 19 rfl rfl) q34
         have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q76 2
         have q80 := fun (q72 : ¬Tropic.Cmp q6 q13 q8 q14) => have q74 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 10 q14 19 rfl rfl) q72 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
           (Nat.pow 19 10))) q74 2 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q73 _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q77) :);
           (Tropic.Lin.finish q6 q24 true q8 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 7)) 2)
              (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
              (Tropic.Pack.spot (Nat.pow 19 7)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) 2)))
              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) 2))) q78 0 (@Tropic.checked q6 q24 _ 19 rfl rfl)
              (Tropic.Step.pos_one q6) :)
         have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 10 q14 19 rfl rfl) (Classical.byContradiction q80) q11 (Tropic.Mag.twoMark q6 q45)
         have q84 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl)
         have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q24 13 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q45 _ q23 (@Tropic.Mag.rootMark q6 q45))
         have q86 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q23 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
         have q87 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q24 12 q23 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 13 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q6 q45)
         have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q84) _ (Tropic.Mag.plus _ _ _ _ q85 _ q87)
         have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 12 q23 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q11 _ q88
           (@Tropic.checked q6 q24 _ 19 rfl rfl)
         have q90 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q45 _ q23 (@Tropic.Mag.rootMark q6 q45))
         have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q24 15 _ 19 rfl rfl) q90
         have q92 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q3 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
         have q93 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q6 q24 14 q3 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 15 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q6 q45)
         have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q84) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
         have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 14 q3 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q11 _ q94
           (@Tropic.checked q6 q24 _ 19 rfl rfl)
         have q104 := @Iff.mp _ (¬Tropic.Cmp q6 q3 q8 q16) (@Iff.refl _) (Digits.runs h)
         have q107 := Tropic.checked q6 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
         have q109 := fun (q1 : ¬Grow q3 q4 1) => have q97 := (fun (q27 : Tropic.Cmp q6 q13 q4 q15) => have q47 := (Tropic.Step.cmp_link _ _ _ _ q27 (Tropic.Step.cmp_z q6 q3 q4 q8 q1) :); have q48 := (Tropic.Mag.ofMul _ _ _ _
           (Tropic.spot_intro q6 q24 6 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 11 q22 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q15 19 rfl rfl) (Tropic.Op.divRow q6 x q14) q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ q46 _
           (Tropic.Mag.ofUnit _ _ q45 _ q48) :); have q50 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl))) _ q49 :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _
           (Tropic.spot_intro q6 q24 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 q15 19 rfl rfl) q27 (Tropic.Step.cmp_z q6 q3 q4 q8 q1) (Tropic.Mag.twoMark q6 q45) :); have q64 := (fun (q60 : Tropic.Good q6 true true x) =>
           have q61 := (Tropic.Step.sign_zero q6 x (And.left (Digits.strip h)) q60 :); have q62 := (Tropic.Step.prod_left q6 x q22 q15 (Tropic.Op.divRow q6 x q14) q61 :); (Tropic.Step.cmp_link _ _ _ _ q27
           (Tropic.Step.cmp_z q6 q3 q4 q8 q1) q62 :) :); have q66 := (fun (q54 : ¬Tropic.Cmp q6 q13 x q7) => have q55 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 5 q7 19 rfl rfl) q54 :);
           have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q57 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q24 _ x _
           (@Tropic.Lin.radd q6 q24 q17 _ (@Tropic.spot_intro q6 q24 4 q17 19 rfl rfl) q7 _ (Tropic.spot_intro q6 q24 5 q7 19 rfl rfl) x _ (Tropic.spot_intro q6 q24 6 x 19 rfl rfl) (@Tropic.Op.subRow q6 x q7))) _ q58 :);
           (Tropic.Lin.finish q6 q24 true x true (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.spot_intro q6 q24 6 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
           (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) q59 0
           (@Tropic.checked q6 q24 _ 19 rfl rfl) q64 :) :); have q70 := (fun (q67 : Tropic.Good q6 false false x) => have q68 := (Tropic.Step.prod_left q6 x q22 q15 (Tropic.Op.divRow q6 x q14) q67 :); (Tropic.Step.cmp_link _ _ _ _ q27
           (Tropic.Step.cmp_z q6 q3 q4 q8 q1) q68 :) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 6 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 5 q7 19 rfl rfl) (Classical.byContradiction q66) q70
           (Tropic.Mag.twoMark q6 q45) :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q52 _ q53) _ (Tropic.Mag.plus _ _ _ _ q71 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
           (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q4 19 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q50 _ q82) (@Tropic.checked q6 q24 _ 19 rfl rfl) :); have q96 := (Tropic.Mag.joinOut _ _ _ _
           (Tropic.Mag.joinOut _ _ _ _ q83 q89) q95 :); (Tropic.Mag.finish _ _ q96 :) :); have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q24 3 q15 19 rfl rfl) q97 :); have q102 := (fun
           (q12 : ¬Tropic.Cmp q6 q13 q4 q16) => have q99 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q24 2 q16 19 rfl rfl) q12 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 3)) q98
           (Tropic.Pack.spot (Nat.pow 19 2)) q99 :); (Tropic.Lin.finish q6 q24 false q4 false (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q6 _ 1 q4 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))))
           (Tropic.Lin.plus _ _ _ _ _ q26 _ q100) 0 (@Tropic.checked q6 q24 _ 19 rfl rfl) (Tropic.Step.cmp_z q6 q3 q4 q8 q1) :) :); have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q102)
           (Tropic.Step.cmp_z q6 q3 q4 q8 q1) :); have q105 := (Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q6 q24 2 q16 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) q104 q103 :);
           have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q16 19 rfl rfl) (Classical.byContradiction q102) (Tropic.Step.cmp_z q6 q3 q4 q8 q1)
           (Tropic.Mag.twoMark q6 q3) :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q4 19 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q105 _ q106) q107 :);
           (Tropic.Mag.finish _ _ q108 :)
         exact Classical.byContradiction q109))

end Params

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

/-- Frequency arc projection on middle section. -/
def lunar (p) (x a : ℝˢ) : RadialView (z.Vy x p) :=
  fun b => z.exposeDigit p x x (z.bow a b)

lemma legal_lunar : Legal z.lunar := by unfold lunar; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Plot.app (Plot.app
                                          (legal_exposeDigit z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))
                                          (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app
                                          (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read
  ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Rod
  (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.prune ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
  (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ =>
  Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
  (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (legal_auto z.n J_3)) (legal_auto z.bar J_3)) (legal_auto (maps z.toParams) J_3)) (legal_auto z.L J_3)) (Transfer.Prog.plot_read
  ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ) (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog
  (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ)
  (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push
     ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app
     (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (legal_auto z.n J_3)) (legal_auto z.bar J_3)) (legal_auto
    (maps z.toParams) J_3)) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) ‹Plot x_3›))))

lemma sign_lunar (h : z.Digits p j x) (a b) :
    Paints (z.stageY p x) (z.stageY p x) (z.lunar p x a b) (z.rim j) (z.bow (p := p) a b) :=
  z.sign_exposeDigit h.strip h (z.bow_sends ..) (z.bow_sends ..)

variable {a b : ℝˢ}

set_option maxHeartbeats 4000000 in
lemma lunar_rainbow (h : z.Digits p j x) (ha : 0 < a) :
    z.Rainbow (z.stageY p x) (z.rim (p := p) j) z.stock (z.lunar p x)
      (z.bar * (x/p.log)) a (a*p.num) where
  model := z.model_stageY h
  legal := by exact fun I => Plot.app (Plot.app (Plot.app (legal_lunar z I) (legal_auto p I)) (legal_auto x I)) (legal_auto a I)
  sign := z.sign_lunar h
  pos := ha
  le := le_mul_of_one_le_right ha.le (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                          let q4 := Tropic.Step.one q3
                                          have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          have q6 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                            (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 0 (Tropic.Op.sub q3 q4 (HPrime.num p)) 13 rfl rfl
                                          have q7 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                            (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 1 (HPrime.num p) 13 rfl rfl
                                          have q8 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                            (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 2 q4 13 rfl rfl
                                          have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 q4 (HPrime.num p))
                                          have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) q4 _ q8 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                                            (@Tropic.spot_intro q3 _ 4 _ 13 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q3 _ 3 _ 13 rfl rfl) (@Tropic.Op.subRow q3 _ _))
                                          have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q10
                                          have q16 := Tropic.spot_intro q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p) (Tropic.fork q3 2 (fun h => q4)
                                            (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 (HPrime.num p))) }) 4 (Tropic.Op.sub q3 2 (HPrime.num p)) 13 rfl rfl
                                          have q17 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 2 (HPrime.num p))) (Tropic.Op.leSub q3 2 (HPrime.num p)) (HPrime.num_two_le p)
                                          have q21 := fun (q1 : ¬1 ≤ HPrime.num p) => have q14 := (fun (q12 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 (HPrime.num p))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 q4 _)
                                            (@Tropic.Step.sign_cover q3 _ q12)) :); have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q6 (Classical.byContradiction q14) :); have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                            (Nat.pow 13 0)) q15 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q17) :); have q19 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q4 _ q11) _ q18 :); (Tropic.Lin.finish q3 ({ base := 13, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 (HPrime.num p)) fun h => HPrime.num p)
                                                                                                                       (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2
                                                                                               (HPrime.num p))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 3)) 1)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                                                               (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q19 0 (@Tropic.checked q3 _ _ 13 rfl rfl) (Tropic.Step.pos_one q3) :)
                                          exact Classical.byContradiction q21))
  cap := le_rfl
  md := by (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 _
            let q2 := z.toSettings
            let q3 := q2.G
            let q4 := q2.bar
            let q5 := HPrime.log p
            let q6 := x / q5
            let q7 := q4 * q6
            have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
            let q10 := Tropic.Step.one q9
            have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q4 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
            let q12 := Scale.v q2.r
            have q13 := Tropic.Step.cmp_link q9 q12 q4 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
            let q15 := Tropic.Op.inv q9 q5
            let q18 := Scale.v q3
            let q21 := Scale.v q2.h
            let q22 := Tropic.Op.sub q9 x q4
            have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q24 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
            let q25 := Tropic.Op.sub q9 q24 q5
            let q26 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q7) fun h => q5)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q15) fun h => x)
                                               (Tropic.fork q9 5 (fun h => q6) fun h => q4))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => q21) fun h => Tropic.Step.cost q9 q21) (Tropic.fork q9 9 (fun h => q18) fun h =>
              Tropic.Step.cost q9 q18)) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q22) fun h => Tropic.Op.inv q9 2) (Tropic.fork q9 13 (fun h => q24) fun h => q25))) }
            let q28 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q18 q12) q21
            have q35 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q28 _ q21 (@Tropic.Mag.rootMark q9 q28))
            have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11) q35
            let q38 := Tropic.Step.two q9
            have q40 := @Iff.mp _ (Tropic.Good q9 true true q22) (Tropic.Op.leSub q9 x q4) (@And.right _ _ (@Digits.strip _ p j x h))
            have q41 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q9 q26 11 q22 19 rfl rfl) q40
            have q57 := Tropic.spot_intro q9 q26 12 (Tropic.Op.inv q9 2) 19 rfl rfl
            have q58 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
            have q59 := Tropic.Lin.rscale _ _ _ _ q57 _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ q58
            have q60 := Tropic.Op.scaleMul _ _ _ q24 _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
            have q61 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q26 13 q24 19 rfl rfl) _ _ q57 _ _ q60
            have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q61 2) _ (@Tropic.Lin.rzTimes q9 q26 _ (@Tropic.Lin.radd q9 q26 q25 _ (@Tropic.spot_intro q9 q26 14 q25 19 rfl rfl) q5 _
              (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) q24 _ (Tropic.spot_intro q9 q26 13 q24 19 rfl rfl) (@Tropic.Op.subRow q9 q24 q5)) 2)
            have q63 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q62)
            have q66 := @Iff.mp _ (Tropic.Good q9 true true q25) (Tropic.Op.leSub q9 q24 q5) (And.left (HPrime.log_bounds p))
            have q67 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q26 14 q25 19 rfl rfl) q66
            have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q67 2
            have q71 := fun (q56 : ¬Tropic.Cmp q9 q38 q10 q5) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) q56 :); have q65 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 19 2))) q64 2 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q63 _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) :);
              (Tropic.Lin.finish q9 q26 true q10 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                 (Nat.pow 19 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 13)) 1)
                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 19 13)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) 2))) q69 0
                 (@Tropic.checked q9 q26 _ 19 rfl rfl) (Tropic.Step.pos_one q9) :)
            have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) (Classical.byContradiction q71) q13 (Tropic.Mag.twoMark q9 q28)
            have q75 := Tropic.checked q9 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))
              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) 19 rfl rfl
            have q77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl)
            have q78 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q26 8 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 q28 _ q21 (@Tropic.Mag.rootMark q9 q28))
            have q79 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q21 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
            have q80 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q26 7 q21 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 8 _ 19 rfl rfl) (Tropic.Step.cost_lb q9 q21) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q9 q28)
            have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q77) _ (Tropic.Mag.plus _ _ _ _ q78 _ q80)
            have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 7 q21 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q13 _ q81
              (@Tropic.checked q9 q26 _ 19 rfl rfl)
            have q83 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q28 _ q21 (@Tropic.Mag.rootMark q9 q28))
            have q84 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q26 10 _ 19 rfl rfl) q83
            have q85 := @Iff.mp _ (¬Tropic.Cmp q9 q21 q18 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
            have q86 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q26 9 q18 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q9 q28)
            have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q77) _ (Tropic.Mag.plus _ _ _ _ q84 _ q86)
            have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 9 q18 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q13 _ q87
              (@Tropic.checked q9 q26 _ 19 rfl rfl)
            have q90 := fun (q1 : ¬Scale.Mod q3 q7) => have q20 := (fun (q14 : Tropic.Good q9 false false q5) => have q16 := (Iff.mpr (Tropic.Step.inv_good q9 q5 q15 rfl false false) q14 :); have q17 := (Tropic.Step.prod_right _ x _ q6
              (Tropic.Op.divRow q9 x q5) q16 :); (Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q17) :) :); have q27 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) _ _
              (Tropic.spot_intro q9 q26 3 q15 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) q20 :); have q29 := (Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q27) :); have q32 := (fun (q30 : Tropic.Good q9 false false q6) =>
              Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q30) :); have q33 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 3 q15 19 rfl rfl) _ _
              (Tropic.spot_intro q9 q26 5 q6 19 rfl rfl) (Tropic.Op.divRow q9 x q5) q32 :); have q34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q33) _ (@Tropic.Mag.ofUnit q9 q26 q28 _ (@Tropic.Mag.ofMul q9 q26 q4 _
              (@Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q26 5 q6 19 rfl rfl) q7 _ (@Tropic.spot_intro q9 q26 1 q7 19 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q18 q7 q10 q1))) :); have q48 := (fun
              (q44 : Tropic.Good q9 true true x) => have q45 := (Tropic.Step.sign_zero q9 x (@And.left _ _ (@Digits.strip _ p j x h)) q44 :); have q46 := (Tropic.Step.prod_left q9 x q15 q6 (Tropic.Op.divRow q9 x q5) q45 :);
              (Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q46) :) :); have q50 := (fun (q37 : ¬Tropic.Cmp q9 q38 x q4) => have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _
              (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) q37 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q41 :);
              have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q26 _ x _ (@Tropic.Lin.radd q9 q26 q22 _ (@Tropic.spot_intro q9 q26 11 q22 19 rfl rfl) q4 _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) x _
              (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) (@Tropic.Op.subRow q9 x q4))) _ q42 :); (Tropic.Lin.finish q9 q26 true x true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))))) q43 0 (@Tropic.checked q9 q26 _ 19 rfl rfl) q48 :) :); have q54 := (fun (q51 : Tropic.Good q9 false false x) =>
              have q52 := (Tropic.Step.prod_left q9 x q15 q6 (Tropic.Op.divRow q9 x q5) q51 :); (Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q52) :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
              (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) (Classical.byContradiction q50) q54 (Tropic.Mag.twoMark q9 q28) :); have q73 := (Tropic.Mag.plus _ _ _ _
              (Tropic.Mag.times _ _ _ _ q36 2) _ (Tropic.Mag.plus _ _ _ _ q55 _ q72) :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q34) _ q73 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
              (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q7 19 rfl rfl) q1 q13 _ q74 q75 :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q82) q88 :); (Tropic.Mag.finish _ _ q89 :)
            exact Classical.byContradiction q90)
  density c _ := z.density_rim h c
  total := by
    rw [mul_div_cancel_left₀ _ ha.ne',show hlog p.num = p.log by (suffices q0 : ∀ {p : Nat.Primes}, Real.log (Nat.cast p.val) = Real.log (Nat.cast p.val) from (by
                                                                     set_option backward.isDefEq.respectTransparency false in
                                                                     have q4 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                                                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Nat.Primes) (q3 : Rep q1 p q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                       Nat.Primes) hPrimes _ p _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q5 :);
                                                                       have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q2 i).val) (@Transfer.Prog.models_empty q1) q6 :);
                                                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (HPrime.num p) _ (fun i => Nat.cast (q2 i).val) (@Transfer.Prog.models_empty q1)
                                                                       (Transfer.Prog.rep_read _ _ _ _ _ q4 _ q7) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q8 :); have q10 := (Transfer.tr_eq _ _ (hlog
                                                                       (HPrime.num p)) (HPrime.log p) _ _ q9 q9 :); have q12 := (Transfer.finish _ _ q10 (fun (q11 : ShelfModel.Sample) => @q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :);
                                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q13 :)
                                                                     exact Transfer.doneClose _ _ q15); clear p lunar_rainbow h; intro p); rfl,
      mul_comm]
    exact (z.model_stageY h).size.trans
      (z.vol_constant h.hp (by (set_option backward.isDefEq.respectTransparency false in
                                rename_i qi1 _
                                let q2 := z.toSettings
                                let q3 := q2.G
                                let q4 := q2.bar
                                let q5 := HPrime.log p
                                let q6 := x / q5
                                let q7 := q4 * q6
                                have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                let q10 := Tropic.Step.one q9
                                have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q2.u) q4 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                let q12 := Scale.v q2.r
                                have q13 := Tropic.Step.cmp_link q9 q12 q4 q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                let q15 := Tropic.Op.inv q9 q5
                                let q18 := Scale.v q3
                                let q21 := Scale.v q2.h
                                let q22 := Tropic.Op.sub q9 x q4
                                have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q24 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                let q25 := Tropic.Op.sub q9 q24 q5
                                let q26 : (Tropic.Basis q9) := { base := 19, env := Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q7) fun h => q5)) (Tropic.fork q9 4 (Tropic.fork q9 3
                                                                   (fun h => q15) fun h => x) (Tropic.fork q9 5 (fun h => q6) fun h => q4))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => q21) fun h =>
                                  Tropic.Step.cost q9 q21) (Tropic.fork q9 9 (fun h => q18) fun h => Tropic.Step.cost q9 q18)) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q22) fun h => Tropic.Op.inv q9 2) (Tropic.fork q9 13 (fun h =>
                                  q24) fun h => q25))) }
                                let q28 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q18 q12) q21
                                have q35 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q28 _ q21 (@Tropic.Mag.rootMark q9 q28))
                                have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q11) q35
                                let q38 := Tropic.Step.two q9
                                have q40 := @Iff.mp _ (Tropic.Good q9 true true q22) (Tropic.Op.leSub q9 x q4) (@And.right _ _ (@Digits.strip _ p j x h))
                                have q41 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q9 q26 11 q22 19 rfl rfl) q40
                                have q57 := Tropic.spot_intro q9 q26 12 (Tropic.Op.inv q9 2) 19 rfl rfl
                                have q58 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                have q59 := Tropic.Lin.rscale _ _ _ _ q57 _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ q58
                                have q60 := Tropic.Op.scaleMul _ _ _ q24 _ _ (Tropic.Op.divRow q9 q10 2) (Tropic.Op.oneRow q9)
                                have q61 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q26 13 q24 19 rfl rfl) _ _ q57 _ _ q60
                                have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q61 2) _ (@Tropic.Lin.rzTimes q9 q26 _ (@Tropic.Lin.radd q9 q26 q25 _ (@Tropic.spot_intro q9 q26 14 q25 19 rfl rfl) q5 _
                                  (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) q24 _ (Tropic.spot_intro q9 q26 13 q24 19 rfl rfl) (@Tropic.Op.subRow q9 q24 q5)) 2)
                                have q63 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q62)
                                have q66 := @Iff.mp _ (Tropic.Good q9 true true q25) (Tropic.Op.leSub q9 q24 q5) (And.left (HPrime.log_bounds p))
                                have q67 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q9 q26 14 q25 19 rfl rfl) q66
                                have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q67 2
                                have q71 := fun (q56 : ¬Tropic.Cmp q9 q38 q10 q5) => have q64 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) q56 :); have q65 := (Tropic.Lin.times _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q64 2 :); have q69 := (Tropic.Lin.plus _ _ _ _ _ q63 _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q68) :);
                                  (Tropic.Lin.finish q9 q26 true q10 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 19 12)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 19 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 19 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) 2))) q69 0 (@Tropic.checked q9 q26 _ 19 rfl rfl) (Tropic.Step.pos_one q9) :)
                                have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) (Classical.byContradiction q71) q13 (Tropic.Mag.twoMark q9 q28)
                                have q75 := Tropic.checked q9 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                  (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 5)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) 2)
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 19 0)))))))) 19 rfl rfl
                                have q77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl)
                                have q78 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q26 8 _ 19 rfl rfl) (@Tropic.Mag.rightMark q9 q28 _ q21 (@Tropic.Mag.rootMark q9 q28))
                                have q79 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q21 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                have q80 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q26 7 q21 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 8 _ 19 rfl rfl) (Tropic.Step.cost_lb q9 q21) (Tropic.Step.cmp_z _ _ _ _ q79)
                                  (Tropic.Mag.twoMark q9 q28)
                                have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q77) _ (Tropic.Mag.plus _ _ _ _ q78 _ q80)
                                have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 7 q21 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                  (@Settings.on_h q2))) q13 _ q81 (@Tropic.checked q9 q26 _ 19 rfl rfl)
                                have q83 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q28 _ q21 (@Tropic.Mag.rootMark q9 q28))
                                have q84 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q26 10 _ 19 rfl rfl) q83
                                have q85 := @Iff.mp _ (¬Tropic.Cmp q9 q21 q18 q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                have q86 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q9 q26 9 q18 19 rfl rfl) _ _ (@Tropic.spot_intro q9 q26 10 _ 19 rfl rfl) (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q85)
                                  (Tropic.Mag.twoMark q9 q28)
                                have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q77) _ (Tropic.Mag.plus _ _ _ _ q84 _ q86)
                                have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 9 q18 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                  (@Settings.on_h q2))) q13 _ q87 (@Tropic.checked q9 q26 _ 19 rfl rfl)
                                have q90 := fun (q1 : ¬Scale.Mod q3 q7) => have q20 := (fun (q14 : Tropic.Good q9 false false q5) => have q16 := (Iff.mpr (Tropic.Step.inv_good q9 q5 q15 rfl false false) q14 :);
                                  have q17 := (Tropic.Step.prod_right _ x _ q6 (Tropic.Op.divRow q9 x q5) q16 :); (Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q17) :) :); have q27 := (Tropic.Mag.ofInv _ _ _ _
                                  (Tropic.spot_intro q9 q26 2 q5 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 3 q15 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q15) q20 :); have q29 := (Tropic.Mag.ofUnit _ _ q28 _
                                  (Tropic.Mag.negUnit _ _ _ q27) :); have q32 := (fun (q30 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q30) :);
                                  have q33 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 3 q15 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 5 q6 19 rfl rfl)
                                  (Tropic.Op.divRow q9 x q5) q32 :); have q34 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q33) _ (@Tropic.Mag.ofUnit q9 q26 q28 _ (@Tropic.Mag.ofMul q9 q26 q4 _
                                  (@Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) q6 _ (Tropic.spot_intro q9 q26 5 q6 19 rfl rfl) q7 _ (@Tropic.spot_intro q9 q26 1 q7 19 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q18 q7 q10 q1))) :); have q48 := (fun
                                  (q44 : Tropic.Good q9 true true x) => have q45 := (Tropic.Step.sign_zero q9 x (@And.left _ _ (@Digits.strip _ p j x h)) q44 :); have q46 := (Tropic.Step.prod_left q9 x q15 q6
                                  (Tropic.Op.divRow q9 x q5) q45 :); (Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q46) :) :); have q50 := (fun (q37 : ¬Tropic.Cmp q9 q38 x q4) =>
                                  have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) q37 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q39
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q26 _ x _ (@Tropic.Lin.radd q9 q26 q22 _
                                  (@Tropic.spot_intro q9 q26 11 q22 19 rfl rfl) q4 _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) x _ (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) (@Tropic.Op.subRow q9 x q4))) _ q42 :);
                                  (Tropic.Lin.finish q9 q26 true x true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
                                  (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 19 11))))) q43 0 (@Tropic.checked q9 q26 _ 19 rfl rfl) q48 :) :); have q54 := (fun (q51 : Tropic.Good q9 false false x) => have q52 := (Tropic.Step.prod_left q9 x q15 q6
                                  (Tropic.Op.divRow q9 x q5) q51 :); (Tropic.Step.cmp_z q9 q18 q7 q10 q1 (Tropic.Step.prod_right q9 q4 q6 q7 rfl q52) :) :); have q55 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q9 q26 4 x 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 6 q4 19 rfl rfl) (Classical.byContradiction q50) q54 (Tropic.Mag.twoMark q9 q28) :); have q73 := (Tropic.Mag.plus _ _ _ _
                                  (Tropic.Mag.times _ _ _ _ q36 2) _ (Tropic.Mag.plus _ _ _ _ q55 _ q72) :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q29 _ q34) _ q73 :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                  (Tropic.spot_intro q9 q26 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q9 q26 1 q7 19 rfl rfl) q1 q13 _ q74 q75 :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q82) q88 :);
                                  (Tropic.Mag.finish _ _ q89 :)
                                exact Classical.byContradiction q90)) (z.density_rim h))

lemma free_projector {G : Scale} {σ : Sig G} {C : HX G σ} [C.Rolls] {X : C.Obj} {f : X ⟶ₕ X} {B m n}
    (p : f.Projector) (h : X.Free B m) (pos : 0 < B) (dim : f.range.dim = B*n) :
    f.range.Free B n := by
  refine HX.Obj.Sub.free_of_ker dim ?_ (half_pos pos) (half_lt_self pos) ?_
  · rw [← f.image_rollIm,h.kill]; simp
  · rw [h.ker,inf_comm,← f.image_rollIm]; exact p.inf_range _

lemma lunar_free (hp : z.Has p) (hx : z.Strip x) (ha : 0 < a) (l : a ≤ b) (u : b ≤ a*p.num) :
    (z.lunar p x a b).range.Free z.B (z.unit * z.G.res (x * (hlog (b/a) / p.log))) := by
  have h := z.lunar_rainbow (z.step_digits hp hx) ha
  apply free_projector (h.on.proj _) (z.free_Vy_dim hp x) z.B_pos
  have d := h.dim le_rfl l u
  rw [show z.bar * (x/p.log) * hlog (b/a) = z.bar * (x * (hlog (b/a)/p.log)) by ring] at d
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  unfold Params.B; rw [←Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _
                                           let q2 := z.toSettings
                                           let q3 := q2.G
                                           let q4 := q2.bar
                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                           let q7 := Tropic.Step.one q6
                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q4 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                           let q9 := Scale.v q2.r
                                           have q10 := Tropic.Step.cmp_link q6 q9 q4 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                           let q11 := Scale.v q2.h
                                           let q12 := Scale.v q3
                                           let q13 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q11) fun h => Tropic.Step.cost q6 q11)) (Tropic.fork q6 3 (fun h =>
                                             q12) (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q12) fun h => q4)) }
                                           have q14 := Tropic.spot_intro q6 q13 2 (Tropic.Step.cost q6 q11) 7 rfl rfl
                                           let q15 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q9 q11) q12
                                           have q16 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q15)
                                           have q17 := Tropic.Mag.marked _ _ _ _ _ q14 (Tropic.Mag.rightMark _ _ _ _ q16)
                                           have q18 := @Iff.mp _ (¬Tropic.Cmp q6 q9 q11 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                           let q19 := Tropic.Step.two q6
                                           have q20 := Tropic.Mag.weak q6 q13 q15 q19 q11 (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q6 q13 1 q11 7 rfl rfl) (Tropic.Step.cost q6 q11) (Tropic.Pack.spot (Nat.pow 7 2)) q14
                                             (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q6 q15)
                                           have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q17 _ q20)
                                           have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@Settings.on_h q2))) q10 _ q21 (@Tropic.checked q6 q13 _ 7 rfl rfl)
                                           have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl)
                                           have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q13 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 q15 _ q12 (Tropic.Mag.rootMark q6 q15))
                                           have q25 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q12 q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                           have q26 := Tropic.spot_intro q6 q13 4 (Tropic.Step.cost q6 q12) 7 rfl rfl
                                           have q27 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q6 q13 3 q12 7 rfl rfl) _ _ q26 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q6 q15)
                                           have q28 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q23) _ (Tropic.Mag.plus _ _ _ _ q24 _ q27)
                                           have q29 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 7 3))))))) 7 rfl rfl
                                           have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q12 7 rfl rfl) q25 q10 _ q28 q29
                                           have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 5 q4 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                             (Tropic.Mag.leftMark _ _ _ _ q16)
                                           have q34 := fun (q1 : ¬Scale.Mod q3 q4) => have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q13 5 q4 7 rfl rfl) q1 q10 _ q31
                                             (@Tropic.checked q6 q13 _ 7 rfl rfl) :); have q33 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q30) q32 :); (Tropic.Mag.finish _ _ q33 :)
                                           exact Classical.byContradiction q34)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      rename_i qi1 qi2
                                                                                      let q2 := z.toSettings
                                                                                      let q3 := q2.G
                                                                                      let q4 := x * (hlog (b / a) / HPrime.log p)
                                                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                      let q7 := q2.bar
                                                                                      let q8 := Tropic.Step.one q6
                                                                                      have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q7 q8) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                                      have q10 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q7 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                      let q11 := q7 * q4
                                                                                      let q12 := Obj.Sub.dim (Hom.range (lunar z p x a b)) / Chassis.unit z.toChassis
                                                                                      let q13 := Scale.R.val q12
                                                                                      let q14 := q13 - q11
                                                                                      let q15 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q4) fun h => q7))
                                                                                                                         (Tropic.fork q6 3 (fun h => q11) (Tropic.fork q6 4 (fun h => q14) fun h => q13)) }
                                                                                      let q18 := Scale.v q3
                                                                                      let q22 := Tropic.Step.two q6
                                                                                      have q23 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q6 q15 _ (@Tropic.Lin.radd q6 q15 q14 _ (Tropic.spot_intro q6 q15 4 q14 13 rfl rfl) q11 _
                                                                                        (Tropic.spot_intro q6 q15 3 q11 13 rfl rfl) q13 _ (@Tropic.spot_intro q6 q15 5 q13 13 rfl rfl) (@Tropic.Op.subRow q6 q13 q11)))
                                                                                      have q25 := Tropic.Mag.strong _ _ q18 _ _ _ (Tropic.spot_intro q6 q15 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 2 q7 13 rfl rfl) q9 q10
                                                                                      have q38 := @Iff.mp _ (¬Tropic.Cmp q6 q18 q8 q14) (@Iff.refl _) d
                                                                                      have q41 := Tropic.checked q6 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                                                                      have q43 := fun (q1 : ¬Scale.Mod q3 q4) => have q16 := (Tropic.Step.prod_nz q6 q7 q4 q11 rfl (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                        (@Tropic.Step.cmp_z q6 _ q4 q8 q1) :); have q17 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q15 2 q7 13 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q6 q15 1 q4 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q11 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11) q16 :);
                                                                                        have q19 := (Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q17) :); have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _
                                                                                        (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 13 rfl rfl))) _ q19 :); have q31 := (fun (q24 : Tropic.Cmp q6 q22 q11 q13) =>
                                                                                        have q26 := (Tropic.Mag.weak q6 q15 q18 q18 q13 (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.spot_intro q6 q15 5 q13 13 rfl rfl) q8 (Tropic.Pack.spot
                                                                                        (Nat.pow 13 0)) (Tropic.spot_intro q6 q15 0 q8 13 rfl rfl) (@Scale.R.mod q3 q12) (Tropic.Step.cmp_link _ _ _ _ q24 q16) (Tropic.Mag.rootMark q6 q18) :);
                                                                                        have q27 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 3 q11 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 5 q13 13 rfl rfl) q24 q16
                                                                                        (Tropic.Mag.twoMark q6 q18) :); have q28 := (Tropic.Mag.plus q6 q15 q18 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 13 5)))) q26 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 13 3)))) q27 :); have q29 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q25 _ q28) :);
                                                                                        have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q15 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q4 13 rfl rfl) q1 q10 _ q29
                                                                                        (@Tropic.checked q6 q15 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q32 := (Tropic.Lin.ofSmall q6 q15 false q11 true q13 (Tropic.Pack.spot
                                                                                        (Nat.pow 13 5)) (Tropic.spot_intro q6 q15 5 q13 13 rfl rfl) q31 :); have q36 := (fun (q21 : ¬Tropic.Cmp q6 q22 q11 q14) =>
                                                                                        have q33 := (Tropic.Lin.ofSmall q6 q15 false q11 false q14 (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.spot_intro q6 q15 4 q14 13 rfl rfl) q21 :);
                                                                                        have q34 := (Tropic.Lin.plus q6 q15 false q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q32 (Tropic.Pack.spot (Nat.pow 13 4)) q33 :);
                                                                                        (Tropic.Lin.finish q6 q15 false q11 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q15 3 q11 13 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 4))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q23 _ q34) 0 (@Tropic.checked q6 q15 _ 13 rfl rfl) q16 :) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                                                                                        (Classical.byContradiction q36) q16 :); have q39 := (Tropic.Mag.strong _ _ q18 _ _ _ (Tropic.spot_intro q6 q15 4 q14 13 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q6 q15 0 q8 13 rfl rfl) q38 q37 :); have q40 := (Tropic.Mag.plus _ _ _ _ q39 _ (@Tropic.Mag.plus q6 q15 q18 _ q25 _
                                                                                        (@Tropic.Mag.weak q6 q15 q18 q22 q11 _ (Tropic.spot_intro q6 q15 3 q11 13 rfl rfl) q14 _ (Tropic.spot_intro q6 q15 4 q14 13 rfl rfl)
                                                                                        (Classical.byContradiction q36) q16 (Tropic.Mag.twoMark q6 q18))) :); have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                        (Tropic.spot_intro q6 q15 0 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q15 1 q4 13 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q20 _ q40) q41 :);
                                                                                        (Tropic.Mag.finish _ _ q42 :)
                                                                                      exact Classical.byContradiction q43))]
  exact (Scale.res_eq d.symm).symm

lemma lunar_shift (p : HPrime) (x a b) (k : ℤˢ) :
    z.lunar p x (a*p.num ^ k) (b*p.num ^ k) = z.lunar p x a b := by
  unfold lunar; rw [bow_shift]

lemma snip_lunar (hp : z.Has p) (hx : z.Strip x) (hy : z.Strip y) (l : x ≤ₐ[z.G.v] y) (a b) :
    (z.snip p y x).comp (z.lunar p y a b) = (z.lunar p x a b).comp (z.snip p y x) := by
  have k := z.step_digits hp hy
  have i := (z.step_digits hp hx).min k l
  exact ((z.sign_lunar i a b).bow_comm (z.sign_lunar k a b) (z.sign_snip hy i)
    (z.model_stageY i).fits (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).symm

lemma nib_wall {A} (h : z.OK A) (j r) : (z.nib (p := p) A).Sends (z.wall j r) (z.wall j r) := by
  refine Rod.Sends.sup ?_ ?_
  · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_left
  · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_right

lemma lunar_iy (hp : z.Has p) {A} (h : z.Pass x x A) (a b) :
    (z.lunar p x a b).comp (z.vy p x x A) = (z.vy p x x A).comp (z.lunar p x a b) := by
  have i := z.step_digits hp h.left.strip
  have m := z.sign_lunar i a b
  have e := m.bow_comm m ((z.sign_iy hp h).mono (z.tailstock_rim _)) (z.model_stageY i).fits
    (z.raise_send (z.nib_sea h.ok) (z.nib_wall h.ok _ _))
  exact e

lemma shift_wall (j e r : ℕˢ) : z.ballast e ◃ z.wall j r ≤ z.wall (p := p) (e+j) r := by
  rw [wall,Wind.sup,← Wind.mul, ← ballast_add,
    show (e:ℤˢ)+j = ((e+j : ℕˢ):ℤˢ) by (suffices q0 : ∀ (e j : ℕ), HAdd.hAdd (α := ℤ) (Nat.cast e) (Nat.cast j) = Nat.cast (e + j) from (by
                                           set_option backward.isDefEq.respectTransparency false in
                                           have q6 := @instAddHy._proof_1 ℤ Int.instAdd (hnatCast e) (hnatCast j)
                                           have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 e q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q2
                                             (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ)
                                             (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) =>
                                             have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@hnatCast._proof_1 ℤ instNatCastInt j) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _ (fun i => Nat.cast (q4 i)) q9 q11 :);
                                             have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q7 q5 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat e j) _ q13 :);
                                             have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (e + j) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _
                                             (@hnatCast._proof_1 ℤ instNatCastInt (e + j)) _ q15 :); have q17 := (Transfer.tr_eq _ _ _ (hnatCast (e + j)) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q6 _ q12) q16 :); have q19 := (fun
                                             (q18 : ShelfModel.Sample) => q0 (q2 q18) (q4 q18) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q17 q19) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                                           exact Transfer.doneClose _ _ q25); clear j e; intro e j); push_cast; rfl]
  exact sup_le_sup le_rfl (z.ballast_le_nat ..)

omit [PrismAPI] in
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Digits.shift {z : Params} (h : z.Digits p j x) (hy : z.Strip y) {e : ℕˢ}
    (l : x + z.fare p e =ₐ[z.G.v] y) :
    z.Digits p (e+j) y := by
  refine ⟨h.hp,hy,?_⟩
  rw [show z.fare p (e+j : ℕˢ) = z.fare p e + z.fare p j by (suffices q0 : ∀ {e j : ℕ} {p : Nat.Primes} (capture : ℕ), Int.cast (Nat.cast (e + j)) * Real.log (Nat.cast p.val) / Nat.cast capture = Int.cast (Nat.cast e) * Real.log
                                                               (Nat.cast p.val) / Nat.cast capture + Int.cast (Nat.cast j) * Real.log (Nat.cast p.val) / Nat.cast capture from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                let q10 := fixed ℝ
                                                                let q11 : (Hy ℤ) := hnatCast (e + j)
                                                                let q12 : (Hy ℝ) := hintCast q11
                                                                let q13 := HPrime.log p
                                                                let q14 := q12 * q13
                                                                let q15 : (Hy ℝ) := hnatCast z.n
                                                                have q16 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q14 q15
                                                                have q25 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
                                                                have q37 := @instAddHy._proof_1 ℝ Real.instAdd (fare z p (hnatCast e)) (fare z p (hnatCast j))
                                                                let q38 : (Hy ℝ) := hintCast (hnatCast e)
                                                                have q39 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q38 * q13) q15
                                                                have q40 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast e)
                                                                let q49 : (Hy ℝ) := hintCast (hnatCast j)
                                                                have q50 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (q49 * q13) q15
                                                                have q51 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast j)
                                                                have q73 := fun (q1 : ShelfModel.Stage) => have q71 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 e q2) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ e _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt e) _ q17 :);
                                                                  have q42 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q2 i)) (@Transfer.Prog.models_empty q1) q41 :);
                                                                  have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q38 _ (fun i => Int.cast (Nat.cast (q2 i))) (@Transfer.Prog.models_empty q1)
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q42) :); have q69 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ j _ q4 q17 q5 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat e j) _ q18 :); have q20 := (Transfer.Prog.models_push _
                                                                  (fun ρ => ℕ) (fixed ℕ) _ (e + j) _ (fun i => q2 i + q4 i) (@Transfer.Prog.models_empty q1) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@hnatCast._proof_1 ℤ instNatCastInt (e + j)) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q11 _ (fun i => Nat.cast (q2 i + q4 i))
                                                                  (@Transfer.Prog.models_empty q1) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q11) _ q22 :);
                                                                  have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q12 _ (fun i => Int.cast (Nat.cast (q2 i + q4 i))) (@Transfer.Prog.models_empty q1) q23 :);
                                                                  have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@hnatCast._proof_1 ℤ instNatCastInt j) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast j) _ (fun i => Nat.cast (q4 i))
                                                                  (@Transfer.Prog.models_empty q1) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q49 _ (fun i => Int.cast (Nat.cast (q4 i)))
                                                                  (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q51 _ q54) :); have q67 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) =>
                                                                  have q26 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (HPrime.nat._proof_1 p) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q6 i).val)
                                                                  (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (HPrime.num p) _ (fun i => Nat.cast (q6 i).val)
                                                                  (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q28) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (HPrime.num p)) _ q29 :);
                                                                  have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _ (fun i => Real.log (Nat.cast (q6 i).val)) q24 q30 :); have q32 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                  (@instMulHy._proof_1 ℝ Real.instMul q12 q13) _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q14 _ (fun i => Int.cast (Nat.cast
                                                                  (q2 i + q4 i)) * Real.log (Nat.cast (q6 i).val)) (@Transfer.Prog.models_empty q1) q32 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _ (fun i => Real.log
                                                                  (Nat.cast (q6 i).val)) q43 q30 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q38 q13) _ q44 :);
                                                                  have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q38 * q13) _ (fun i => Int.cast (Nat.cast (q2 i)) * Real.log (Nat.cast (q6 i).val))
                                                                  (@Transfer.Prog.models_empty q1) q45 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q13 _ (fun i => Real.log (Nat.cast (q6 i).val)) q55 q30 :);
                                                                  have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q49 q13) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (q49 * q13) _
                                                                  (fun i => Int.cast (Nat.cast (q4 i)) * Real.log (Nat.cast (q6 i).val)) (@Transfer.Prog.models_empty q1) q57 :); have q65 := (fun (q8 : ShelfModel.Sample → ℕ)
                                                                  (q9 : Rep q1 z.n q8) => have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 (@Transfer.Prog.models_empty q1) q9 :);
                                                                  have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q15 _
                                                                  (fun i => Nat.cast (q8 i)) q33 q35 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q15 _ (fun i => Nat.cast (q8 i)) q46 q35 :);
                                                                  have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (fare z p (hnatCast e)) _ (fun i => Int.cast (Nat.cast (q2 i)) * Real.log (Nat.cast (q6 i).val) / Nat.cast (q8 i))
                                                                  (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q47) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ q15 _ (fun i => Nat.cast
                                                                  (q8 i)) q58 q35 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (fare z p (hnatCast j)) _ (fun i => Int.cast (Nat.cast (q4 i)) * Real.log (Nat.cast
                                                                  (q6 i).val) / Nat.cast (q8 i)) q48 (Transfer.Prog.rep_read _ _ _ _ _ q50 _ q59) :); have q61 := (Transfer.tr_eq _ _ (fare z p q11) _ _ _
                                                                  (Transfer.Prog.rep_read _ _ _ _ _ q16 _ q36) (Transfer.Prog.rep_read _ _ _ _ _ q37 _ q60) :); have q63 := (fun (q62 : ShelfModel.Sample) => @q0 (q2 q62) (q4 q62) (q6 q62)
                                                                  (q8 q62) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q61 q63) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q65 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q69 :) :);
                                                                  (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q71 :)
                                                                exact Transfer.doneClose _ _ q73); clear p j shift h e l; intro e j p capture); push_cast; ring]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   let q4 := fare z p (hnatCast e) + fare z p (hnatCast j)
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.two q7
   let q9 := q4 - y
   let q10 := x + fare z p (hnatCast e) - y
   let q11 := Tropic.Step.one q7
   let q12 := fare z p (hnatCast j) - x
   let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q10) fun h => q11) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => hintCast
                                      (hnatCast e) * HPrime.log p / hnatCast q2.n) fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q4) fun h => y) (Tropic.fork q7 7 (fun h =>
     q12) (Tropic.fork q7 8 (fun h => x) fun h => x + fare z p (hnatCast e)))) }
   have q14 := Tropic.spot_intro q7 q13 3 (hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n) 19 rfl rfl
   have q15 := Tropic.spot_intro q7 q13 4 (hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) 19 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ (Tropic.spot_intro q7 q13 5 q4 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 y 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 5 q4 19 rfl rfl) (Tropic.Op.subRow q7 q4 y)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 x _ (@Tropic.spot_intro q7 q13 8 x 19 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q7 q13 9 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _
     (@Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) y _ (Tropic.spot_intro q7 q13 6 y 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 9 _ 19 rfl rfl) (@Tropic.Op.subRow q7 _ y)))
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (@Tropic.spot_intro q7 q13 7 q12 19 rfl rfl) x _ (@Tropic.spot_intro q7 q13 8 x 19 rfl rfl) _ _ q15 (@Tropic.Op.subRow q7 _ x))) _ q19
   have q21 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
   have q25 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
   have q26 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q25)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q11 q12) (@Iff.refl _) (Digits.approx h)
   have q31 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q40 := @Iff.mp _ (¬Tropic.Cmp q7 q3 q11 q10) (@Iff.refl _) l
   have q42 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q44 := fun (q1 : ¬AlmostEq q3 q4 y) => have q24 := (fun (q23 : ¬Tropic.Cmp q7 q3 q11 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q26 :);
     have q29 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) (Classical.byContradiction q24) q26 (Tropic.Mag.rootMark q7 q3) :); have q33 := (fun
     (q22 : Tropic.Cmp q7 q8 q9 q12) => have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 7 q12 19 rfl rfl) q22 q27 (Tropic.Mag.twoMark q7 q3) :);
     have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 7 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) q28 (Tropic.Step.cmp_link _ _ _ _ q22 q27) _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :);
     (Tropic.Mag.finish _ _ q32 :) :); have q34 := (Tropic.Lin.ofSmall q7 q13 false q9 false q12 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q7 q13 7 q12 19 rfl rfl) q33 :); have q38 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q10) =>
     have q35 := (Tropic.Lin.ofSmall q7 q13 false q9 false q10 (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) q5 :); have q36 := (Tropic.Lin.plus q7 q13 false q9 (Tropic.Pack.spot (Nat.pow 19 7)) q34
     (Tropic.Pack.spot (Nat.pow 19 0)) q35 :); (Tropic.Lin.finish q7 q13 false q9 false (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q7 _ 2 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q36) 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) q27 :) :); have q39 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q27 :);
     have q41 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) (Classical.byContradiction q38) q27 (Tropic.Mag.twoMark q7 q3) :);
     have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q13 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 19 rfl rfl) q40 q39 _ (Tropic.Mag.plus _ _ _ _ q29 _ q41) q42 :); (Tropic.Mag.finish _ _ q43 :)
   exact Classical.byContradiction q44)

lemma lunar_shift_iy (hp : z.Has p) (hx : z.Width x) (hy : z.Width y) {e : ℕˢ}
    (l : x + z.fare p e =ₐ[z.G.v] y) (a b) :
    (z.lunar p y a b).comp (z.vy p x y (z.powMat p e)) =
      (z.vy p x y (z.powMat p e)).comp (z.lunar p x a b) := by
  have i := z.step_digits hp hx.strip
  have k := i.shift hy.strip l
  have g : z.Pass x y (z.powMat p e) := z.pass_pow hx hy (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _
                                                              let q2 := z.toSettings
                                                              let q3 := Scale.v q2.G
                                                              let q4 := x + fare z.toParams p (hnatCast e)
                                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                              let q7 := q4 - y
                                                              let q8 := max q7 0
                                                              let q9 := Tropic.Step.zero q6
                                                              let q10 := Tropic.Op.sub q6 q8 q7
                                                              let q11 := Tropic.Step.one q6
                                                              let q12 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 q8 q9) (Tropic.fork q6 1 (fun h => q9) fun h => q8))
                                                                                                 (Tropic.fork q6 3 (fun h => q10) (Tropic.fork q6 4 (fun h => q7) fun h => q11)) }
                                                              have q13 := Tropic.spot_intro q6 q12 0 (Tropic.Op.sub q6 q8 q9) 7 rfl rfl
                                                              have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro q6 q12 1 q9 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 2 q8 7 rfl rfl) (Tropic.Op.subRow q6 q8 q9)
                                                              have q15 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                              have q16 := Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q6 q12 1 q9 7 rfl rfl) rfl
                                                              let q18 := Tropic.Step.two q6
                                                              have q19 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 q10 _ (@Tropic.spot_intro q6 q12 3 q10 7 rfl rfl) q7 _
                                                                (@Tropic.spot_intro q6 q12 4 q7 7 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 2 q8 7 rfl rfl) (@Tropic.Op.subRow q6 q8 q7)))
                                                              let q23 := q2.bar
                                                              have q24 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q23 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                              have q25 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q23 q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                                              have q38 := fun (q1 : ¬AlmostLE q3 q4 y) => have q22 := (fun (q21 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q26 := (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q22) q25 :); have q28 := (fun (q20 : Tropic.Cmp q6 q18 q8 q7) => have q27 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (Tropic.spot_intro q6 q12 4 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q12 5 q11 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) (Tropic.Step.cmp_link _ _ _ _ q20 q26) _
                                                                (@Tropic.Mag.plus q6 q12 q3 _ (@Tropic.Mag.weak q6 q12 q3 q3 q11 _ (Tropic.spot_intro q6 q12 5 q11 7 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 2 q8 7 rfl rfl)
                                                                (Classical.byContradiction q22) q25 (@Tropic.Mag.rootMark q6 q3)) _ (@Tropic.Mag.weak q6 q12 q3 q18 q8 _ (Tropic.spot_intro q6 q12 2 q8 7 rfl rfl) q7 _
                                                                (Tropic.spot_intro q6 q12 4 q7 7 rfl rfl) q20 q26 (@Tropic.Mag.twoMark q6 q3))) (@Tropic.checked q6 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q27 :) :);
                                                                have q29 := (Tropic.Lin.ofSmall q6 q12 false q8 false q7 (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.spot_intro q6 q12 4 q7 7 rfl rfl) q28 :); have q33 := (fun
                                                                (q17 : ¬Tropic.Cmp q6 q18 q8 q10) => have q30 := (Tropic.Lin.ofSmall q6 q12 false q8 false q10 (Tropic.Pack.spot (Nat.pow 7 3))
                                                                (Tropic.spot_intro q6 q12 3 q10 7 rfl rfl) q17 :); have q31 := (Tropic.Lin.plus q6 q12 false q8 (Tropic.Pack.spot (Nat.pow 7 4)) q29 (Tropic.Pack.spot (Nat.pow 7 3)) q30 :);
                                                                (Tropic.Lin.finish q6 q12 false q8 false (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q6 q12 2 q8 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 7 4)) (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q31) 0 (@Tropic.checked q6 q12 _ 7 rfl rfl) q26 :) :);
                                                                have q34 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q33) q26 :); have q35 := (Tropic.Lin.ofGood _ _ false q8 false _ _ q13 (Tropic.Op.maxComp q6 q7 q9 q34) :);
                                                                have q36 := (Tropic.Lin.plus q6 q12 false q8 (Tropic.Pack.spot (Nat.pow 7 1)) q16 (Tropic.Pack.spot (Nat.pow 7 0)) q35 :);
                                                                (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro _ _ 2 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q36) 0 (@Tropic.checked q6 q12 _ 7 rfl rfl) q26 :)
                                                              exact Classical.byContradiction q38))
  have s := z.shift_wall (p := p) (z.step p x) e 4
  rw [← Wind.send, ← z.nib_p, Rod.send_iff] at s
  have eq := (z.sign_lunar k a b).bow_comm (z.sign_lunar i a b) ((z.sign_iy hp g).mono
    (z.tailstock_rim _)) (z.model_stageY k).fits (z.raise_send (z.nib_sea g.ok) s)
  exact eq

end Boat
end OAI.NumberTheory.RankCircuits.Square
