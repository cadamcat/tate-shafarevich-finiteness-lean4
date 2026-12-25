-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer, from Bow, Sign and Cut -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Planes
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Drizzle
public import OAI.NumberTheory.RankCircuits.Lens.Projector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

/-- Radial arc mask pen. -/
def bow (a b : ℝˢ) : z.Pen p := z.prune (z.fog a b)

lemma bow_sends (a b) (K : z.soil p) : (z.bow a b).Sends K K := z.prune_sends _ _

lemma prune_comm (f : z.Flag p) (r : z.Pen p) :
    z.prune f * r = r * z.prune f := by
  apply Rod.ext; intro c x
  by_cases h : c ∈ f
  · simp [z.prune_on h]
  · simp [z.prune_off h]

lemma bow_comm (a b) (r : z.Pen p) : z.bow a b * r = r * z.bow a b := z.prune_comm _ _

lemma bow_zero (a) : z.bow (p := p) a a = 0 := by
  apply Rod.ext; intro c x
  rw [bow,z.prune_off (fun h => lt_irrefl _ (z.fog_lt h)),Rod.zero_hit]

lemma bow_mono {a b c d} (l : a ≤ c) (u : d ≤ b) :
    z.bow a b * z.bow c d = z.bow (p := p) c d := by
  apply Rod.ext; intro i x
  by_cases h : i ∈ z.fog c d
  · rw [Rod.mul_hit,bow,z.prune_on (z.fog_mono l u h)]
  · simp [bow,z.prune_off h]

lemma bow_min (a b c) :
    z.bow a b * z.bow a c = z.bow (p := p) a (min b c) := by
  rcases le_total b c with h|h
  · rw [min_eq_left h,bow_comm,z.bow_mono le_rfl h]
  · rw [min_eq_right h,z.bow_mono le_rfl h]

lemma bow_sep {a b c} (ha : 0 < a) (l : a ≤ b) (u : c ≤ a*p.num) :
    z.bow (p := p) a b * z.bow b c = 0 := by
  apply Rod.ext; intro i x
  by_cases h : i ∈ z.fog b c
  · rw [Rod.mul_hit,bow,z.prune_off (z.fog_sep ha l u h),Rod.zero_hit]
  · simp [bow,z.prune_off h]

lemma bow_shift (a b) (k : ℤˢ) :
    z.bow (a * p.num ^ k) (b * p.num ^ k) = z.bow (p := p) a b := by
  unfold bow; rw [fog_shift]

variable {K L : z.soil p} {c : z.Cell p} {f : z.Flag p}

lemma density_sup (K L : z.soil p) (c) :
    z.density K (K ⊔ L) c = z.density K L c := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (capture_4 : Type) (K L : Atlas.Land (capture_3 p) capture_4) (c : Atlas.Chip
     (capture_3 p)), Atlas.len K (Atlas.landSup K L) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast
     (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = Atlas.len K L c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := z.k
      let q11 := fixed ℝ
      let q19 := atlases z
      let q22 := z.L
      let q33 := parcel z p q22
      let q54 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q11
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
        (fixed StationField) Transfer.Prog.empty q4) p) z.n) z.bar) (maps z)) q22) K
      have q55 := @density._proof_1 qi1 z p q22 K (K ⊔ L) c
      let q56 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 q54 (K ⊔ L)) c) q11 q55
      let q57 := q56 / Cell.freq c
      have q58 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q57 (area z)
      have q59 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q56 (Cell.freq c)
      let q80 : (Hy ℝ) := hnatCast z.n
      let q81 := hcard q22
      let q82 : (Hy ℝ) := hnatCast q81
      let q83 := NF.dg q4 * q82
      have q84 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q4) q82
      have q100 := @density._proof_1 qi1 z p q22 K L c
      let q101 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 q54 L) c) q11 q100
      let q102 := q101 / Cell.freq c
      have q103 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q102 (area z)
      have q104 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q101 (Cell.freq c)
      have q131 := fun (q1 : ShelfModel.Stage) => have q129 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4 q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q127 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q125 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 z.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q7 q12 q8 :); have q123 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 z.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q122 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage (maps z) q17) => have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
        (Rep.reidx q3 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q23 (Rep.reidx q6 q16) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q7 (q16.run i)) q24 (Rep.reidx q8 q16) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run i)) q25 (Rep.reidx q10 q16) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ q17 q26 q18 :); have q120 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q16.stage q22 q20) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q22 _ q20 q27 q21 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q28 :); have q119 := (fun (q30 : Reidx q16.stage)
        (q31 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q30.run i) (q5 (q16.run (q30.run i)))) (q20 (q30.run i))) (q32 : Rep q30.stage K q31) => have q34 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _
        (fun i => q2 (q16.run (q30.run i))) (@Transfer.Prog.models_empty q30.stage) (Rep.reidx (Rep.reidx q3 q16) q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q30.run i))) q34
        (Rep.reidx (Rep.reidx q6 q16) q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q30.run i))) q35 (Rep.reidx (Rep.reidx q8 q16) q30) :); have q37 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q30.run i))) q36 (Rep.reidx (Rep.reidx q10 q16) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i =>
        q17 (q30.run i)) q37 (@Rep.reidx _ q19 _ _ q17 q18 q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run i)) q38 (Rep.reidx q21 q30) :);
        have q40 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q39 :); have q118 := (fun (q41 : Reidx q30.stage) (q42 : (i : ShelfModel.Sample) → Atlas.Land (q17 (q30.run (q41.run i)) (q5 (q16.run
        (q30.run (q41.run i))))) (q20 (q30.run (q41.run i)))) (q43 : Rep q41.stage L q42) => have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q30.run (q41.run i))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q30) q41) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q30.run (q41.run i)))) q44 (Rep.reidx
        (Rep.reidx (Rep.reidx q6 q16) q30) q41) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q30.run (q41.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q30) q41) :);
        have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q16) q30) q41 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run (q30.run (q41.run i)))) q46 q47 :);
        have q49 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q17 (q30.run (q41.run i))) q48 (@Rep.reidx _ q19 _ _ _ (@Rep.reidx _ q19 _ _ q17 q18 q30) q41) :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q49 :); have q117 := (fun (q51 : Reidx q41.stage) (q52 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q30.run (q41.run (q51.run i))) (q5 (q16.run
        (q30.run (q41.run (q51.run i))))))) (q53 : Rep q51.stage c q52) => have q60 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q16) q30) q41) q51 :); have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q16) q30) q41) q51 :);
        have q62 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q16) q30) q41) q51 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q16.run (q30.run (q41.run (q51.run i)))))
        (@Transfer.Prog.models_empty q51.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q30.run (q41.run (q51.run i))))) q63 q61 :);
        have q65 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q7 (q16.run (q30.run (q41.run (q51.run i))))) q64 q60 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ z.bar _ (fun i => q9 (q16.run
        (q30.run (q41.run (q51.run i))))) q65 (Rep.reidx q47 q51) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q17 (q30.run (q41.run (q51.run i)))) q66
        (@Rep.reidx _ q19 _ _ _ (@Rep.reidx _ q19 _ _ _ (@Rep.reidx _ q19 _ _ q17 q18 q30) q41) q51) :); have q68 := (Rep.reidx (Rep.reidx (Rep.reidx q21 q30) q41) q51 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q41.run (q51.run i)))) q67 q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q33 _ K _ (fun i => q31 (q41.run (q51.run i))) q69
        (@Rep.reidx _ q33 _ K _ (@Rep.reidx _ q33 _ K q31 q32 q41) q51) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxLand._proof_1 qi1 z p q22 K L) _ (@Transfer.Prog.models_push _ _ _ q33 q54 L _ _ q70
        (@Rep.reidx _ q33 _ L q42 q43 q51)) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q33 _ (K ⊔ L) _ (fun i => Atlas.landSup (q31 (q41.run (q51.run i))) (q42 (q51.run i))) q70 q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (chip z p) _ c _ q52 q72 q53 :); have q74 := (@Transfer.Prog.models_empty q51.stage :);
        have q75 := (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q73 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q56 _ (fun i => Atlas.len (q31 (q41.run (q51.run i))) (Atlas.landSup (q31 (q41.run (q51.run i))) (q42
        (q51.run i))) (q52 i)) q74 q75 :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q52 q67 q53) :); have q78 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q11 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q52 i)).b) q76 q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q57 _ (fun i => Atlas.len (q31 (q41.run (q51.run i))) (Atlas.landSup (q31 (q41.run (q51.run i)))
        (q42 (q51.run i))) (q52 i) / (Atlas.Chip.cell (q52 i)).b) (@Transfer.Prog.models_empty q51.stage) (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q78) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q4) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ q74 q62) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (NF.dg q4) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q30.run (q41.run
        (q51.run i))))).K)) q74 q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q30.run (q41.run (q51.run i)))) q74 q68 :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
        (hcard._proof_1 q22) _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q81 _ (fun i => Nat.card (q20 (q30.run (q41.run (q51.run i))))) q74 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q81) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q82 _ (fun i => Nat.cast (Nat.card (q20 (q30.run (q41.run (q51.run i)))))) q86 q90 :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q83 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q30.run (q41.run (q51.run i))))).K) * Nat.cast (Nat.card (q20 (q30.run (q41.run (q51.run i)))))) q74
        (Transfer.Prog.rep_read _ _ _ _ _ q84 _ q91) :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q74 q60) :);
        have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q80 _ (fun i => Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run i)))))) q92 q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q83 q80) _ q94 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q30.run (q41.run (q51.run i))))).K) * Nat.cast (Nat.card
        (q20 (q30.run (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run i)))))) q74 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q80 _ (fun i => Nat.cast (q7 (q16.run (q30.run (q41.run
        (q51.run i)))))) q96 q93 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (ent z) q80) _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast
        (Module.finrank ℚ (q2 (q16.run (q30.run (q41.run (q51.run i))))).K) * Nat.cast (Nat.card (q20 (q30.run (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q30.run (q41.run
        (q51.run i)))))) q79 q98 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ q100 _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q52 (@Transfer.Prog.models_push _ _ _ q33 q54 L _ _ q70 (@Rep.reidx _ q33 _ L q42 q43 q51)) q53) :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q101 _ (fun i => Atlas.len (q31 (q41.run (q51.run i))) (q42 (q51.run i)) (q52 i)) q74 q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.freq c) _
        (fun i => (Atlas.Chip.cell (q52 i)).b) q106 q77 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q102 _ (fun i => Atlas.len (q31 (q41.run (q51.run i))) (q42 (q51.run i)) (q52 i) / (Atlas.Chip.cell (q52 i)).b) q74
        (Transfer.Prog.rep_read _ _ _ _ _ q104 _ q107) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q16.run (q30.run (q41.run (q51.run i))))).K) * Nat.cast (Nat.card
        (q20 (q30.run (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run i))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run i)))))) q108 q98 :); have q110 := (Transfer.tr_eq _ _ (density z K (K ⊔ L) c)
        (density z K L c) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q58 _ q99) (Transfer.Prog.rep_read _ _ _ _ _ q103 _ q109) :);
        have q115 : (∀ (q111 : ShelfModel.Sample), Atlas.len (q31 (q41.run (q51.run q111))) (Atlas.landSup (q31 (q41.run (q51.run q111))) (q42 (q51.run q111))) (q52 q111) / (Atlas.Chip.cell (q52 q111)).b / (Nat.cast (Module.finrank ℚ (q2
          (q16.run (q30.run (q41.run (q51.run q111))))).K) * Nat.cast (Nat.card (q20 (q30.run (q41.run (q51.run q111))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run q111))))) * Nat.cast (q7 (q16.run (q30.run (q41.run
          (q51.run q111)))))) = Atlas.len (q31 (q41.run (q51.run q111))) (q42 (q51.run q111)) (q52 q111) / (Atlas.Chip.cell (q52 q111)).b / (Nat.cast (Module.finrank ℚ (q2 (q16.run (q30.run (q41.run (q51.run q111))))).K) * Nat.cast
          (Nat.card (q20 (q30.run (q41.run (q51.run q111))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run q111))))) * Nat.cast (q7 (q16.run (q30.run (q41.run (q51.run q111))))))) := (fun (q111 : ShelfModel.Sample) =>
        let q112 := (q30.run (q41.run (q51.run q111)) :); let q113 := (q16.run q112 :); (@q0 (q2 q113) (q5 q113) (q7 q113) (q9 q113) (q17 q112) (q20 q112) (q31 (q41.run (q51.run q111))) (q42 (q51.run q111)) (q52 q111) :) :);
        (Transfer.doneBase q51.stage _ (Transfer.finish _ _ q110 q115) :) :); (Transfer.discharge _ _ (chip z p) _ _ q50 q117 :) :); (Transfer.discharge _ _ q33 _ _ q40 q118 :) :); (Transfer.discharge _ _ q33 _ _ q29 q119 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16.stage (Type 1) Type) q120 :) :); (Transfer.discharge _ _ q19 _ _ q15 q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q123 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q127 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q129 :)
      exact Transfer.doneClose _ _ q131); clear p density_sup K L c; intro capture p capture capture capture capture K L c)
  simp [Atlas.len,len,rix_sup]

lemma density_prune_on (K L) (h : c ∈ f) :
    z.density K ((z.prune f).send L) c = z.density K L c := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {f : Atlas.Chip (capture_3 p) → Prop} {c : Atlas.Chip (capture_3 p)}, f c → ∀ (capture_4 : Type) (K L : Atlas.Land (capture_3 p) capture_4), Atlas.len K
     (Atlas.Rod.send (Atlas.prune f) L) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = Atlas.len K L c / (Atlas.Chip.cell c).b / (Nat.cast
     (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q12 := fixed ℝ
      let q20 := atlases z
      let q21 := maps z
      let q28 := GermKit.U.standard Type
      let q29 := chip z p
      let q63 := z.L
      let q77 := parcel z p q63
      let q89 := Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q77
        (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q28 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) q63) K
      let q90 := Rod.send (prune z f) L
      have q91 := @density._proof_1 qi1 z p q63 K q90 c
      let q92 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q77 q89 q90) c) q12 q91
      let q93 := q92 / Cell.freq c
      have q94 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q93 (area z)
      have q95 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q92 (Cell.freq c)
      let q120 : (Hy ℝ) := hnatCast z.n
      let q121 := hcard q63
      let q122 : (Hy ℝ) := hnatCast q121
      let q123 := NF.dg q5 * q122
      have q124 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q122
      have q140 := @density._proof_1 qi1 z p q63 K L c
      let q141 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q77 q89 L) c) q12 q140
      let q142 := q141 / Cell.freq c
      have q143 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q142 (area z)
      have q144 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q141 (Cell.freq c)
      have q174 := fun (q1 : ShelfModel.Stage) => have q172 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q170 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q168 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q166 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q165 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
        (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage q21 q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q22 (Rep.reidx q7 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q23
        (Rep.reidx q9 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q24 (Rep.reidx q11 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q18 q25 q19 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q28 _ q29 _ (fun i => Atlas.Chip (q18 i (q6 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (fixed Prop) _ (fun i => Prop) q30
        (@Transfer.tr_std q17.stage Type Prop) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q164 := (fun (q33 : Reidx q17.stage) (q34 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q33.run i) (q6
        (q17.run (q33.run i)))) → Prop) (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx
        (Rep.reidx q3 q17) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q7 q17) q33) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run i))) q37 (Rep.reidx (Rep.reidx q9 q17) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run i))) q38 (Rep.reidx
        (Rep.reidx q11 q17) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run i)) q39 (@Rep.reidx _ q20 _ q21 q18 q19 q33) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q163 := (fun (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q33.run (q42.run i)) (q6 (q17.run (q33.run
        (q42.run i)))))) (q44 : Rep q42.stage c q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q33) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q33) q42) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q33) q42) :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q11 q17) q33) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run (q42.run i))) q49 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q33) q42) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q29 _ (fun i => Atlas.Chip (q18 (q33.run (q42.run i)) (q6 (q17.run (q33.run (q42.run i))))))
        (@Transfer.Prog.models_empty q42.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (fixed Prop) _ (fun i => Prop) q52 (@Transfer.tr_std q42.stage Type Prop) :); have q54 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q29 (fixed Prop)) _ f _ (fun i => q34 (q42.run i)) q53 (@Rep.reidx _ _ _ f q34 q35 q42) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ c _ q43 q54 q44 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 (fixed Prop) f c) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => q34 (q42.run i) (q43 i))
        (@Transfer.Prog.models_empty q42.stage) q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q57 :); have q162 := (fun (q59 : Reidx q42.stage) (q60 : ∀ (i : ShelfModel.Sample), q34 (q42.run (q59.run i)) (q43
        (q59.run i))) => have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q33) q42) q59 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q33) q42) q59 :); have q66 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q33) q42) q59 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run (q42.run (q59.run i))))) q67 q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
        (q17.run (q33.run (q42.run (q59.run i))))) q68 q64 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run (q59.run i))))) q69 (Rep.reidx q48 q59) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run (q42.run (q59.run i)))) q70 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _
        (@Rep.reidx _ q20 _ q21 q18 q19 q33) q42) q59) :); have q160 := (fun (q61 : ShelfModel.Sample → Type) (q62 : Rep q59.stage q63 q61) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ q61 q71 q62 :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q72 :); have q159 := (fun (q74 : Reidx q59.stage) (q75 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q33.run (q42.run (q59.run (q74.run i))))
        (q6 (q17.run (q33.run (q42.run (q59.run (q74.run i))))))) (q61 (q74.run i))) (q76 : Rep q74.stage K q75) => have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run (q59.run
        (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ q4 _ _ _ q66 q74) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run (q42.run (q59.run
        (q74.run i)))))) q78 (Rep.reidx q65 q74) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run (q42.run (q59.run (q74.run i)))))) q79 (Rep.reidx q64 q74) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run (q59.run (q74.run i)))))) q80 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q59) q74) :); have q82 := (Rep.reidx
        (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q33) q42) q59) q74 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18
        (q33.run (q42.run (q59.run (q74.run i))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run i)) q83 (Rep.reidx q62 q74) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q84 :); have q158 := (fun (q86 : Reidx q74.stage) (q87 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q33.run (q42.run (q59.run (q74.run (q86.run i))))) (q6 (q17.run (q33.run (q42.run (q59.run
        (q74.run (q86.run i)))))))) (q61 (q74.run (q86.run i)))) (q88 : Rep q86.stage L q87) => have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))) (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q66 q74) q86) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run
        (q42.run (q59.run (q74.run (q86.run i))))))) q96 (Rep.reidx (Rep.reidx q65 q74) q86) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))) q97 (@Rep.reidx _ _ _ _ _ (Rep.reidx q64 q74) q86) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))) q98
        (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q59) q74) q86) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run (q42.run
        (q59.run (q74.run (q86.run i)))))) q99 (@Rep.reidx _ q20 _ q21 _ q82 q86) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run (q86.run i))) q100 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q77 _ K _ (fun i => q75 (q86.run i)) q101 (@Rep.reidx _ q77 _ K q75 q76 q86) :); have q103 := (Rep.reidx (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q34 q35 q42) q59) q74) q86 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ z.L _ (fun i => q61 (q74.run (q86.run i))) q100 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q34 (q42.run (q59.run (q74.run (q86.run i))))) q104 q103 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
        (@prune._proof_1 qi1 z p f) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run (q86.run i))) q101 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q108 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q63 q63) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
        Type) q28 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q28 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) q63) q63) (prune z f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q6 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))⟩, q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q10 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q18 (q33.run (q42.run (q59.run (q74.run (q86.run i)))))⟩, q61 (q74.run
        (q86.run i))⟩, q61 (q74.run (q86.run i))⟩) (fun i => Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) q107 q106 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q77 _ L _ q87 q108 q88 :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.send._proof_1 qi1 z p q63 q63 (prune z f) L) _ q109 :); have q111 := (@Transfer.Prog.models_push q86.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q77 q89 q90 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q6 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q8 (q17.run (q33.run
        (q42.run (q59.run (q74.run (q86.run i))))))⟩, q10 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q18 (q33.run (q42.run (q59.run (q74.run (q86.run i)))))⟩, q61 (q74.run (q86.run i))⟩, q75 (q86.run i)⟩) (fun i =>
        Atlas.Rod.send (Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) (q87 i)) q102 q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 _ c _ (fun i => q43 (q59.run
        (q74.run (q86.run i)))) q111 (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c q43 q44 q59) q74) q86) :); have q113 := (@Transfer.Prog.models_empty q86.stage :);
        have q114 := (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q112 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q92 _ (fun i => Atlas.len (q75 (q86.run i)) (Atlas.Rod.send (Atlas.prune (q34 (q42.run (q59.run (q74.run
        (q86.run i)))))) (q87 i)) (q43 (q59.run (q74.run (q86.run i))))) q113 q114 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q29 _ c _ (fun i => q43 (q59.run (q74.run (q86.run i)))) q100
        (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c q43 q44 q59) q74) q86) :); have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.freq._proof_1 qi1 z p c) _ q116 :); have q118 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q43 (q59.run (q74.run (q86.run i))))).b) q115 q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q93 _ (fun i => Atlas.len (q75 (q86.run i))
        (Atlas.Rod.send (Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) (q87 i)) (q43 (q59.run (q74.run (q86.run i)))) / (Atlas.Chip.cell (q43 (q59.run (q74.run (q86.run i))))).b) (@Transfer.Prog.models_empty q86.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q95 _ q118) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q113 (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q66 q74) q86)) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))).K)) q113 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run (q86.run i))) q113 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q63) _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q121 _ (fun i => Nat.card (q61 (q74.run (q86.run i)))) q113 q128 :);
        have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q121) _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q122 _ (fun i => Nat.cast (Nat.card (q61 (q74.run
        (q86.run i))))) q126 q130 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q123 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))).K) * Nat.cast (Nat.card (q61
        (q74.run (q86.run i))))) q113 (Transfer.Prog.rep_read _ _ _ _ _ q124 _ q131) :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ q113
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q64 q74) q86)) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q120 _ (fun i => Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i)))))))) q132 q133 :);
        have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q123 q120) _ q134 :); have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run
        (q33.run (q42.run (q59.run (q74.run (q86.run i))))))).K) * Nat.cast (Nat.card (q61 (q74.run (q86.run i)))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i)))))))) q113 q135 :);
        have q137 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q120 _ (fun i => Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i)))))))) q136 q133 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul (ent z) q120) _ q137 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))).K) * Nat.cast (Nat.card (q61 (q74.run (q86.run i)))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i)))))))) q119 q138 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q77 _ L _ q87 q102 q88 :); have q146 := (Rep.reidx (@Rep.reidx _ q29 _ c _
        (@Rep.reidx _ q29 _ c q43 q44 q59) q74) q86 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 _ c _ (fun i => q43 (q59.run (q74.run (q86.run i)))) q145 q146 :);
        have q148 := (Transfer.Prog.rep_read _ _ _ _ _ q140 _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q141 _ (fun i => Atlas.len (q75 (q86.run i)) (q87 i) (q43 (q59.run (q74.run (q86.run i))))) q113 q148 :);
        have q150 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q43 (q59.run (q74.run (q86.run i))))).b) q149 q117 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q142 _
        (fun i => Atlas.len (q75 (q86.run i)) (q87 i) (q43 (q59.run (q74.run (q86.run i)))) / (Atlas.Chip.cell (q43 (q59.run (q74.run (q86.run i))))).b) q113 (Transfer.Prog.rep_read _ _ _ _ _ q144 _ q150) :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))).K) * Nat.cast (Nat.card (q61 (q74.run
        (q86.run i)))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i)))))))) q151 q138 :); have q153 := (Transfer.tr_eq _ _
        (density z K q90 c) (density z K L c) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q139) (Transfer.Prog.rep_read _ _ _ _ _ q143 _ q152) :); have q156 := (fun (q154 : ShelfModel.Sample) => q0 _ _ _ _ (q60 (q74.run (q86.run q154)))
        (q61 (q74.run (q86.run q154))) (q75 (q86.run q154)) (q87 q154) :); (Transfer.doneBase q86.stage _ (Transfer.finish _ _ q153 q156) :) :); (Transfer.discharge _ _ q77 _ _ q85 q158 :) :); (Transfer.discharge _ _ q77 _ _ q73 q159 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage (Type 1) Type) q160 :) :); (Transfer.dischargeProof _ _ _ h _ q58 q162 :) :); (Transfer.discharge _ _ q29 _ _ q41 q163 :) :); (Transfer.discharge _ _
        (Flag z p) _ _ q32 q164 :) :); (Transfer.discharge _ _ q20 _ _ q16 q165 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q168 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q172 :)
      exact Transfer.doneClose _ _ q174); clear p c f density_prune_on K L h; intro capture p capture capture capture f c h capture K L)
  simp [Atlas.len, Atlas.send_apply,Atlas.prune,h]

lemma density_prune_off (K L) (h : c ∉ f) : z.density K ((z.prune f).send L) c = 0 := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {f : Atlas.Chip (capture_3 p) → Prop} {c : Atlas.Chip (capture_3 p)}, ¬f c → ∀ (capture_4 : Type) (K L : Atlas.Land (capture_3 p) capture_4), Atlas.len K
     (Atlas.Rod.send (Atlas.prune f) L) c / (Atlas.Chip.cell c).b / (Nat.cast (Module.finrank ℚ capture.K) * Nat.cast (Nat.card capture_4) * Nat.cast capture_1 * Nat.cast capture_1) = 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q5 := z.k
      let q12 := fixed ℝ
      let q20 := atlases z
      let q21 := maps z
      let q28 := GermKit.U.standard Type
      let q29 := chip z p
      let q63 := z.L
      let q77 := parcel z p q63
      let q89 := Rod.send (prune z f) L
      have q90 := @density._proof_1 qi1 z p q63 K q89 c
      let q91 := Transfer.Prog.read ((ρ : (ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) × Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) (fun ρ => ℝ) (fun ρ => Atlas.len ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push
        ((ρ : (ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) × Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) (fun ρ => Atlas.Chip (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 (Transfer.Prog.push
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q77 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q77 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q28 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) q63) K) q89) c) q12 q90
      let q92 := q91 / Cell.freq c
      have q93 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q92 (area z)
      have q94 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q91 (Cell.freq c)
      let q119 : (Hy ℝ) := hnatCast z.n
      let q120 := hcard q63
      let q121 : (Hy ℝ) := hnatCast q120
      let q122 := NF.dg q5 * q121
      have q123 := @instMulHy._proof_1 ℝ Real.instMul (NF.dg q5) q121
      have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q5 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q157 := (fun (q6 : ShelfModel.Sample → Nat.Primes) (q7 : Rep q1 p q6) => have q155 := (fun (q8 : ShelfModel.Sample → ℕ) (q9 : Rep q1 z.n q8) => have q14 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q8 q13 q9 :); have q153 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q1 z.bar q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ q10 q14 q11 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q15 :); have q152 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q17.run i)) p (q8
        (q17.run i)) (q10 (q17.run i))) (q19 : Rep q17.stage q21 q18) => have q22 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :);
        have q23 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run i)) q22 (Rep.reidx q7 q17) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run i)) q23
        (Rep.reidx q9 q17) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run i)) q24 (Rep.reidx q11 q17) :); have q26 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ q18 q25 q19 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q28 _ q29 _ (fun i => Atlas.Chip (q18 i (q6 (q17.run i)))) (@Transfer.Prog.models_empty q17.stage) q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (fixed Prop) _ (fun i => Prop) q30
        (@Transfer.tr_std q17.stage Type Prop) :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q151 := (fun (q33 : Reidx q17.stage) (q34 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q33.run i) (q6
        (q17.run (q33.run i)))) → Prop) (q35 : Rep q33.stage f q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx
        (Rep.reidx q3 q17) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q7 q17) q33) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run i))) q37 (Rep.reidx (Rep.reidx q9 q17) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run i))) q38 (Rep.reidx
        (Rep.reidx q11 q17) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run i)) q39 (@Rep.reidx _ q20 _ q21 q18 q19 q33) :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q150 := (fun (q42 : Reidx q33.stage) (q43 : (i : ShelfModel.Sample) → Atlas.Chip (q18 (q33.run (q42.run i)) (q6 (q17.run (q33.run
        (q42.run i)))))) (q44 : Rep q42.stage c q43) => have q45 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q33) q42) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run (q42.run i)))) q45 (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q33) q42) :);
        have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run (q42.run i)))) q46 (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q33) q42) :); have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q11 q17) q33) q42 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run i)))) q47 q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run (q42.run i))) q49 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q33) q42) :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q29 _ (fun i => Atlas.Chip (q18 (q33.run (q42.run i)) (q6 (q17.run (q33.run (q42.run i))))))
        (@Transfer.Prog.models_empty q42.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ (fixed Prop) _ (fun i => Prop) q52 (@Transfer.tr_std q42.stage Type Prop) :); have q54 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr q29 (fixed Prop)) _ f _ (fun i => q34 (q42.run i)) q53 (@Rep.reidx _ _ _ f q34 q35 q42) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q29 _ c _ q43 q54 q44 :);
        have q56 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q29 (fixed Prop) f c) _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval f c) _ (fun i => q34 (q42.run i) (q43 i))
        (@Transfer.Prog.models_empty q42.stage) q56 :); have q58 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q57 :); have q148 := (fun (q59 : Reidx q42.stage) (q60 : ∀ (i : ShelfModel.Sample), ¬q34 (q42.run (q59.run i)) (q43
        (q59.run i))) => have q64 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q17) q33) q42) q59 :); have q65 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q17) q33) q42) q59 :); have q66 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q17) q33) q42) q59 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run (q59.run i))))) (@Transfer.Prog.models_empty q59.stage) q66 :);
        have q68 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run (q42.run (q59.run i))))) q67 q65 :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8
        (q17.run (q33.run (q42.run (q59.run i))))) q68 q64 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run (q59.run i))))) q69 (Rep.reidx q48 q59) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run (q42.run (q59.run i)))) q70 (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _
        (@Rep.reidx _ q20 _ q21 q18 q19 q33) q42) q59) :); have q146 := (fun (q61 : ShelfModel.Sample → Type) (q62 : Rep q59.stage q63 q61) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ q61 q71 q62 :);
        have q73 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q72 :); have q145 := (fun (q74 : Reidx q59.stage) (q75 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q33.run (q42.run (q59.run (q74.run i))))
        (q6 (q17.run (q33.run (q42.run (q59.run (q74.run i))))))) (q61 (q74.run i))) (q76 : Rep q74.stage K q75) => have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run (q59.run
        (q74.run i)))))) (@Transfer.Prog.models_empty q74.stage) (@Rep.reidx _ q4 _ _ _ q66 q74) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run (q42.run (q59.run
        (q74.run i)))))) q78 (Rep.reidx q65 q74) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run (q42.run (q59.run (q74.run i)))))) q79 (Rep.reidx q64 q74) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run (q59.run (q74.run i)))))) q80 (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q59) q74) :); have q82 := (Rep.reidx
        (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 _ (@Rep.reidx _ q20 _ q21 q18 q19 q33) q42) q59) q74 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18
        (q33.run (q42.run (q59.run (q74.run i))))) q81 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run i)) q83 (Rep.reidx q62 q74) :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) _ _ q84 :); have q144 := (fun (q86 : Reidx q74.stage) (q87 : (i : ShelfModel.Sample) → Atlas.Land (q18 (q33.run (q42.run (q59.run (q74.run (q86.run i))))) (q6 (q17.run (q33.run (q42.run (q59.run
        (q74.run (q86.run i)))))))) (q61 (q74.run (q86.run i)))) (q88 : Rep q86.stage L q87) => have q95 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))) (@Transfer.Prog.models_empty q86.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q66 q74) q86) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q6 (q17.run (q33.run
        (q42.run (q59.run (q74.run (q86.run i))))))) q95 (Rep.reidx (Rep.reidx q65 q74) q86) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q8 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))) q96 (@Rep.reidx _ _ _ _ _ (Rep.reidx q64 q74) q86) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ z.bar _ (fun i => q10 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))) q97
        (@Rep.reidx _ q12 _ _ _ (@Rep.reidx _ q12 _ _ _ (Rep.reidx q48 q59) q74) q86) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 _ q21 _ (fun i => q18 (q33.run (q42.run
        (q59.run (q74.run (q86.run i)))))) q98 (@Rep.reidx _ q20 _ q21 _ q82 q86) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run (q86.run i))) q99 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q77 _ K _ (fun i => q75 (q86.run i)) q100 (@Rep.reidx _ q77 _ K q75 q76 q86) :); have q102 := (Rep.reidx (@Rep.reidx _ _ _ f _
        (@Rep.reidx _ _ _ f _ (@Rep.reidx _ _ _ f q34 q35 q42) q59) q74) q86 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ z.L _ (fun i => q61 (q74.run (q86.run i))) q99 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q104 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Flag z p) _ f _ (fun i => q34 (q42.run (q59.run (q74.run (q86.run i))))) q103 q102 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
        (@prune._proof_1 qi1 z p f) _ q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run (q86.run i))) q100 (Rep.reidx (Rep.reidx q62 q74) q86) :);
        have q107 := (@Transfer.Prog.models_push q86.stage ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Type) (fun ρ => Atlas.Rod
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) (rods z p q63 q63) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ =>
        Type) q28 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q28 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) q63) q63) (prune z f) (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q6 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))⟩, q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q10 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q18 (q33.run (q42.run (q59.run (q74.run (q86.run i)))))⟩, q61 (q74.run
        (q86.run i))⟩, q61 (q74.run (q86.run i))⟩) (fun i => Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) q106 q105 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Land
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2) q77 _ L _ q87 q107 q88 :); have q109 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.send._proof_1 qi1 z p q63 q63 (prune z f) L) _ q108 :); have q110 := (@Transfer.Prog.models_push q86.stage
        ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × Atlas.Land (ρ.1.2 ρ.1.1.1.1.2) ρ.2) (fun ρ => Atlas.Land
        (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2) q77 (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) (fun ρ => Atlas.Land
        (ρ.1.2 ρ.1.1.1.1.2) ρ.2) q77 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type) q28 (Transfer.Prog.push
        ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q20 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) q12
        (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ =>
        StationField) q4 Transfer.Prog.empty q5) p) z.n) z.bar) q21) q63) K) q89 (fun i => ⟨⟨⟨⟨⟨⟨⟨PUnit.unit, q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q6 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))⟩, q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q10 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))⟩, q18 (q33.run (q42.run (q59.run (q74.run (q86.run i)))))⟩, q61 (q74.run
        (q86.run i))⟩, q75 (q86.run i)⟩) (fun i => Atlas.Rod.send (Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) (q87 i)) q101 q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2)) q29 _ c _ (fun i => q43 (q59.run (q74.run (q86.run i)))) q110 (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c q43 q44 q59) q74) q86) :);
        have q112 := (@Transfer.Prog.models_empty q86.stage :); have q113 := (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q111 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q91 _ (fun i => Atlas.len (q75 (q86.run i))
        (Atlas.Rod.send (Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) (q87 i)) (q43 (q59.run (q74.run (q86.run i))))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q29 _ c _
        (fun i => q43 (q59.run (q74.run (q86.run i)))) q99 (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c _ (@Rep.reidx _ q29 _ c q43 q44 q59) q74) q86) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Cell.freq._proof_1 qi1 z p c) _ q115 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (Cell.freq c) _ (fun i => (Atlas.Chip.cell (q43 (q59.run (q74.run (q86.run i))))).b) q114 q116 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q92 _ (fun i => Atlas.len (q75 (q86.run i)) (Atlas.Rod.send (Atlas.prune (q34 (q42.run (q59.run (q74.run (q86.run i)))))) (q87 i)) (q43 (q59.run (q74.run
        (q86.run i)))) / (Atlas.Chip.cell (q43 (q59.run (q74.run (q86.run i))))).b) (@Transfer.Prog.models_empty q86.stage) (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q117) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (NF.dg._proof_1 q5) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q5 _ _ q112 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q66 q74) q86)) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (NF.dg q5) _ (fun i =>
        Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))).K)) q112 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q28 _ q63 _ (fun i => q61 (q74.run (q86.run i))) q112
        (Rep.reidx (Rep.reidx q62 q74) q86) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q63) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q120 _ (fun i => Nat.card (q61 (q74.run
        (q86.run i)))) q112 q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q120) _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q121 _ (fun i => Nat.cast (Nat.card
        (q61 (q74.run (q86.run i))))) q125 q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q122 _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))).K) * Nat.cast
        (Nat.card (q61 (q74.run (q86.run i))))) q112 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q130) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast z.n) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ q112 (@Rep.reidx _ _ _ _ _ (Rep.reidx q64 q74) q86)) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q119 _ (fun i => Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i)))))))) q131 q132 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q122 q119) _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (ent z) _ (fun i => Nat.cast
        (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))).K) * Nat.cast (Nat.card (q61 (q74.run (q86.run i)))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i)))))))) q112 q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q119 _ (fun i => Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i)))))))) q135 q132 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul (ent z) q119) _ q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (area z) _ (fun i => Nat.cast (Module.finrank ℚ (q2 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i))))))).K) * Nat.cast (Nat.card (q61 (q74.run (q86.run i)))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run (q86.run i))))))) * Nat.cast (q8 (q17.run (q33.run (q42.run (q59.run (q74.run
        (q86.run i)))))))) q118 q137 :); have q139 := (Transfer.tr_eq _ _ (density z K q89 c) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q93 _ q138) (@Transfer.tr_std q86.stage ℝ 0) :); have q142 := (fun (q140 : ShelfModel.Sample) =>
        q0 _ _ _ _ (q60 (q74.run (q86.run q140))) (q61 (q74.run (q86.run q140))) (q75 (q86.run q140)) (q87 q140) :); (Transfer.doneBase q86.stage _ (Transfer.finish _ _ q139 q142) :) :); (Transfer.discharge _ _ q77 _ _ q85 q144 :) :);
        (Transfer.discharge _ _ q77 _ _ q73 q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q59.stage (Type 1) Type) q146 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not (c ∈ f) _ q58) q148 :) :);
        (Transfer.discharge _ _ q29 _ _ q41 q150 :) :); (Transfer.discharge _ _ (Flag z p) _ _ q32 q151 :) :); (Transfer.discharge _ _ q20 _ _ q16 q152 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q153 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q155 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q157 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q159 :)
      exact Transfer.doneClose _ _ q161); clear p c f density_prune_off K L h; intro capture p capture capture capture f c h capture K L)
  rw [Atlas.len, c.P.len_zero (by simp [Atlas.send_apply, Atlas.prune,h]),zero_div,zero_div]

/-- Film base. -/
abbrev stock : z.soil p := z.raise z.earth
/-- Film end (universal). -/
abbrev tailstock : z.soil p := z.raise (z.stroke 4 ◃ z.earth)
/-- Film end on restricted stock. -/
abbrev rim (j : ℕˢ) : z.soil p := z.raise (z.wall j 4)
lemma raise_send {r : z.Pen p} {K L}
    (h : r.Sends z.sea z.sea) (k : r.Sends K L) : r.Sends (z.raise K) (z.raise L) :=
  (h.to le_sup_left).sup (((z.stroke 2).sends _ _ _ |>.mpr k).to le_sup_right)

end Params
end OAI.NumberTheory.RankCircuits.Square
