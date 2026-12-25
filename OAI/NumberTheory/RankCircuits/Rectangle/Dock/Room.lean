-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Cabin
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Fog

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

namespace Chip
variable {A} (c : A.Chip)

def Lit (s : Stamp) := c.i ∈ A.g.active s.toBand

/-- Shift if relevant (clamped). -/
def index (s : Stamp) : Shift A.J :=
  ⟨min (A.g.lap s.toBand c.i) A.J,min_le_right ..⟩

open Classical in
def room (s : Stamp) : Cabin c.P := ⟨c.index s, if c.Lit s then s.m n else 0⟩

def freq (s) := rho p (c.room s).j * c.cell.b

lemma freq_pos (s) : 0 < c.freq s := mul_pos (rho_pos ..) c.cell.pos'

lemma slim (p) (s : Stamp) : Slim p s.toBand := slim_two p s.b_le

variable {c} {s t : Stamp}

lemma fog_lit : A.Fog s.a s.b c ↔ c.Lit s := fog_band s.toBand

lemma room_on (h : c.Lit s) : (c.room s).m = s.m n := if_pos h

lemma room_off (h : ¬ c.Lit s) : (c.room s).m = 0 := if_neg h

lemma slot_lap (h : c.Lit s) (l : s.b ≤ b) :
    ((c.room s).j : ℤ) = A.g.lap s.toBand c.i :=
  min_eq_left ((Mesh.lap_at h).bound (l.trans A.window))

lemma at_slot (h : c.Lit s) (l : s.b ≤ b) : A.g.At s.toBand c.i (c.room s).j := by
  rw [slot_lap h l]; exact Mesh.lap_at h


lemma freq_lit (h : c.Lit s) (l : s.b ≤ b) : s.a < c.freq s ∧ c.freq s < s.b :=
  ⟨(at_slot h l).left.trans (mul_lt_mul_of_pos_left c.cell.lt (rho_pos ..)),(at_slot h l).right⟩

lemma room_bound (c : A.Chip) (s) : (c.room s).m ≤ s.m n := by
  by_cases h : c.Lit s
  · exact (room_on h).le
  · rw [room_off h]; exact Nat.zero_le _

lemma lap_of_sub (l : t ≤ s) (h : c.Lit t) :
    A.g.lap s.toBand c.i = A.g.lap t.toBand c.i :=
  ((Mesh.lap_at h).mono l.1).lap (slim ..)

lemma room_part (c : A.Chip) (l : t ≤ s) : (c.room t).Part (c.room s) := by
  by_cases h : c.Lit t
  · right
    constructor
    · apply Subtype.ext; simp [room,index,lap_of_sub l h]
    · rw [room_on h, room_on (A.g.active_mono l.1 h)]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left l.2 (by positivity))
  · exact Or.inl (room_off h)

lemma fog_of_sub (l : t ≤ s) (h : c.Lit t) (x) :
    A.Fog s.a x c ↔ A.Fog t.a x c := by
  rw [fog_prefix (slim ..) (A.g.active_mono l.1 h),fog_prefix (slim ..) h,lap_of_sub l h]

end Chip

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

namespace Cell
variable {z}

def Lit (c : z.Cell p) (s : Slot) := Transfer.Prog.readProp ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × Stamp) (fun ρ => Atlas.Chip.Lit (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) s)

def pitch (c : z.Cell p) (s : Slot) := Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × Stamp) (fun ρ => ℝ) (fun ρ => Atlas.Chip.freq (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) s) (fixed ℝ) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q42 := (fun (q6 : ShelfModel.Sample → ℕ)
                                              (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q40 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q39 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8
                                              (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                              (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :);
                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                              (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                              (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q38 := (fun (q23 : Reidx q14.stage)
                                              (q24 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q23.run i) (q4 (q14.run (q23.run i))))) (q25 : Rep q23.stage c q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q5 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
                                              (q14.run (q23.run i))) q29 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q30 (Rep.reidx
                                              (Rep.reidx q9 q14) q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q23.run i)) q31
                                              (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q24 q32 q25 :); have q36 := (fun
                                              (q26 : ShelfModel.Sample → Stamp) (q27 : Rep q23.stage s q26) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q26 q33 q27 :); have q35 := (Transfer.Prog.fits _
                                              (fun ρ => ℝ) (fun ρ => Atlas.Chip.freq ρ.1.2 ρ.2) _ (fixed ℝ) _ q34 (@Transfer.tr_std q23.stage Type ℝ) :); (Transfer.doneBase q23.stage _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q23.stage Type Stamp) q36 :) :); (Transfer.discharge _ _ (chip z p) _ _ q22 q38 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 Type ℝ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 Type Nat.Primes) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q46 :)
                                            exact Transfer.doneClose _ _ q48))

set_option maxHeartbeats 4000000 in
def panes (c : z.Cell p) (s : Slot) := Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × Stamp) (fun ρ => ℕ) (fun ρ => (Atlas.Chip.room (delta% (delta% ρ.1).2) (delta% ρ.2)).m) (Transfer.Prog.push
  ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) s) (fixed ℕ) (by
                                           (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q42 := (fun (q6 : ShelfModel.Sample → ℕ)
                                              (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q40 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                              have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                              (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q39 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8
                                              (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i))
                                              (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :);
                                              have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                              (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                              (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q38 := (fun (q23 : Reidx q14.stage)
                                              (q24 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q23.run i) (q4 (q14.run (q23.run i))))) (q25 : Rep q23.stage c q24) => have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                              (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                              Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q5 q14) q23) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6
                                              (q14.run (q23.run i))) q29 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q30 (Rep.reidx
                                              (Rep.reidx q9 q14) q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q23.run i)) q31
                                              (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q24 q32 q25 :); have q36 := (fun
                                              (q26 : ShelfModel.Sample → Stamp) (q27 : Rep q23.stage s q26) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q26 q33 q27 :); have q35 := (Transfer.Prog.fits _
                                              (fun ρ => ℕ) (fun ρ => (Atlas.Chip.room ρ.1.2 ρ.2).m) _ (fixed ℕ) _ q34 (@Transfer.tr_std q23.stage Type ℕ) :); (Transfer.doneBase q23.stage _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q23.stage Type Stamp) q36 :) :); (Transfer.discharge _ _ (chip z p) _ _ q22 q38 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 Type ℝ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                              (@Transfer.tr_std q1 Type Nat.Primes) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q46 :)
                                            exact Transfer.doneClose _ _ q48))

lemma pitch_pos (c : z.Cell p) (s) : 0 < c.pitch s := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) (c : Atlas.Chip (capture_3 p)) (s : Stamp), 0 < Atlas.Chip.freq c s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      have q78 := fun (q31 : ShelfModel.Stage) => have q76 := (fun (q32 : ShelfModel.Sample → StationField) (q33 : Rep q31 z.k q32) => have q40 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q32
        (@Transfer.Prog.models_empty q31) q33 :); have q74 := (fun (q34 : ShelfModel.Sample → Nat.Primes) (q35 : Rep q31 p q34) => have q72 := (fun (q36 : ShelfModel.Sample → ℕ) (q37 : Rep q31 z.n q36) =>
        have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q36 q40 q37 :); have q70 := (fun (q38 : ShelfModel.Sample → ℝ) (q39 : Rep q31 z.bar q38) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q38 q41 q39 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q42 :); have q69 := (fun (q44 : Reidx q31)
        (q45 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q32 (q44.run i)) p (q36 (q44.run i)) (q38 (q44.run i))) (q46 : Rep q44.stage (maps z) q45) => have q47 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q32 (q44.run i)) (@Transfer.Prog.models_empty q44.stage) (Rep.reidx q33 q44) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run i)) q47
        (Rep.reidx q35 q44) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q36 (q44.run i)) q48 (Rep.reidx q37 q44) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38
        (q44.run i)) q49 (Rep.reidx q39 q44) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q45 q50 q46 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q51 :); have q68 := (fun (q53 : Reidx q44.stage) (q54 : (i : ShelfModel.Sample) → Atlas.Chip (q45 (q53.run i) (q34 (q44.run (q53.run i))))) (q55 : Rep q53.stage c q54) =>
        have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q32 (q44.run (q53.run i))) (@Transfer.Prog.models_empty q53.stage) (Rep.reidx (Rep.reidx q33 q44) q53) :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q34 (q44.run (q53.run i))) q58 (Rep.reidx (Rep.reidx q35 q44) q53) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q36 (q44.run (q53.run i))) q59 (Rep.reidx (Rep.reidx q37 q44) q53) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q38 (q44.run (q53.run i))) q60 (Rep.reidx (Rep.reidx q39 q44) q53) :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q45 (q53.run i)) q61 (@Rep.reidx _ q18 _ _ q45 q46 q53) :); have q63 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q54 q62 q55 :); have q66 := (fun (q56 : ShelfModel.Sample → Stamp) (q57 : Rep q53.stage s q56) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ q56 q63 q57 :); have q65 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.Chip.freq ρ.1.2 ρ.2) _ q10 _ q64 (@Transfer.tr_std q53.stage Type ℝ) :); (Transfer.doneBase q53.stage _ q65 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q53.stage Type Stamp) q66 :) :); (Transfer.discharge _ _ (chip z p) _ _ q52 q68 :) :); (Transfer.discharge _ _ q18 _ _ q43 q69 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q31 Type ℝ) q70 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type ℕ) q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 Type Nat.Primes) q74 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31 (Type 1) StationField) q76 :)
      have q106 := fun (q1 : ShelfModel.Stage) => have q104 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q102 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q100 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q98 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q97 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q19 (Rep.reidx q5 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q20 (Rep.reidx q7 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q21 (Rep.reidx q9 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q16 q22 q17 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q96 := (fun (q25 : Reidx q15.stage)
        (q26 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q25.run i) (q4 (q15.run (q25.run i))))) (q27 : Rep q25.stage c q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ 0 _ (fun i => 0)
        (@Transfer.Prog.models_empty q25.stage) (@Transfer.tr_std q25.stage ℝ 0) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q25.run i)))
        (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q15) q25) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q25.run i))) q79 (Rep.reidx
        (Rep.reidx q5 q15) q25) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q25.run i))) q80 (Rep.reidx (Rep.reidx q7 q15) q25) :); have q82 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q25.run i))) q81 (Rep.reidx (Rep.reidx q9 q15) q25) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16
        (q25.run i)) q82 (@Rep.reidx _ q18 _ _ q16 q17 q25) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q26 q83 q27 :); have q94 := (fun (q28 : ShelfModel.Sample → Stamp)
        (q29 : Rep q25.stage s q28) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q28 q84 q29 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (pitch c s) _ (fun i => Atlas.Chip.freq (q26 i) (q28 i)) q30 q86 :); have q88 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q87 :);
        have q92 : (∀ (q89 : ShelfModel.Sample), 0 < Atlas.Chip.freq (q26 q89) (q28 q89)) := (fun (q89 : ShelfModel.Sample) => let q90 := (q15.run (q25.run q89) :); (@q0 (q2 q90) (q4 q90) (q6 q90) (q8 q90) (q16 (q25.run q89)) (q26 q89)
        (q28 q89) :) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q88 q92) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type Stamp) q94 :) :); (Transfer.discharge _ _ (chip z p) _ _ q24 q96 :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q100 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q104 :)
      exact Transfer.doneClose _ _ q106); clear p pitch_pos c s; intro capture p capture capture capture c s); exact c.freq_pos s

variable {c : z.Cell p} {s t : Slot}

lemma Lit.panes (h : c.Lit s) : c.panes s = s.m z.n := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {c : Atlas.Chip (capture_3 p)} {s : Stamp}, Atlas.Chip.Lit c s → (Atlas.Chip.room c s).m = Stamp.m s capture_1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      have q86 := fun (q39 : ShelfModel.Stage) => have q84 := (fun (q40 : ShelfModel.Sample → StationField) (q41 : Rep q39 z.k q40) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q82 := (fun (q42 : ShelfModel.Sample → Nat.Primes) (q43 : Rep q39 p q42) => have q80 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q39 z.n q44) =>
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q44 q48 q45 :); have q78 := (fun (q46 : ShelfModel.Sample → ℝ) (q47 : Rep q39 z.bar q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q50 :); have q77 := (fun (q52 : Reidx q39)
        (q53 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q40 (q52.run i)) p (q44 (q52.run i)) (q46 (q52.run i))) (q54 : Rep q52.stage (maps z) q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q40 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q41 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q42 (q52.run i)) q55
        (Rep.reidx q43 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q44 (q52.run i)) q56 (Rep.reidx q45 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q46 (q52.run i)) q57 (Rep.reidx q47 q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q53 q58 q54 :); have q60 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q59 :); have q76 := (fun (q61 : Reidx q52.stage) (q62 : (i : ShelfModel.Sample) → Atlas.Chip (q53 (q61.run i) (q42 (q52.run (q61.run i))))) (q63 : Rep q61.stage c q62) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q40 (q52.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q41 q52) q61) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q42 (q52.run (q61.run i))) q66 (Rep.reidx (Rep.reidx q43 q52) q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q44 (q52.run (q61.run i))) q67 (Rep.reidx (Rep.reidx q45 q52) q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q46 (q52.run (q61.run i))) q68 (Rep.reidx
        (Rep.reidx q47 q52) q61) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q53 (q61.run i)) q69 (@Rep.reidx _ q17 _ _ q53 q54 q61) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q62 q70 q63 :); have q74 := (fun (q64 : ShelfModel.Sample → Stamp) (q65 : Rep q61.stage s q64) =>
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q64 q71 q65 :); have q73 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (Atlas.Chip.room ρ.1.2 ρ.2).m) _ (fixed ℕ) _ q72
        (@Transfer.tr_std q61.stage Type ℕ) :); (Transfer.doneBase q61.stage _ q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage Type Stamp) q74 :) :); (Transfer.discharge _ _ (chip z p) _ _ q60 q76 :) :);
        (Transfer.discharge _ _ q17 _ _ q51 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℕ) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Nat.Primes) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 1) StationField) q84 :)
      have q113 := fun (q1 : ShelfModel.Stage) => have q111 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q109 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q107 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q105 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q104 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q18 (Rep.reidx q5 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q19 (Rep.reidx q7 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q20 (Rep.reidx q9 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q21 q16 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q103 := (fun (q24 : Reidx q14.stage)
        (q25 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q24.run i) (q4 (q14.run (q24.run i))))) (q26 : Rep q24.stage c q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
        (q14.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q14) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q24.run i))) q29 (Rep.reidx
        (Rep.reidx q5 q14) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q24.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q24.run i))) q31 (Rep.reidx (Rep.reidx q9 q14) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15
        (q24.run i)) q32 (@Rep.reidx _ q17 _ _ q15 q16 q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q25 q33 q26 :); have q101 := (fun (q27 : ShelfModel.Sample → Stamp)
        (q28 : Rep q24.stage s q27) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q27 q34 q28 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q35 :); have q100 := (fun
        (q37 : Reidx q24.stage) (q38 : ∀ (i : ShelfModel.Sample), Atlas.Chip.Lit (q25 (q37.run i)) (q27 (q37.run i))) => have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run
        (q24.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q24) q37) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q24.run
        (q37.run i)))) q87 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q24) q37) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q24.run (q37.run i)))) q88 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q14) q24) q37) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q24.run (q37.run i)))) q89 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q24) q37) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q24.run (q37.run i))) q90 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q24) q37) :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ (fun i => q25 (q37.run i)) q91 (@Rep.reidx _ _ _ c q25 q26 q37) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ (fun i => q27 (q37.run i)) q92 (Rep.reidx q28 q37) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q93 :); have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.m._proof_1 s z.n) _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q37.stage) (Rep.reidx q28 q37)) (Rep.reidx (Rep.reidx (Rep.reidx q7 q14) q24) q37)) :);
        have q96 := (Transfer.tr_eq _ _ (Cell.panes c s) (Slot.m s z.n) _ _ q94 q95 :); have q98 := (fun (q97 : ShelfModel.Sample) => q0 _ _ _ _ (q38 q97) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q96 q98) :) :);
        (Transfer.dischargeProof _ _ _ h _ q36 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type Stamp) q101 :) :); (Transfer.discharge _ _ (chip z p) _ _ q23 q103 :) :);
        (Transfer.discharge _ _ q17 _ _ q13 q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q107 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q111 :)
      exact Transfer.doneClose _ _ q113); clear p c s panes h; intro capture p capture capture capture c s h); exact Atlas.Chip.room_on h

lemma panes_off (h : ¬ c.Lit s) : c.panes s = 0 := by
  (suffices q0 : ∀ (capture : StationField), ∀ {x8 : Nat.Primes}, ∀ (x9 : ℕ), ∀ (x10 : ℝ), ∀ (x11 : (p : Nat.Primes) → Atlas capture p x9 x10), ∀ {x12 : Atlas.Chip (x11 x8)}, ∀ {x13 : Stamp}, (¬Atlas.Chip.Lit x12 x13) → @Eq ℕ
     ((Atlas.Chip.room x12 x13).m) (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q17 := atlases z
      have q86 := fun (q39 : ShelfModel.Stage) => have q84 := (fun (q40 : ShelfModel.Sample → StationField) (q41 : Rep q39 z.k q40) => have q48 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q40
        (@Transfer.Prog.models_empty q39) q41 :); have q82 := (fun (q42 : ShelfModel.Sample → Nat.Primes) (q43 : Rep q39 p q42) => have q80 := (fun (q44 : ShelfModel.Sample → ℕ) (q45 : Rep q39 z.n q44) =>
        have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q44 q48 q45 :); have q78 := (fun (q46 : ShelfModel.Sample → ℝ) (q47 : Rep q39 z.bar q46) => have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ q46 q49 q47 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q50 :); have q77 := (fun (q52 : Reidx q39)
        (q53 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q40 (q52.run i)) p (q44 (q52.run i)) (q46 (q52.run i))) (q54 : Rep q52.stage (maps z) q53) => have q55 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q40 (q52.run i)) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q41 q52) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q42 (q52.run i)) q55
        (Rep.reidx q43 q52) :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q44 (q52.run i)) q56 (Rep.reidx q45 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _
        (fun i => q46 (q52.run i)) q57 (Rep.reidx q47 q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q53 q58 q54 :); have q60 := (Transfer.Prog.rep_readType _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q59 :); have q76 := (fun (q61 : Reidx q52.stage) (q62 : (i : ShelfModel.Sample) → Atlas.Chip (q53 (q61.run i) (q42 (q52.run (q61.run i))))) (q63 : Rep q61.stage c q62) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q40 (q52.run (q61.run i))) (@Transfer.Prog.models_empty q61.stage) (Rep.reidx (Rep.reidx q41 q52) q61) :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q42 (q52.run (q61.run i))) q66 (Rep.reidx (Rep.reidx q43 q52) q61) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q44 (q52.run (q61.run i))) q67 (Rep.reidx (Rep.reidx q45 q52) q61) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q46 (q52.run (q61.run i))) q68 (Rep.reidx
        (Rep.reidx q47 q52) q61) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q53 (q61.run i)) q69 (@Rep.reidx _ q17 _ _ q53 q54 q61) :);
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q62 q70 q63 :); have q74 := (fun (q64 : ShelfModel.Sample → Stamp) (q65 : Rep q61.stage s q64) =>
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q64 q71 q65 :); have q73 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => (Atlas.Chip.room ρ.1.2 ρ.2).m) _ (fixed ℕ) _ q72
        (@Transfer.tr_std q61.stage Type ℕ) :); (Transfer.doneBase q61.stage _ q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q61.stage Type Stamp) q74 :) :); (Transfer.discharge _ _ (chip z p) _ _ q60 q76 :) :);
        (Transfer.discharge _ _ q17 _ _ q51 q77 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℝ) q78 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type ℕ) q80 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 Type Nat.Primes) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q39 (Type 1) StationField) q84 :)
      have q113 := fun (q1 : ShelfModel.Stage) => have q111 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q109 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q107 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q105 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q104 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q18 (Rep.reidx q5 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q19 (Rep.reidx q7 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q20 (Rep.reidx q9 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ q15 q21 q16 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q103 := (fun (q24 : Reidx q14.stage)
        (q25 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q24.run i) (q4 (q14.run (q24.run i))))) (q26 : Rep q24.stage c q25) => have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
        (q14.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q14) q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q24.run i))) q29 (Rep.reidx
        (Rep.reidx q5 q14) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q24.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q24.run i))) q31 (Rep.reidx (Rep.reidx q9 q14) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15
        (q24.run i)) q32 (@Rep.reidx _ q17 _ _ q15 q16 q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q25 q33 q26 :); have q101 := (fun (q27 : ShelfModel.Sample → Stamp)
        (q28 : Rep q24.stage s q27) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q27 q34 q28 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q35 :); have q99 := (fun
        (q37 : Reidx q24.stage) (q38 : ∀ (i : ShelfModel.Sample), ¬Atlas.Chip.Lit (q25 (q37.run i)) (q27 (q37.run i))) => have q87 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run
        (q24.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q24) q37) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q24.run
        (q37.run i)))) q87 (Rep.reidx (Rep.reidx (Rep.reidx q5 q14) q24) q37) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q24.run (q37.run i)))) q88 (Rep.reidx (Rep.reidx
        (Rep.reidx q7 q14) q24) q37) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q24.run (q37.run i)))) q89 (Rep.reidx (Rep.reidx (Rep.reidx q9 q14) q24) q37) :);
        have q91 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q17 _ (maps z) _ (fun i => q15 (q24.run (q37.run i))) q90 (@Rep.reidx _ q17 _ _ _ (@Rep.reidx _ q17 _ _ q15 q16 q24) q37) :);
        have q92 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ (fun i => q25 (q37.run i)) q91 (@Rep.reidx _ _ _ c q25 q26 q37) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ (fun i => q27 (q37.run i)) q92 (Rep.reidx q28 q37) :); have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q93 :); have q95 := (Transfer.tr_eq _ _ (panes c s) _ _ _ q94
        (@Transfer.tr_std q37.stage ℕ 0) :); have q97 := (fun (q96 : ShelfModel.Sample) => q0 _ _ _ _ (q38 q96) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q95 q97) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not
        (Lit c s) _ q36) q99 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type Stamp) q101 :) :); (Transfer.discharge _ _ (chip z p) _ _ q23 q103 :) :); (Transfer.discharge _ _ q17 _ _ q13 q104 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q107 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type Nat.Primes) q109 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q111 :)
      exact Transfer.doneClose _ _ q113); clear p c s panes_off h; intro capture p capture capture capture c s h); exact Atlas.Chip.room_off h

lemma Lit.pitch (h : c.Lit s) (hs : z.Live s) :
    s.a < c.pitch s ∧ c.pitch s < s.b := by
  have l : s.b ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.bar
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.two q4
                              let q6 := Tropic.Step.one q4
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q8 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                              have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                   (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 2 (Tropic.Step.cost q4 (slotCap z)) 11 rfl rfl
                              have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                              have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                              have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q9 q11)
                              have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (slotCap z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                              have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 3 (slotCap z) 11 rfl rfl
                              have q15 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                              have q16 := Tropic.Mag.weak _ _ _ q5 _ _ q14 _ _ q9 (Tropic.Step.cost_lb q4 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q13) q15
                              have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) _ _
                                (@Tropic.spot_intro q4 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 10 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 _ 9 _ 11 rfl rfl)
                                (@Tropic.Op.subRow q4 _ _))
                              have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 8 (Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) 11 rfl rfl
                              have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 10 (Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)) 11 rfl rfl
                              have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z))) (Tropic.Op.leSub q4 (HB.b (Slot.I s)) (slotCap z)) (@And.left _ _ hs)
                              have q28 := And.right (And.right (Settings.gaps z.toSettings))
                              have q29 := @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (And.left q28)
                              have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) q2 q6) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                              have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (slotCap z) (floorWide z) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                              have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (floorWide z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                              have q39 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 4 (floorWide z) 11 rfl rfl
                              have q40 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 5 (Tropic.Step.cost q4 (floorWide z)) 11 rfl rfl
                              have q41 := Tropic.Mag.weak _ _ _ q5 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q4 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q38) q15
                              have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q10)) _ q41
                              have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q42
                              have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q37 q8 _ q43 (@Tropic.checked q4 _ _ 11 rfl rfl)
                              have q45 := @Iff.mp _ (¬Tropic.Cmp q4 (floorWide z) (Scale.v (d z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                              have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                              have q47 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 6 (Scale.v (d z)) 11 rfl rfl
                              have q48 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I s)) (slotCap z)))) }) 7 (Tropic.Step.cost q4 (Scale.v (d z))) 11 rfl rfl
                              have q49 := Tropic.Mag.weak _ _ _ q5 _ _ q47 _ _ q48 (Tropic.Step.cost_lb q4 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q46) q15
                              have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ q49
                              have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q50
                              have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) q45 q8 _ q51 (@Tropic.checked q4 _ _ 11 rfl rfl)
                              have q54 := fun (q1 : ¬Slot.b s ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                (@Tropic.Step.sign_cover q4 _ q19)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 (Classical.byContradiction q21) :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q18)
                                (Tropic.Pack.spot (Nat.pow 11 8)) q23 :); have q31 := (fun (q17 : ¬Tropic.Promo q4 true q2 (slotCap z)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26) :); (Tropic.Lin.finish q4
                                ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z)) (Tropic.fork q4 3 (fun h => slotCap z)
                                     fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z))))
                                (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) true q2 true (Tropic.Pack.spot
                                (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                                (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :);
                                have q34 := (Tropic.Mag.weak _ _ _ q5 _ _ (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) _ _ q14 q32 (Tropic.Step.cmp_z _ _ _ _ q33) q15 :); have q35 := (Tropic.Mag.plus _ _ _ _ q12 _
                                (Tropic.Mag.plus _ _ _ _ q16 _ q34) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                (@And.right _ _ (@gaps_d z))) q8 _ q35 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q44) q52 :); (Tropic.Mag.finish _ _ q53 :)
                              exact Classical.byContradiction q54)
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {c : Atlas.Chip (capture_3 p)} {s : Stamp}, Atlas.Chip.Lit c s → s.b ≤ capture_2 → s.a < Atlas.Chip.freq c s ∧ Atlas.Chip.freq c s < s.b from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q18 := atlases z
      have q99 := fun (q52 : ShelfModel.Stage) => have q97 := (fun (q53 : ShelfModel.Sample → StationField) (q54 : Rep q52 z.k q53) => have q61 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q53
        (@Transfer.Prog.models_empty q52) q54 :); have q95 := (fun (q55 : ShelfModel.Sample → Nat.Primes) (q56 : Rep q52 p q55) => have q93 := (fun (q57 : ShelfModel.Sample → ℕ) (q58 : Rep q52 z.n q57) =>
        have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q57 q61 q58 :); have q91 := (fun (q59 : ShelfModel.Sample → ℝ) (q60 : Rep q52 z.bar q59) => have q63 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ q59 q62 q60 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q63 :); have q90 := (fun (q65 : Reidx q52)
        (q66 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q53 (q65.run i)) p (q57 (q65.run i)) (q59 (q65.run i))) (q67 : Rep q65.stage (maps z) q66) => have q68 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ z.k _ (fun i => q53 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q54 q65) :); have q69 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run i)) q68
        (Rep.reidx q56 q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q57 (q65.run i)) q69 (Rep.reidx q58 q65) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q59
        (q65.run i)) q70 (Rep.reidx q60 q65) :); have q72 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q66 q71 q67 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q72 :); have q89 := (fun (q74 : Reidx q65.stage) (q75 : (i : ShelfModel.Sample) → Atlas.Chip (q66 (q74.run i) (q55 (q65.run (q74.run i))))) (q76 : Rep q74.stage c q75) =>
        have q79 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q53 (q65.run (q74.run i))) (@Transfer.Prog.models_empty q74.stage) (Rep.reidx (Rep.reidx q54 q65) q74) :);
        have q80 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q55 (q65.run (q74.run i))) q79 (Rep.reidx (Rep.reidx q56 q65) q74) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q57 (q65.run (q74.run i))) q80 (Rep.reidx (Rep.reidx q58 q65) q74) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q59 (q65.run (q74.run i))) q81 (Rep.reidx (Rep.reidx q60 q65) q74) :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q66 (q74.run i)) q82 (@Rep.reidx _ q18 _ _ q66 q67 q74) :); have q84 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q75 q83 q76 :); have q87 := (fun (q77 : ShelfModel.Sample → Stamp) (q78 : Rep q74.stage s q77) => have q85 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ q77 q84 q78 :); have q86 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.Chip.freq ρ.1.2 ρ.2) _ q10 _ q85 (@Transfer.tr_std q74.stage Type ℝ) :); (Transfer.doneBase q74.stage _ q86 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q74.stage Type Stamp) q87 :) :); (Transfer.discharge _ _ (chip z p) _ _ q73 q89 :) :); (Transfer.discharge _ _ q18 _ _ q64 q90 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q52 Type ℝ) q91 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type ℕ) q93 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 Type Nat.Primes) q95 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52 (Type 1) StationField) q97 :)
      have q135 := fun (q1 : ShelfModel.Stage) => have q133 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q131 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q129 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q127 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q126 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q19 (Rep.reidx q5 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q20 (Rep.reidx q7 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q21 (Rep.reidx q9 q15) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q16 q22 q17 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q125 := (fun (q25 : Reidx q15.stage)
        (q26 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q25.run i) (q4 (q15.run (q25.run i))))) (q27 : Rep q25.stage c q26) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
        (q15.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q15) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q25.run i))) q30 (Rep.reidx
        (Rep.reidx q5 q15) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q25.run i))) q31 (Rep.reidx (Rep.reidx q7 q15) q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q25.run i))) q32 (Rep.reidx (Rep.reidx q9 q15) q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16
        (q25.run i)) q33 (@Rep.reidx _ q18 _ _ q16 q17 q25) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q26 q34 q27 :); have q123 := (fun (q28 : ShelfModel.Sample → Stamp)
        (q29 : Rep q25.stage s q28) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q28 q35 q29 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q36 :); have q122 := (fun
        (q38 : Reidx q25.stage) (q39 : ∀ (i : ShelfModel.Sample), Atlas.Chip.Lit (q26 (q38.run i)) (q28 (q38.run i))) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q28 (q38.run i))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q29 q38) :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _
        (fun i => (q28 (q38.run i)).toBand) (@Transfer.Prog.models_empty q38.stage) q41 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _
        (Slot.b s) _ (fun i => (q28 (q38.run i)).b) (@Transfer.Prog.models_empty q38.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q25.run (q38.run i)))) q44 (Rep.reidx (Rep.reidx
        (Rep.reidx q9 q15) q25) q38) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q45 :); have q121 := (fun (q47 : Reidx q38.stage) (q48 : ∀ (i : ShelfModel.Sample), (q28 (q38.run (q47.run i))).b ≤ q8 (q15.run
        (q25.run (q38.run (q47.run i))))) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q28 (q38.run (q47.run i))).toBand) (@Transfer.Prog.models_empty q47.stage)
        (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx _ _ _ s _ (Rep.reidx q29 q38) q47))) :);
        have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Slot.a s) _ (fun i => (q28 (q38.run (q47.run i))).a)
        (@Transfer.Prog.models_empty q47.stage) q50 :); have q100 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q25) q38) q47 :); have q101 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q25) q38) q47 :);
        have q102 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q25.run (q38.run (q47.run i))))) (@Transfer.Prog.models_empty q47.stage) q101 :);
        have q103 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q25.run (q38.run (q47.run i))))) q102 q100 :); have q104 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q25) q38) q47 :);
        have q105 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q25.run (q38.run (q47.run i))))) q103 q104 :); have q106 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q25) q38) q47 :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q25.run (q38.run (q47.run i))))) q105 q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16 (q25.run (q38.run (q47.run i)))) q107 (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q16 q17 q25) q38) q47) :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ (fun i => q26 (q38.run (q47.run i))) q108 (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q26 q27 q38) q47) :);
        have q110 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q28 (q38.run (q47.run i))) q109 (Rep.reidx (Rep.reidx q29 q38) q47) :); have q111 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q99) _ q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.pitch c s) _ (fun i => Atlas.Chip.freq (q26 (q38.run (q47.run i))) (q28 (q38.run (q47.run i)))) q51 q111 :);
        have q113 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Cell.pitch c s) _ (fun i => Atlas.Chip.freq (q26 (q38.run (q47.run i))) (q28 (q38.run
        (q47.run i)))) (@Transfer.Prog.models_empty q47.stage) q111 :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q49 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Slot.b s) _ (fun i =>
        (q28 (q38.run (q47.run i))).b) q114 q115 :); have q117 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q116 :); have q119 := (fun (q118 : ShelfModel.Sample) => q0 _ _ _ _ (q39 (q47.run q118)) (q48 q118) :);
        have q120 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q113 q117) q119 :); (Transfer.doneBase q47.stage _ q120 :) :); (Transfer.dischargeProof _ _ _ l _ q46 q121 :) :); (Transfer.dischargeProof _ _ _ h _ q37 q122 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q25.stage Type Stamp) q123 :) :); (Transfer.discharge _ _ (chip z p) _ _ q24 q125 :) :); (Transfer.discharge _ _ q18 _ _ q14 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q129 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q131 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q133 :)
      exact Transfer.doneClose _ _ q135); clear p c s pitch h hs l; intro capture p capture capture capture c s h l); exact Atlas.Chip.freq_lit h l

lemma fog_lit : c ∈ z.fog s.a s.b ↔ c.Lit s := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {s : Stamp} {c : Atlas.Chip (capture_3 p)}, Atlas.Fog
     (capture_3 p) s.a s.b c ↔ Atlas.Chip.Lit c s from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q28 : (Obj.El (Flag z p)) := fog z (Slot.a s) (Slot.b s)
      have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q64 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q62 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q60 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :); have q59 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6
        (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) => have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage)
        (Rep.reidx q3 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q19 (Rep.reidx q5 q14) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run i)) q20 (Rep.reidx q7 q14) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q21 (Rep.reidx q9 q14) :); have q23 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q22 q16 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q57 := (fun (q17 : ShelfModel.Sample → Stamp)
        (q18 : Rep q14.stage s q17) => have q56 := (fun (q25 : Reidx q14.stage) (q26 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q25.run i) (q4 (q14.run (q25.run i))))) (q27 : Rep q25.stage c q26) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx (Rep.reidx q3 q14) q25) :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q25.run i))) q29 (Rep.reidx (Rep.reidx q5 q14) q25) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q14.run (q25.run i))) q30 (Rep.reidx (Rep.reidx q7 q14) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q25.run i))) q31 (Rep.reidx (Rep.reidx q9 q14) q25) :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q15 (q25.run i)) q32 (@Rep.reidx _ _ _ _ q15 q16 q25) :);
        have q34 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (chip z p) _ (fun i => Atlas.Chip (q15 (q25.run i) (q4
        (q14.run (q25.run i))))) (@Transfer.Prog.models_empty q25.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q35
        (@Transfer.tr_std q25.stage Type Prop) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q17 (q25.run i)) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx q18 q25) :);
        have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q17 (q25.run i)).toBand)
        (@Transfer.Prog.models_empty q25.stage) q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q39 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.a s) _ (fun i => (q17
        (q25.run i)).a) q33 q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q39 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (Slot.b s) _ (fun i => (q17 (q25.run i)).b) q41 q42 :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@fog._proof_1 qi1 z p (Slot.a s) (Slot.b s)) _ q43 :); have q45 := (@Transfer.Prog.models_push q25.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (chip z p)
        (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (chip z p)) (fixed Prop)) q28 (fun i =>
        ⟨⟨PUnit.unit, Atlas.Chip (q15 (q25.run i) (q4 (q14.run (q25.run i))))⟩, Prop⟩) (fun i => Atlas.Fog (q15 (q25.run i) (q4 (q14.run (q25.run i)))) (q17 (q25.run i)).a (q17 (q25.run i)).b) q36 q44 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (chip z p) _ c _ q26 q45 q27 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (chip z p) (fixed Prop) q28 c) _ q46 :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q28 c) _ (fun i => Atlas.Fog (q15 (q25.run i) (q4 (q14.run (q25.run i)))) (q17 (q25.run i)).a (q17 (q25.run i)).b (q26 i))
        (@Transfer.Prog.models_empty q25.stage) q47 :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q48 :); have q50 := (Transfer.tr_iff (c ∈ q28) (Lit c s) _ _ q49 (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ c _ q26 q33 q27) (Rep.reidx q18 q25))) :);
        have q54 : (∀ (q51 : ShelfModel.Sample), Atlas.Fog (q15 (q25.run q51) (q4 (q14.run (q25.run q51)))) (q17 (q25.run q51)).a (q17 (q25.run q51)).b (q26 q51) ↔ Atlas.Chip.Lit (q26 q51) (q17 (q25.run q51))) := (fun
        (q51 : ShelfModel.Sample) => let q52 := (q14.run (q25.run q51) :); (@q0 (q2 q52) (q4 q52) (q6 q52) (q8 q52) (q15 (q25.run q51)) (q17 (q25.run q51)) (q26 q51) :) :); (Transfer.doneBase q25.stage _ (Transfer.finish _ _ q50 q54) :) :);
        (Transfer.discharge _ _ (chip z p) _ _ q24 q56 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type Stamp) q57 :) :); (Transfer.discharge _ _ (atlases z) _ _ q13 q59 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℝ) q60 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q62 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q64 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q66 :)
      exact Transfer.doneClose _ _ q68); clear p c s fog_lit; intro capture p capture capture capture s c); exact Atlas.Chip.fog_lit

lemma Lit.fog (h : c.Lit t) (l : t ≤ s) (x) :
    c ∈ z.fog s.a x ↔ c ∈ z.fog t.a x := by
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {c : Atlas.Chip (capture_3 p)} {t : Stamp}, Atlas.Chip.Lit c t → ∀ {s : Stamp}, t ≤ s → ∀ (x : ℝ), Atlas.Fog (capture_3 p) s.a x c ↔ Atlas.Fog
     (capture_3 p) t.a x c from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q10 := fixed ℝ
      let q27 := chip z p
      let q49 : (Obj.El (Flag z p)) := Params.fog z (Slot.a s) x
      have q62 := @_root_.OAI.NumberTheory.RankCircuits.Square.Params.fog._proof_1 qi1 z p (Slot.a s) x
      let q74 : (Obj.El (Flag z p)) := Params.fog z (Slot.a t) x
      have q75 := @_root_.OAI.NumberTheory.RankCircuits.Square.Params.fog._proof_1 qi1 z p (Slot.a t) x
      have q109 := fun (q1 : ShelfModel.Stage) => have q107 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q105 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q103 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q101 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
        have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q100 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6
        (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
        (Rep.reidx q3 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q18 (Rep.reidx q5 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
        (fun i => q6 (q15.run i)) q19 (Rep.reidx q7 q15) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q20 (Rep.reidx q9 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q16 q21 q17 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q22 :); have q99 := (fun (q24 : Reidx q15.stage)
        (q25 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q24.run i) (q4 (q15.run (q24.run i))))) (q26 : Rep q24.stage c q25) => have q30 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2
        (q15.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q15) q24) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q24.run i))) q30 (Rep.reidx
        (Rep.reidx q5 q15) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q24.run i))) q31 (Rep.reidx (Rep.reidx q7 q15) q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q24.run i))) q32 (Rep.reidx (Rep.reidx q9 q15) q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i =>
        q16 (q24.run i)) q33 (@Rep.reidx _ _ _ _ q16 q17 q24) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q27 _ c _ q25 q34 q26 :); have q97 := (fun (q28 : ShelfModel.Sample → Stamp)
        (q29 : Rep q24.stage t q28) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q28 q35 q29 :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q36 :); have q96 := (fun
        (q38 : Reidx q24.stage) (q39 : ∀ (i : ShelfModel.Sample), Atlas.Chip.Lit (q25 (q38.run i)) (q28 (q38.run i))) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ (fun i => q28 (q38.run i))
        (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q29 q38) :); have q94 := (fun (q40 : ShelfModel.Sample → Stamp) (q41 : Rep q38.stage s q40) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ q40 q42 q41 :); have q44 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q43 :); have q93 := (fun (q45 : Reidx q38.stage) (q46 : ∀ (i : ShelfModel.Sample), q28 (q38.run (q45.run i)) ≤ q40
        (q45.run i)) => have q50 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q24) q38) q45 :); have q51 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q24) q38) q45 :); have q52 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q24.run (q38.run (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
        (fun i => q4 (q15.run (q24.run (q38.run (q45.run i))))) q52 q50 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q24) q38) q45 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i =>
        q6 (q15.run (q24.run (q38.run (q45.run i))))) q53 q54 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q24) q38) q45 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run
        (q24.run (q38.run (q45.run i))))) q55 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q16 (q24.run (q38.run (q45.run i)))) q57
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q16 q17 q24) q38) q45) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q58 :); have q60 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => Atlas.Chip (q16 (q24.run (q38.run (q45.run i))) (q4 (q15.run (q24.run (q38.run (q45.run i))))))) (@Transfer.Prog.models_empty q45.stage) q59 :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q60 (@Transfer.tr_std q45.stage Type Prop) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ (fun i => q40 (q45.run i)) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx q41 q45) :); have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q63 :); have q65 := (Transfer.Prog.models_push _
        (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q40 (q45.run i)).toBand) (@Transfer.Prog.models_empty q45.stage) q64 :); have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q65 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (Slot.a s) _ (fun i => (q40 (q45.run i)).a) q58 q66 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ (fun i => q28 (q38.run (q45.run i)))
        (@Transfer.Prog.models_empty q45.stage) (Rep.reidx (Rep.reidx q29 q38) q45) :); have q77 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _
        (Slot.I t) _ (fun i => (q28 (q38.run (q45.run i))).toBand) (@Transfer.Prog.models_empty q45.stage) q77 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q78 :); have q80 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q10 _ (Slot.a t) _ (fun i => (q28 (q38.run (q45.run i))).a) q58 q79 :); have q91 := (fun (q47 : ShelfModel.Sample → ℝ) (q48 : Rep q45.stage x q47) => have q68 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q10 _ x _ q47 q67 q48 :); have q69 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q27 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q27) (fixed Prop)) q49 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q24.run (q38.run (q45.run i))) (q4 (q15.run
        (q24.run (q38.run (q45.run i))))))⟩, Prop⟩) (fun i => Atlas.Fog (q16 (q24.run (q38.run (q45.run i))) (q4 (q15.run (q24.run (q38.run (q45.run i)))))) (q40 (q45.run i)).a (q47 i)) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q68) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ c _ (fun i => q25 (q38.run (q45.run i))) q69 (@Rep.reidx _ q27 _ c _ (@Rep.reidx _ q27 _ c q25 q26 q38) q45) :); have q71 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q27 (fixed Prop) q49 c) _ q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q49 c) _ (fun i => Atlas.Fog (q16 (q24.run (q38.run (q45.run i))) (q4 (q15.run (q24.run (q38.run
        (q45.run i)))))) (q40 (q45.run i)).a (q47 i) (q25 (q38.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q71 :); have q73 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q72 :); have q81 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q10 _ x _ q47 q80 q48 :); have q82 := (@Transfer.Prog.models_push q45.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q27 (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q27) (fixed Prop)) q74 (fun i => ⟨⟨PUnit.unit, Atlas.Chip (q16 (q24.run (q38.run (q45.run i))) (q4 (q15.run
        (q24.run (q38.run (q45.run i))))))⟩, Prop⟩) (fun i => Atlas.Fog (q16 (q24.run (q38.run (q45.run i))) (q4 (q15.run (q24.run (q38.run (q45.run i)))))) (q28 (q38.run (q45.run i))).a (q47 i)) q61
        (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q81) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ c _ (fun i => q25 (q38.run (q45.run i))) q82 (@Rep.reidx _ q27 _ c _ (@Rep.reidx _ q27 _ c q25 q26 q38) q45) :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q27 (fixed Prop) q74 c) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q74 c) _ (fun i => Atlas.Fog (q16 (q24.run (q38.run
        (q45.run i))) (q4 (q15.run (q24.run (q38.run (q45.run i)))))) (q28 (q38.run (q45.run i))).a (q47 i) (q25 (q38.run (q45.run i)))) (@Transfer.Prog.models_empty q45.stage) q84 :); have q86 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2) _ _ q85 :); have q89 := (fun (q87 : ShelfModel.Sample) => q0 _ _ _ _ (q39 (q45.run q87)) (q46 q87) (q47 q87) :); have q90 := (Transfer.finish _ _ (Transfer.tr_iff (c ∈ q49) (c ∈ q74) _ _ q73 q86) q89 :);
        (Transfer.doneBase q45.stage _ q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage Type ℝ) q91 :) :); (Transfer.dischargeProof _ _ _ l _ q44 q93 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q38.stage Type Stamp) q94 :) :); (Transfer.dischargeProof _ _ _ h _ q37 q96 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type Stamp) q97 :) :);
        (Transfer.discharge _ _ q27 _ _ q23 q99 :) :); (Transfer.discharge _ _ (atlases z) _ _ q14 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q101 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q103 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q105 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q107 :)
      exact Transfer.doneClose _ _ q109); clear p c s t fog h l x; intro capture p capture capture capture c t h s l x); exact Atlas.Chip.fog_of_sub l h x

end Cell

end Params
end OAI.NumberTheory.RankCircuits.Square
