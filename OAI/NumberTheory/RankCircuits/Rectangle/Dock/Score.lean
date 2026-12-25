-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Keel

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
/-- p has this many ticks at this slot. -/
def tempo (s : Slot) : ℤˢ := Transfer.Prog.read ((_ : (ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
  (delta% ρ.2))) × Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) × Stamp) (fun ρ => ℤ) (fun ρ => Nat.cast ((Atlas.Chip.P (delta% (delta% ρ.1).2)).e (Atlas.Chip.room (delta% (delta% ρ.1).2) (delta% ρ.2)).j))
  (Transfer.Prog.push ((ρ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Atlas.Chip
  ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Atlas.Chip ((delta% ρ.2) (delta% (delta% (delta% (delta% ρ.1).1).1).2))) (chip z p) (Transfer.Prog.push
  ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z) (Transfer.Prog.push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField)
  (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6)) (maps z)) c) s) (fixed ℤ) (by
                                 (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1
                                  have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                    (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) => have q42 := (fun (q6 : ShelfModel.Sample → ℕ)
                                    (q7 : Rep q1 z.n q6) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q10 q7 :); have q40 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) =>
                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ q8 q11 q9 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q12 :);
                                    have q39 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q14.run i)) p (q6 (q14.run i)) (q8 (q14.run i))) (q16 : Rep q14.stage (maps z) q15) =>
                                    have q17 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run i)) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx q3 q14) :);
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run i)) q17 (Rep.reidx q5 q14) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _
                                    (fun i => q6 (q14.run i)) q18 (Rep.reidx q7 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run i)) q19 (Rep.reidx q9 q14) :);
                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q15 q20 q16 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                    (ρ.2 ρ.1.1.1.2)) _ _ q21 :); have q38 := (fun (q23 : Reidx q14.stage) (q24 : (i : ShelfModel.Sample) → Atlas.Chip (q15 (q23.run i) (q4 (q14.run (q23.run i))))) (q25 : Rep q23.stage c q24) =>
                                    have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q14.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx
                                    (Rep.reidx q3 q14) q23) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q14.run (q23.run i))) q28 (Rep.reidx (Rep.reidx q5 q14) q23) :);
                                    have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q14.run (q23.run i))) q29 (Rep.reidx (Rep.reidx q7 q14) q23) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                    (fixed ℝ) _ z.bar _ (fun i => q8 (q14.run (q23.run i))) q30 (Rep.reidx (Rep.reidx q9 q14) q23) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)
                                    (atlases z) _ (maps z) _ (fun i => q15 (q23.run i)) q31 (@Rep.reidx _ _ _ _ q15 q16 q23) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q24 q32 q25 :);
                                    have q36 := (fun (q26 : ShelfModel.Sample → Stamp) (q27 : Rep q23.stage s q26) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q26 q33 q27 :);
                                    have q35 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => Nat.cast ((Atlas.Chip.P ρ.1.2).e (Atlas.Chip.room ρ.1.2 ρ.2).j)) _ (fixed ℤ) _ q34 (@Transfer.tr_std q23.stage Type ℤ) :);
                                    (Transfer.doneBase q23.stage _ q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type Stamp) q36 :) :); (Transfer.discharge _ _ (chip z p) _ _ q22 q38 :) :);
                                    (Transfer.discharge _ _ (atlases z) _ _ q13 q39 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q42 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q44 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q46 :)
                                  exact Transfer.doneClose _ _ q48))

/-- From ticks to price. -/
def score (s : Slot) (x : ℤˢ) :=
  (x : ℝˢ) * c.tick / c.freq / z.n * c.pitch s

lemma score_le (s) (x y) : c.score s x ≤ c.score s y ↔ x ≤ y := by
  rw [score,score,mul_le_mul_iff_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1
                                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            have q3 := Tropic.Op.ltNot ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 })
                                              (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (pitch c s)
                                            have q4 := @Iff.mpr (0 < pitch c s) (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 } true true (pitch c s)) q3 (@Iff.mp _ _ q3 (@pitch_pos qi1 z p c s))
                                            exact Classical.byContradiction (fun (q1 : ¬0 < pitch c s) => q1 q4))),div_le_div_iff_of_pos_right (by 
                                                                                 (set_option backward.isDefEq.respectTransparency false in
                                                                                  let q2 : (Hy ℝ) := hnatCast z.n
                                                                                  have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                  let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                  have q5 := @Iff.mpr (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (@Iff.mp _ _ (Tropic.Op.ltNot q4
                                                                                    (Tropic.Step.zero q4) q2) (@And.left _ _ (@Settings.on_n _)))
                                                                                  exact Classical.byContradiction (fun (q1 : ¬0 < q2) => q1 q5))),
    div_le_div_iff_of_pos_right (by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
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
                                     exact Classical.byContradiction q21)),mul_le_mul_iff_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     rename_i qi1
                                                                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                     let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                                                     have q4 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (tick c)
                                                                                                     have q5 := @Iff.mpr (0 < tick c) (¬Tropic.Good q3 true true (tick c)) q4 (@Iff.mp _ _ q4 (@And.left _ _ (@tick_bounds qi1 z p c)))
                                                                                                     exact Classical.byContradiction (fun (q1 : ¬0 < tick c) => q1 q5)))]
  (suffices q0 : ∀ (x8 : ℤ), ∀ (x9 : ℤ), @Iff (@LE.le ℝ Real.instPreorder.toLE (Int.cast x8) (Int.cast x9)) (x8 ≤ x9) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q22 := fun (q1 : ShelfModel.Stage) => have q20 := (fun (q2 : ShelfModel.Sample → ℤ) (q3 : Rep q1 x q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ x _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast x) _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast x) _ (fun i => Int.cast (q2 i))
        (@Transfer.Prog.models_empty q1) q7 :); have q18 := (fun (q4 : ShelfModel.Sample → ℤ) (q5 : Rep q1 y q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 (@Transfer.Prog.models_empty q1) q5 :);
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast y) _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast y) _ (fun i => Int.cast (q4 i)) q8 q10 :);
        have q12 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ y _ q4 q6 q5 :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15) (q4 q15) :); have q17 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q12 q14) q16 :); (Transfer.doneBase q1 _ q17 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q20 :)
      exact Transfer.doneClose _ _ q22); clear x y; intro x y); exact_mod_cast Iff.rfl

lemma score_add (s x y) : c.score s (x+y) = c.score s x + c.score s y := by
  simp [score,hintCast_add,add_mul,add_div]

lemma score_nat (s) (d : ℕˢ) : c.score s d = c.height d * c.pitch s := by
  rw [score,hintCast_hnatCast,height]

lemma score_tempo (s) (e) : c.score s (c.tempo s * e) = z.fare p e := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (c : Atlas.Chip (maps p)) (s : Stamp) (e : ℤ), let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Int.cast
     (Nat.cast ((Atlas.Chip.P c).e (Atlas.Chip.room c s).j) * e) * (Atlas.Chip.P c).μ / (Atlas.Chip.cell c).b / Nat.cast n * Atlas.Chip.freq c s = Int.cast e * Real.log (Nat.cast p.val) / Nat.cast n from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q14 := z.toSettings
      let q28 := fixed ℝ
      let q54 := atlases z
      let q83 := tempo c s * e
      let q84 : (Hy ℝ) := hintCast q83
      let q85 := q84 * tick c
      let q86 := q85 / freq c
      let q87 : (Hy ℝ) := hnatCast q14.n
      let q88 := q86 / q87
      have q89 := @instMulHy._proof_1 ℝ Real.instMul q88 (pitch c s)
      have q90 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q86 q87
      have q91 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q85 (freq c)
      have q139 := fun (q92 : ShelfModel.Stage) => have q137 := (fun (q93 : ShelfModel.Sample → StationField) (q94 : Rep q92 z.k q93) => have q101 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q93
        (@Transfer.Prog.models_empty q92) q94 :); have q135 := (fun (q95 : ShelfModel.Sample → Nat.Primes) (q96 : Rep q92 p q95) => have q133 := (fun (q97 : ShelfModel.Sample → ℕ) (q98 : Rep q92 q14.n q97) =>
        have q102 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ q97 q101 q98 :); have q131 := (fun (q99 : ShelfModel.Sample → ℝ) (q100 : Rep q92 q14.bar q99) => have q103 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q28 _ q14.bar _ q99 q102 q100 :); have q104 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q103 :); have q130 := (fun (q105 : Reidx q92)
        (q106 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q93 (q105.run i)) p (q97 (q105.run i)) (q99 (q105.run i))) (q107 : Rep q105.stage (maps z) q106) => have q108 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q93 (q105.run i)) (@Transfer.Prog.models_empty q105.stage) (Rep.reidx q94 q105) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q105.run i)) q108
        (Rep.reidx q96 q105) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q97 (q105.run i)) q109 (Rep.reidx q98 q105) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _
        (fun i => q99 (q105.run i)) q110 (Rep.reidx q100 q105) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ q106 q111 q107 :);
        have q113 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q112 :); have q129 := (fun (q114 : Reidx q105.stage) (q115 : (i : ShelfModel.Sample) → Atlas.Chip (q106 (q114.run i) (q95 (q105.run
        (q114.run i))))) (q116 : Rep q114.stage c q115) => have q119 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q93 (q105.run (q114.run i))) (@Transfer.Prog.models_empty q114.stage) (Rep.reidx
        (Rep.reidx q94 q105) q114) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q95 (q105.run (q114.run i))) q119 (Rep.reidx (Rep.reidx q96 q105) q114) :);
        have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q97 (q105.run (q114.run i))) q120 (Rep.reidx (Rep.reidx q98 q105) q114) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _
        (fun i => q99 (q105.run (q114.run i))) q121 (Rep.reidx (Rep.reidx q100 q105) q114) :); have q123 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q106
        (q114.run i)) q122 (@Rep.reidx _ q54 _ _ q106 q107 q114) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q115 q123 q116 :); have q127 := (fun (q117 : ShelfModel.Sample → Stamp)
        (q118 : Rep q114.stage s q117) => have q125 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q117 q124 q118 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℤ) (fun ρ => Nat.cast ((Atlas.Chip.P ρ.1.2).e
        (Atlas.Chip.room ρ.1.2 ρ.2).j)) _ (fixed ℤ) _ q125 (@Transfer.tr_std q114.stage Type ℤ) :); (Transfer.doneBase q114.stage _ q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q114.stage Type Stamp) q127 :) :);
        (Transfer.discharge _ _ (chip z p) _ _ q113 q129 :) :); (Transfer.discharge _ _ q54 _ _ q104 q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q131 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q92 Type ℕ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type Nat.Primes) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) StationField) q137 :)
      have q167 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (hintCast e * HPrime.log p) q87
      have q168 := @instMulHy._proof_1 ℝ Real.instMul (hintCast e) (HPrime.log p)
      have q172 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q229 := fun (q1 : ShelfModel.Stage) => have q227 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q225 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q223 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q221 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q219 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14.L q12) => have q217 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
        have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q215 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage q14.n q17) => have q213 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ 0) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q211 := (fun
        (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q15) q19) q24 :); have q209 := (fun (q26 : ShelfModel.Sample → ℝ)
        (q27 : Rep q24.stage q14.bar q26) => have q207 := (fun (q29 : Reidx q24.stage) (q30 : ∀ (i : ShelfModel.Sample), q26 (q29.run i) = q26 (q29.run i)) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q19) q24) q29 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run i)))))))) (@Transfer.Prog.models_empty q29.stage) q32 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q33 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q29 :); have q205 := (fun (q35 : Reidx q29.stage)
        (q36 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run i))))))))).K) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q14.L _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q37 q29) q35) :); have q39 := (Transfer.Prog.tr_readProp _
        (fun ρ => Finite ρ.2) _ _ q38 :); have q203 := (fun (q40 : Reidx q35.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run i)))))))) => have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q27 q29) q35) q40 :); have q201 := (fun (q42 : Reidx q40.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))))) (@Transfer.Prog.models_empty q42.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q35) q40) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _
        (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))) q44 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run i))))) q47
        (Rep.reidx q48 q42) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q200 := (fun (q51 : Reidx q42.stage)
        (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))))))) p (q17 (q19.run (q24.run (q29.run (q35.run (q40.run
        (q42.run (q51.run i)))))))) (q26 (q29.run (q35.run (q40.run (q42.run (q51.run i))))))) (q53 : Rep q51.stage (maps z) q52) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) q51 :); have q198 := (fun (q55 : Reidx q51.stage) (q56 : ∀ (i : ShelfModel.Sample), q52 (q55.run i) = q52 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :);
        have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q46 q51) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run i))))))) q61 (@Rep.reidx _ q28 _ _ _
        (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q52 (q55.run i)) q62
        (@Rep.reidx _ q54 _ _ q52 q53 q55) :); have q196 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) => have q64 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q57 q63 q58 :);
        have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :); have q66 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q65 q65 :); have q195 := (fun (q67 : Reidx q55.stage)
        (q68 : ∀ (i : ShelfModel.Sample), q52 (q55.run (q67.run i)) (q57 (q67.run i)) = q52 (q55.run (q67.run i)) (q57 (q67.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run
        (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run i)))))))))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) :);
        have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run i)) q69 (Rep.reidx q58 q67) :); have q71 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q55) q67 :);
        have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run i)))))))))) q70 q71 :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run i)))))))) q72 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _
        (Rep.reidx q48 q42) q51) q55) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q52 (q55.run (q67.run i))) q73 (@Rep.reidx _ q54 _ _ _
        (@Rep.reidx _ q54 _ _ q52 q53 q55) q67) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q194 := (fun (q76 : Reidx q67.stage) (q77 : (i : ShelfModel.Sample) → Atlas.Chip (q52
        (q55.run (q67.run (q76.run i))) (q57 (q67.run (q76.run i))))) (q78 : Rep q76.stage c q77) => have q140 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run
        (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i))))))))))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) :);
        have q141 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run i))) q140 (Rep.reidx (Rep.reidx q58 q67) q76) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i))))))))))) q141 (@Rep.reidx _ _ _ _ _ q71 q76) :); have q143 := (Rep.reidx (@Rep.reidx _ q28 _ _ _
        (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q55) q67) q76 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run
        (q67.run (q76.run i))))))))) q142 q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ (maps z) _ (fun i => q52 (q55.run (q67.run (q76.run i)))) q144
        (@Rep.reidx _ q54 _ _ _ (@Rep.reidx _ q54 _ _ _ (@Rep.reidx _ q54 _ _ q52 q53 q55) q67) q76) :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q77 q145 q78 :);
        have q155 := (Transfer.Prog.rep_read _ _ _ _ _ (@tick._proof_1 qi1 z p c) _ q146 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@freq._proof_1 qi1 z p c) _ q146 :); have q162 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q14.n) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ _ _ _ _ q71 q76)) :); have q173 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run i))) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx (Rep.reidx q58 q67) q76) :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q173 :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q57 (q67.run (q76.run i))).val) (@Transfer.Prog.models_empty q76.stage) q174 :); have q176 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q28 _ (HPrime.num p) _ (fun i => Nat.cast (q57 (q67.run (q76.run i))).val) (@Transfer.Prog.models_empty q76.stage) (Transfer.Prog.rep_read _ _ _ _ _ q172 _ q175) :); have q177 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1
        (HPrime.num p)) _ q176 :); have q192 := (fun (q79 : ShelfModel.Sample → Stamp) (q80 : Rep q76.stage s q79) => have q147 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q79 q146 q80 :);
        have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q147 :); have q149 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (tempo c s) _ (fun i => Nat.cast ((Atlas.Chip.P (q77 i)).e (Atlas.Chip.room
        (q77 i) (q79 i)).j)) (@Transfer.Prog.models_empty q76.stage) q148 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@pitch._proof_1 qi1 z p c s) _ q147 :); have q190 := (fun (q81 : ShelfModel.Sample → ℤ)
        (q82 : Rep q76.stage e q81) => have q150 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q81 q149 q82 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℤ Int.instMul (tempo c s) e) _ q150 :);
        have q152 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ q83 _ (fun i => Nat.cast ((Atlas.Chip.P (q77 i)).e (Atlas.Chip.room (q77 i) (q79 i)).j) * q81 i) (@Transfer.Prog.models_empty q76.stage) q151 :);
        have q153 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast q83) _ q152 :); have q154 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q84 _ (fun i => Int.cast (Nat.cast ((Atlas.Chip.P (q77 i)).e
        (Atlas.Chip.room (q77 i) (q79 i)).j) * q81 i)) (@Transfer.Prog.models_empty q76.stage) q153 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (tick c) _ (fun i => (Atlas.Chip.P (q77 i)).μ) q154 q155 :);
        have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q84 (tick c)) _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q85 _ (fun i => Int.cast (Nat.cast ((Atlas.Chip.P (q77 i)).e
        (Atlas.Chip.room (q77 i) (q79 i)).j) * q81 i) * (Atlas.Chip.P (q77 i)).μ) (@Transfer.Prog.models_empty q76.stage) q157 :); have q160 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (freq c) _ (fun i => (Atlas.Chip.cell
        (q77 i)).b) q158 q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q86 _ (fun i => Int.cast (Nat.cast ((Atlas.Chip.P (q77 i)).e (Atlas.Chip.room (q77 i) (q79 i)).j) * q81 i) * (Atlas.Chip.P
        (q77 i)).μ / (Atlas.Chip.cell (q77 i)).b) (@Transfer.Prog.models_empty q76.stage) (Transfer.Prog.rep_read _ _ _ _ _ q91 _ q160) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q87 _ (fun i => Nat.cast (q17 (q19.run
        (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i)))))))))))) q161 q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q88 _ (fun i => Int.cast (Nat.cast ((Atlas.Chip.P (q77 i)).e
        (Atlas.Chip.room (q77 i) (q79 i)).j) * q81 i) * (Atlas.Chip.P (q77 i)).μ / (Atlas.Chip.cell (q77 i)).b / Nat.cast (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i))))))))))))
        (@Transfer.Prog.models_empty q76.stage) (Transfer.Prog.rep_read _ _ _ _ _ q90 _ q163) :); have q166 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (pitch c s) _ (fun i => Atlas.Chip.freq (q77 i) (q79 i)) q164 q165 :);
        have q169 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q81 (@Transfer.Prog.models_empty q76.stage) q82 :); have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@hintCast._proof_1 ℝ Real.instIntCast e) _ q169 :);
        have q171 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (hintCast e) _ (fun i => Int.cast (q81 i)) (@Transfer.Prog.models_empty q76.stage) q170 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (HPrime.log p) _
        (fun i => Real.log (Nat.cast (q57 (q67.run (q76.run i))).val)) q171 q177 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (hintCast e * HPrime.log p) _ (fun i => Int.cast (q81 i) * Real.log (Nat.cast (q57 (q67.run
        (q76.run i))).val)) (@Transfer.Prog.models_empty q76.stage) (Transfer.Prog.rep_read _ _ _ _ _ q168 _ q178) :); have q180 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q87 _ (fun i => Nat.cast (q17 (q19.run (q24.run (q29.run
        (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run i)))))))))))) q179 q162 :); have q181 := (Transfer.tr_eq _ _ (score c s q83) (fare z p e) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q89 _ q166)
        (Transfer.Prog.rep_read _ _ _ _ _ q167 _ q180) :); have q188 : (∀ (q182 : ShelfModel.Sample), let a₀ := q52 (q55.run (q67.run (q76.run q182))) (q57 (q67.run (q76.run q182))); let this := q36 (q40.run (q42.run (q51.run (q55.run
                                                             (q67.run (q76.run q182)))))); let this := q41 (q42.run (q51.run (q55.run (q67.run (q76.run q182))))); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q29.run
                                                             (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run q182)))))))))))); let this := q43 (q51.run (q55.run (q67.run (q76.run q182)))); Int.cast (Nat.cast ((Atlas.Chip.P
                                                             (q77 q182)).e (Atlas.Chip.room (q77 q182) (q79 q182)).j) * q81 q182) * (Atlas.Chip.P (q77 q182)).μ / (Atlas.Chip.cell (q77 q182)).b / Nat.cast (q17 (q19.run (q24.run (q29.run
                                                             (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run q182))))))))))) * Atlas.Chip.freq (q77 q182) (q79 q182) = Int.cast (q81 q182) * Real.log (Nat.cast (q57 (q67.run
                                                             (q76.run q182))).val) / Nat.cast (q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q55.run (q67.run (q76.run q182)))))))))))) := (fun
        (q182 : ShelfModel.Sample) => let q183 := (q55.run (q67.run (q76.run q182)) :); let q184 := (q42.run (q51.run q183) :); let q185 := (q40.run q184 :); let q186 := (q29.run (q35.run q185) :); (@q0 _ (q8 (q10.run (q15.run (q19.run
        (q24.run q186))))) _ _ (q25 q186) (q26 q186) (q36 q185) (q41 q184) (q43 (q51.run q183)) (q52 q183) (q57 (q67.run (q76.run q182))) (q77 q182) (q79 q182) (q81 q182) :) :); (Transfer.doneBase q76.stage _
        (Transfer.finish _ _ q181 q188) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage Type ℤ) q190 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage Type Stamp) q192 :) :); (Transfer.discharge _ _
        (chip z p) _ _ q75 q194 :) :); (Transfer.dischargeProof _ _ _ rfl _ q66 q195 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type Nat.Primes) q196 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q54 _ _ _ q52 q52 q53 q53) q198 :) :); (Transfer.discharge _ _ q54 _ _ q50 q200 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q14) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q37 q29) q35) q40)) q201 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q14) _ (Transfer.tr_fact (IsHFinite q14.L) _ q39) q203 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q34 q205 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q207 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage Type ℝ) q209 :) :); (Transfer.dischargeProof _ _ _
        (Settings.n_pos q14) _ q23 q211 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q213 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q215 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q217 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q219 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q221 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q223 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q225 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q227 :)
      exact Transfer.doneClose _ _ q229); clear p c score_tempo s e; intro fld kit L n hn bar _ _ _ maps p c s e a₀ _ _ _ _); push_cast
  rw [mul_right_comm,c.P.e_mul,zpow_neg,Atlas.Chip.freq,rho]
  have h := rho_pos p (c.room s).j
  rw [rho] at h
  field_simp [c.cell.pos'.ne']

end Cell


section
omit [PrismAPI]

def ask (p : HPrime) (s : Slot) := z.fare p (s.m z.n)

lemma ask_nonneg (s) (p) : 0 ≤ z.ask p s := z.fare_nonneg ..

lemma ask_approx (hp : z.Has p) (s) :
    z.ask p s =ₐ[z.G.v] s.t * p.log := by
  rw [ask,z.fare_eq,load,hintCast_hnatCast]
  exact (z.runs_slot s).mul_right (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toSettings
                                       let q3 := Scale.v q2.G
                                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q5 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                       let q6 := Tropic.Step.one q5
                                       have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       have q8 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                       have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q2.bar q6 (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q7)
                                       have q10 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.u) (Scale.v q2.r)) (Scale.v q2.h)) q3)
                                       have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                       have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                         (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => HPrime.log p)) }) 1 q2.bar 7 rfl rfl
                                       have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                         (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => HPrime.log p)) }) 0 q6 7 rfl rfl
                                       have q14 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q11)
                                       have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q7 q9 _ q14 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                       have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))
                                       let q17 := Tropic.Step.two q5
                                       have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                         (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => HPrime.log p)) }) 2 (Scale.v q2.h) 7 rfl rfl
                                       have q19 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                         (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => HPrime.log p)) }) 3 (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                                       have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.u) (Scale.v q2.r)) (Scale.v q2.h)) q3)
                                       have q21 := Tropic.Mag.weak _ _ _ q17 _ _ q18 _ _ q19 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q16) q20
                                       have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ q21
                                       have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q13)) _ q22
                                       have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))) q9 _ q23 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                       have q25 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) q3 q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))
                                       have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                         (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => HPrime.log p)) }) 4 q3 7 rfl rfl
                                       have q27 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q5 4 (Tropic.fork q5 3
                                         (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q3) fun h => HPrime.log p)) }) 5 (Tropic.Step.cost q5 q3) 7 rfl rfl
                                       have q28 := Tropic.Mag.weak _ _ _ q17 _ _ q26 _ _ q27 (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q25) q20
                                       have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q3 _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q3 q10)) _ q28
                                       have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q13)) _ q29
                                       have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 4 q3 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))) q9 _ q30 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                       have q32 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q24) q31
                                       have q35 := fun (q1 : ¬Grow q3 (HPrime.log p) 1) => have q33 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _
                                         (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) q6 _ q13 (@Tropic.Op.impApp _ _ (@Settings.on_p q2 p) hp) (@Tropic.Step.cmp_z q5 q3 _ q6 q1) (@Tropic.Mag.leftMark q5 _ _ _ q11))
                                         (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q33) :)
                                       exact Classical.byContradiction q35))

end

lemma Cell.Lit.score_m {z : Params} {c : z.Cell p} {s} (h : c.Lit s) :
    c.score s (c.tempo s * c.panes s) = z.ask p s := by
  rw [Cell.score_tempo,h.panes,ask]

end Params
end OAI.NumberTheory.RankCircuits.Square
