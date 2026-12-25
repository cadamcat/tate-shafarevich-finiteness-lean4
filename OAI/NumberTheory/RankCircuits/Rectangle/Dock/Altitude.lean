-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Totals
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Drizzle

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

open Classical

def altitude (s : Stamp) (c : A.Chip) : ℝ :=
  if c.Lit s then (c.freq s)⁻¹ else 0

lemma altitude_clip {s : Stamp} (e : s.b ≤ b) :
    s.toBand.mu - A.measure.eval (A.altitude s) ∈ Set.Icc 0 (2 * (A.g.err / s.a)) := by
  let f (i) := (rho p (A.g.lap s.toBand i) * (A.g.cell i).b)⁻¹
  have t : A.altitude s = (fun c => if A.Fog s.a s.b c then f c.i else 0) := by
    funext c; rw [altitude,Chip.fog_lit]
    split
    · rw [Chip.freq,Chip.slot_lap ‹_› e]
    · rfl
  rw [t,A.fog_sum s.toBand f]
  convert A.g.clip_mu (Chip.slim _ s) using 3
  rename_i i _
  dsimp [f]
  field_simp [(A.g.cell i).pos'.ne']

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def altitude (s : Slot) (c : z.Cell p) := Transfer.Prog.read ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
  (delta% (delta% ρ.1).2) (delta% ρ.2))) × Stamp) × Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (fun ρ => ℝ) (fun ρ => Atlas.altitude ((delta% (delta% (delta% ρ.1).1).2)
  (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).2)) (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Stamp) (fun ρ => Atlas.Chip ((delta% (delta% ρ.1).2) (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2))) (chip z p) (Transfer.Prog.push
  ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Stamp) (fixed Stamp)
  (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
  (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
  ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
  (maps z)) s) c) (fixed ℝ) (by
                                              (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q48 := fun (q1 : ShelfModel.Stage) => have q46 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q8 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                                 (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q44 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 z.n q4) => have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q42 := (fun (q6 : ShelfModel.Sample → ℝ) (q7 : Rep q1 z.bar q6) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                 (fixed ℝ) _ z.bar _ q6 q9 q7 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q41 := (fun (q12 : Reidx q1)
                                                 (q13 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14 : Rep q12.stage (maps z) q13) => have q19 := (Transfer.Prog.models_push _
                                                 (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q39 := (fun
                                                 (q15 : ShelfModel.Sample → Nat.Primes) (q16 : Rep q12.stage p q15) => have q20 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q15 q19 q16 :);
                                                 have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run i)) q20 (Rep.reidx q5 q12) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                 (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run i)) q21 (Rep.reidx q7 q12) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _
                                                 (maps z) _ q13 q22 q14 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q23 :); have q37 := (fun (q17 : ShelfModel.Sample → Stamp)
                                                 (q18 : Rep q12.stage s q17) => have q36 := (fun (q25 : Reidx q12.stage) (q26 : (i : ShelfModel.Sample) → Atlas.Chip (q13 (q25.run i) (q15 (q25.run i)))) (q27 : Rep q25.stage c q26) =>
                                                 have q28 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q12.run (q25.run i))) (@Transfer.Prog.models_empty q25.stage) (Rep.reidx
                                                 (Rep.reidx q3 q12) q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q15 (q25.run i)) q28 (Rep.reidx q16 q25) :);
                                                 have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q4 (q12.run (q25.run i))) q29 (Rep.reidx (Rep.reidx q5 q12) q25) :); have q31 := (Transfer.Prog.models_push _
                                                 (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q6 (q12.run (q25.run i))) q30 (Rep.reidx (Rep.reidx q7 q12) q25) :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q13 (q25.run i)) q31 (@Rep.reidx _ _ _ _ q13 q14 q25) :); have q33 := (Transfer.Prog.models_push _ (fun ρ =>
                                                 Stamp) (fixed Stamp) _ s _ (fun i => q17 (q25.run i)) q32 (Rep.reidx q18 q25) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2))
                                                 (chip z p) _ c _ q26 q33 q27 :); have q35 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ (fixed ℝ) _ q34
                                                 (@Transfer.tr_std q25.stage Type ℝ) :); (Transfer.doneBase q25.stage _ q35 :) :); (Transfer.discharge _ _ (chip z p) _ _ q24 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                 (@Transfer.tr_std q12.stage Type Stamp) q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Nat.Primes) q39 :) :); (Transfer.discharge _ _
                                                 (atlases z) _ _ q11 q41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q44 :) :);
                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q46 :)
                                               exact Transfer.doneClose _ _ q48))

variable {s : Slot}

lemma altitude_mass (hs : z.Live s) :
    heval (z.cloud p) (z.altitude s) =ₐ[z.G.v] (s.a⁻¹ - s.b⁻¹) := by
  obtain ⟨l,r⟩ : let d := s.a⁻¹ - s.b⁻¹ - heval (z.cloud p) (z.altitude s)
                 0 ≤ d ∧ d ≤ 2*(z.dust p / s.a) := by
    have e : s.b ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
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
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 3 (slotCap z) 11 rfl rfl
                                have q15 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                                have q16 := Tropic.Mag.weak _ _ _ q5 _ _ q14 _ _ q9 (Tropic.Step.cost_lb q4 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q13) q15
                                have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) _ _
                                  (@Tropic.spot_intro q4 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 10 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 _ 9 _ 11 rfl rfl)
                                  (@Tropic.Op.subRow q4 _ _))
                                have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 8 (Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) 11 rfl rfl
                                have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 10 (Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)) 11 rfl rfl
                                have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z))) (Tropic.Op.leSub q4 (HB.b (Slot.I s)) (slotCap z)) (@And.left _ _ hs)
                                have q28 := And.right (And.right (Settings.gaps z.toSettings))
                                have q29 := @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (And.left q28)
                                have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) q2 q6) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                                have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (slotCap z) (floorWide z) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (floorWide z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                have q39 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 4 (floorWide z) 11 rfl rfl
                                have q40 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 5 (Tropic.Step.cost q4 (floorWide z)) 11 rfl rfl
                                have q41 := Tropic.Mag.weak _ _ _ q5 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q4 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q38) q15
                                have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q10)) _ q41
                                have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q42
                                have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q37 q8 _ q43 (@Tropic.checked q4 _ _ 11 rfl rfl)
                                have q45 := @Iff.mp _ (¬Tropic.Cmp q4 (floorWide z) (Scale.v (d z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                                have q47 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 6 (Scale.v (d z)) 11 rfl rfl
                                have q48 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                      (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6
                                  (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I s)) fun h =>
                                  Tropic.Op.sub q4 (HB.b (Slot.I s)) (slotCap z)))) }) 7 (Tropic.Step.cost q4 (Scale.v (d z))) 11 rfl rfl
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
    (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
       (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {s : Stamp}, s.b ≤ bar → let a₀ : Atlas fld p n bar := maps p; let this : IsTotallyComplex fld.K := hl; let this : Finite L := hf;
       let this : Fintype L := Fintype.ofFinite L; let this : Nonempty L := he; (OfNat.ofNat (nat_lit 0) ≤ s.a⁻¹ - s.b⁻¹ - (Atlas.measure (maps p)).eval fun (x : Atlas.Chip (maps p)) => Atlas.altitude
                                                                                   (maps p) s x) ∧ (s.a⁻¹ - s.b⁻¹ - (Atlas.measure (maps p)).eval fun (x : Atlas.Chip (maps p)) => Atlas.altitude (maps p) s x) ≤ Nat.cast
       (nat_lit 2) * (Mesh.err (maps p).g / s.a) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q4 := fixed StationField
        let q14 := z.toSettings
        let q28 := fixed ℝ
        let q54 := atlases z
        let q55 := maps z
        let q82 := (Slot.a s)⁻¹ - (Slot.b s)⁻¹
        let q83 := chip z p
        let q84 := heval (cloud z p) (altitude z s)
        have q85 := @instSubHy._proof_1 ℝ Real.instSub ((Slot.a s)⁻¹) ((Slot.b s)⁻¹)
        let q95 := opackOn (HFinset.pred (HMeasure.supp (cloud z p))) (altitude z s)
        have q177 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        let q178 := dust z p / Slot.a s
        have q180 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv (dust z p) (Slot.a s)
        have q239 := fun (q1 : ShelfModel.Stage) => have q237 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q235 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
          have q233 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q231 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
          (q10.run i)) => have q229 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14.L q12) => have q227 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
          have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q225 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage q14.n q17) => have q223 := (fun (q19 : Reidx q15.stage)
          (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage)
          (@Transfer.tr_std q19.stage ℕ 0) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 < ρ.2) _ _ q22 :); have q221 := (fun (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q15) q19) q24 :); have q219 := (fun
          (q26 : ShelfModel.Sample → ℝ) (q27 : Rep q24.stage q14.bar q26) => have q217 := (fun (q29 : Reidx q24.stage) (q30 : ∀ (i : ShelfModel.Sample), q26 (q29.run i) = q26 (q29.run i)) => have q32 := (Rep.reidx (Rep.reidx
          (Rep.reidx q31 q19) q24) q29 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run i))))))))
          (@Transfer.Prog.models_empty q29.stage) q32 :); have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q33 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q29 :); have q215 := (fun
          (q35 : Reidx q29.stage) (q36 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run i))))))))).K) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q14.L _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q37 q29) q35) :); have q39 := (Transfer.Prog.tr_readProp _
          (fun ρ => Finite ρ.2) _ _ q38 :); have q213 := (fun (q40 : Reidx q35.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run i)))))))) => have q48 := (Rep.reidx (Rep.reidx
          (Rep.reidx q27 q29) q35) q40 :); have q211 := (fun (q42 : Reidx q40.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))) =>
          have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))))) (@Transfer.Prog.models_empty q42.stage)
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q35) q40) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))) q44 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run
          (q42.run i))))) q47 (Rep.reidx q48 q42) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q210 := (fun (q51 : Reidx q42.stage)
          (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))))))) p (q17 (q19.run (q24.run (q29.run (q35.run (q40.run
          (q42.run (q51.run i)))))))) (q26 (q29.run (q35.run (q40.run (q42.run (q51.run i))))))) (q53 : Rep q51.stage q55 q52) => have q60 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) q51 :); have q208 := (fun (q56 : Reidx q51.stage) (q57 : ∀ (i : ShelfModel.Sample), q52 (q56.run i) = q52 (q56.run i)) => have q61 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run i))))))))))))) (@Transfer.Prog.models_empty q56.stage) (Rep.reidx q60 q56) :);
          have q62 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run i))))))))) q61 (@Rep.reidx _ _ _ _ _
          (@Rep.reidx _ _ _ _ _ q46 q51) q56) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run i))))))) q62 (@Rep.reidx _ q28 _ _ _
          (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run i)) q63
          (@Rep.reidx _ q54 _ q55 q52 q53 q56) :); have q206 := (fun (q58 : ShelfModel.Sample → Nat.Primes) (q59 : Rep q56.stage p q58) => have q65 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q58 q64 q59 :);
          have q66 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q65 :); have q67 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q66 q66 :); have q205 := (fun (q68 : Reidx q56.stage)
          (q69 : ∀ (i : ShelfModel.Sample), q52 (q56.run (q68.run i)) (q58 (q68.run i)) = q52 (q56.run (q68.run i)) (q58 (q68.run i))) => have q203 := (fun (q70 : ShelfModel.Sample → Stamp) (q71 : Rep q68.stage s q70) =>
          have q72 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q70 (@Transfer.Prog.models_empty q68.stage) q71 :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q72 :);
          have q74 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q70 i).toBand) (@Transfer.Prog.models_empty q68.stage) q73 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1
          (Slot.I s)) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.b s) _ (fun i => (q70 i).b) (@Transfer.Prog.models_empty q68.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run i)))))))) q76 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) q68) :);
          have q78 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :); have q202 := (fun (q79 : Reidx q68.stage) (q80 : ∀ (i : ShelfModel.Sample), (q70 (q79.run i)).b ≤ q26 (q29.run (q35.run (q40.run (q42.run (q51.run
          (q56.run (q68.run (q79.run i))))))))) => have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q79.stage) (@Transfer.tr_std q79.stage ℝ 0) :);
          have q86 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q70 (q79.run i)).toBand) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 s) _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q79.stage) (@Rep.reidx _ _ _ s q70 q71 q79))) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q86 :);
          have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.a s) _ (fun i => (q70 (q79.run i)).a) (@Transfer.Prog.models_empty q79.stage) q87 :); have q89 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instInvHy._proof_1 ℝ Real.instInv (Slot.a s)) _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ ((Slot.a s)⁻¹) _ (fun i => (q70 (q79.run i)).a⁻¹) (@Transfer.Prog.models_empty q79.stage) q89 :);
          have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.b s) _ (fun i => (q70 (q79.run i)).b) (@Transfer.Prog.models_empty q79.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q28 (HB.b._proof_1 (Slot.I s)) _ q86) :);
          have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@instInvHy._proof_1 ℝ Real.instInv (Slot.b s)) _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ ((Slot.b s)⁻¹) _ (fun i => (q70 (q79.run i)).b⁻¹) q90 q92 :);
          have q94 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q82 _ (fun i => (q70 (q79.run i)).a⁻¹ - (q70 (q79.run i)).b⁻¹) (@Transfer.Prog.models_empty q79.stage) (Transfer.Prog.rep_read _ _ _ _ _ q85 _ q93) :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run i)))))))))))))))
          (@Transfer.Prog.models_empty q79.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q79) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run
          (q79.run i))) q96 (Rep.reidx (Rep.reidx q59 q68) q79) :); have q98 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q46 q51) q56) q68) q79 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run i))))))))))) q97 q98 :); have q100 := (Rep.reidx (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _
          (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q56) q68) q79 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run
          (q79.run i))))))))) q99 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q79.run i)))) q101 (@Rep.reidx _ q54 _ q55 _
          (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q79) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type)
          (GermKit.U.standard Type) _ q83 _ (fun i => Atlas.Chip (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i))))) (@Transfer.Prog.models_empty q79.stage) q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _
          (@cloud._proof_1 qi1 z p) _ q102 :); have q106 := (@Transfer.Prog.models_push q79.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q83) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty q83) (cloud z p) (fun i => ⟨PUnit.unit, Atlas.Chip (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i))))⟩) (fun i => Atlas.measure (q52 (q56.run (q68.run (q79.run i))) (q58
          (q68.run (q79.run i))))) q104 q105 :); have q169 := (fun (q107 : Obj.El q83) (q108 : Reidx q79.stage) (q109 : (i : ShelfModel.Sample) → Atlas.Chip (q52 (q56.run (q68.run (q79.run (q108.run i)))) (q58 (q68.run (q79.run
          (q108.run i)))))) (q110 : Rep q108.stage q107 q109) => have q158 := (fun (q111 : ShelfModel.Stage) => have q156 := (fun (q112 : ShelfModel.Sample → StationField) (q113 : Rep q111 z.k q112) =>
          have q118 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ q112 (@Transfer.Prog.models_empty q111) q113 :); have q154 := (fun (q114 : ShelfModel.Sample → ℕ) (q115 : Rep q111 q14.n q114) =>
          have q119 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ q114 q118 q115 :); have q152 := (fun (q116 : ShelfModel.Sample → ℝ) (q117 : Rep q111 q14.bar q116) => have q120 := (Transfer.Prog.models_push _ (fun ρ =>
          ℝ) q28 _ q14.bar _ q116 q119 q117 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q120 :); have q151 := (fun (q122 : Reidx q111)
          (q123 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q112 (q122.run i)) p (q114 (q122.run i)) (q116 (q122.run i))) (q124 : Rep q122.stage q55 q123) => have q129 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) q4 _ z.k _ (fun i => q112 (q122.run i)) (@Transfer.Prog.models_empty q122.stage) (Rep.reidx q113 q122) :); have q149 := (fun (q125 : ShelfModel.Sample → Nat.Primes) (q126 : Rep q122.stage p q125) =>
          have q130 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q125 q129 q126 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q114 (q122.run i)) q130
          (Rep.reidx q115 q122) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q116 (q122.run i)) q131 (Rep.reidx q117 q122) :); have q133 := (Transfer.Prog.models_push _ (fun ρ =>
          (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ q123 q132 q124 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q133 :); have q147 := (fun (q127 : ShelfModel.Sample → Stamp)
          (q128 : Rep q122.stage s q127) => have q146 := (fun (q135 : Reidx q122.stage) (q136 : (i : ShelfModel.Sample) → Atlas.Chip (q123 (q135.run i) (q125 (q135.run i)))) (q137 : Rep q135.stage q107 q136) =>
          have q138 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q112 (q122.run (q135.run i))) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx (Rep.reidx q113 q122) q135) :);
          have q139 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q125 (q135.run i)) q138 (Rep.reidx q126 q135) :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q114
          (q122.run (q135.run i))) q139 (Rep.reidx (Rep.reidx q115 q122) q135) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q116 (q122.run (q135.run i))) q140 (Rep.reidx
          (Rep.reidx q117 q122) q135) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q123 (q135.run i)) q141 (@Rep.reidx _ q54 _ q55 q123 q124 q135) :);
          have q143 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q127 (q135.run i)) q142 (Rep.reidx q128 q135) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
          (ρ.1.2 ρ.1.1.1.1.2)) q83 _ q107 _ q136 q143 q137 :); have q145 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ q28 _ q144 (@Transfer.tr_std q135.stage Type ℝ) :);
          (Transfer.doneBase q135.stage _ q145 :) :); (Transfer.discharge _ _ q83 _ _ q134 q146 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q122.stage Type Stamp) q147 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q122.stage Type Nat.Primes) q149 :) :); (Transfer.discharge _ _ q54 _ _ q121 q151 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 Type ℝ) q152 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q111 Type ℕ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q111 (Type 1) StationField) q156 :) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
          (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run (q108.run i)))))))))))))))) (@Transfer.Prog.models_empty q108.stage) (@Rep.reidx _ q4 _ _ _
          (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q79) q108) :); have q160 := (Rep.reidx (Rep.reidx (Rep.reidx q59 q68) q79) q108 :); have q161 := (Transfer.Prog.models_push _ (fun ρ =>
          Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q79.run (q108.run i)))) q159 q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run
          (q51.run (q56.run (q68.run (q79.run (q108.run i)))))))))))) q161 (@Rep.reidx _ _ _ _ _ q98 q108) :); have q163 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run
          (q56.run (q68.run (q79.run (q108.run i)))))))))) q162 (@Rep.reidx _ q28 _ _ _ q100 q108) :); have q164 := (Rep.reidx (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q79) q108 :);
          have q165 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52 (q56.run (q68.run (q79.run (q108.run i))))) q163 q164 :); have q166 := (Transfer.Prog.models_push _
          (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q70 (q79.run (q108.run i))) q165 (Rep.reidx (Rep.reidx q71 q79) q108) :); have q167 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip
          (ρ.1.2 ρ.1.1.1.1.2)) q83 _ q107 _ q109 q166 q110 :); (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q158) _ q167 :) :); have q170 := (opackOn_rep q83 _ (altitude z s) _ _ (fun i x => Atlas.altitude (q52 (q56.run
          (q68.run (q79.run i))) (q58 (q68.run (q79.run i)))) (q70 (q79.run i)) x) q103 (@Transfer.tr_std q79.stage Type ℝ) q169 (HFinset.pred (HMeasure.supp (cloud z p))) :); have q171 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
          (Arr q83 q28) _ q95 _ (fun i x => Atlas.altitude (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i)))) (q70 (q79.run i)) x) q106 q170 :); have q172 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q83
          (cloud z p) q95) _ q171 :); have q173 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q84 _ (fun i => (Atlas.measure (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i))))).eval fun x => Atlas.altitude (q52 (q56.run
          (q68.run (q79.run i))) (q58 (q68.run (q79.run i)))) (q70 (q79.run i)) x) q94 q172 :); have q174 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q82 q84) _ q173 :); have q175 := (Transfer.Prog.models_push _
          (fun ρ => ℝ) q28 _ (q82 - q84) _ (fun i => (q70 (q79.run i)).a⁻¹ - (q70 (q79.run i)).b⁻¹ - (Atlas.measure (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i))))).eval fun x => Atlas.altitude (q52 (q56.run (q68.run
          (q79.run i))) (q58 (q68.run (q79.run i)))) (q70 (q79.run i)) x) q81 q174 :); have q176 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q175 :); have q179 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ 2 _ (fun i =>
          Nat.cast 2) (@Transfer.Prog.models_empty q79.stage) (@Transfer.tr_std q79.stage ℝ (Nat.cast 2)) :); have q181 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q58 (q68.run (q79.run i)))
          (@Transfer.Prog.models_empty q79.stage) (Rep.reidx (Rep.reidx q59 q68) q79) :); have q182 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run
          (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run i))))))))))))))) q181 (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q60 q56) q68) q79) :); have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run i))))))))))) q182 q98 :); have q184 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i =>
          q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run i))))))))) q183 q100 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q54 _ q55 _ (fun i => q52
          (q56.run (q68.run (q79.run i)))) q184 (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 _ (@Rep.reidx _ q54 _ q55 q52 q53 q56) q68) q79) :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@dust._proof_1 qi1 z p) _ q185 :);
          have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (dust z p) _ (fun i => Mesh.err (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i)))).g) (@Transfer.Prog.models_empty q79.stage) q186 :);
          have q188 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.a s) _ (fun i => (q70 (q79.run i)).a) q187 q87 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q178 _ (fun i => Mesh.err (q52 (q56.run (q68.run
          (q79.run i))) (q58 (q68.run (q79.run i)))).g / (q70 (q79.run i)).a) q179 (Transfer.Prog.rep_read _ _ _ _ _ q180 _ q188) :); have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul 2 q178) _ q189 :);
          have q191 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (q82 - q84) _ (fun i => (q70 (q79.run i)).a⁻¹ - (q70 (q79.run i)).b⁻¹ - (Atlas.measure (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i))))).eval fun x =>
          Atlas.altitude (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i)))) (q70 (q79.run i)) x) (@Transfer.Prog.models_empty q79.stage) q174 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (2 * q178) _
          (fun i => Nat.cast 2 * (Mesh.err (q52 (q56.run (q68.run (q79.run i))) (q58 (q68.run (q79.run i)))).g / (q70 (q79.run i)).a)) q191 q190 :); have q193 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q192 :);
          have q200 : (∀ (q194 : ShelfModel.Sample), let a₀ := q52 (q56.run (q68.run (q79.run q194))) (q58 (q68.run (q79.run q194))); let this := q36 (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run q194)))))); let this := q41 (q42.run
            (q51.run (q56.run (q68.run (q79.run q194))))); let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q56.run (q68.run (q79.run q194)))))))))))); let this := q43 (q51.run
            (q56.run (q68.run (q79.run q194)))); (0 ≤ (q70 (q79.run q194)).a⁻¹ - (q70 (q79.run q194)).b⁻¹ - (Atlas.measure (q52 (q56.run (q68.run (q79.run q194))) (q58 (q68.run (q79.run q194))))).eval fun x => Atlas.altitude (q52 (q56.run
            (q68.run (q79.run q194))) (q58 (q68.run (q79.run q194)))) (q70 (q79.run q194)) x) ∧ ((q70 (q79.run q194)).a⁻¹ - (q70 (q79.run q194)).b⁻¹ - (Atlas.measure (q52 (q56.run (q68.run (q79.run q194))) (q58 (q68.run
            (q79.run q194))))).eval fun x => Atlas.altitude (q52 (q56.run (q68.run (q79.run q194))) (q58 (q68.run (q79.run q194)))) (q70 (q79.run q194)) x) ≤ Nat.cast 2 * (Mesh.err (q52 (q56.run (q68.run (q79.run q194))) (q58 (q68.run
            (q79.run q194)))).g / (q70 (q79.run q194)).a)) := (fun (q194 : ShelfModel.Sample) => let q195 := (q56.run (q68.run (q79.run q194)) :); let q196 := (q42.run (q51.run q195) :); let q197 := (q40.run q196 :); let q198 := (q29.run
          (q35.run q197) :); (@q0 _ (q8 (q10.run (q15.run (q19.run (q24.run q198))))) _ _ (q25 q198) _ (q36 q197) (q41 q196) (q43 (q51.run q195)) (q52 q195) (q58 (q68.run (q79.run q194))) _ (q80 q194) :) :);
          have q201 := (Transfer.finish _ _ (Transfer.tr_and _ _ _ _ q176 q193) q200 :); (Transfer.doneBase q79.stage _ q201 :) :); (Transfer.dischargeProof _ _ _ e _ q78 q202 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q68.stage Type Stamp) q203 :) :); (Transfer.dischargeProof _ _ _ rfl _ q67 q205 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56.stage Type Nat.Primes) q206 :) :);
          (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ q54 _ q55 q55 q52 q52 q53 q53) q208 :) :); (Transfer.discharge _ _ q54 _ _ q50 q210 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q14) _
          (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q29) q35) q40)) q211 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q14) _ (Transfer.tr_fact (IsHFinite q14.L) _ q39) q213 :) :);
          (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q34 q215 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q217 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q24.stage Type ℝ) q219 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos q14) _ q23 q221 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q223 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q225 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q227 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q10.stage (Type 1) Type) q229 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q231 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q233 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q235 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q237 :)
        exact Transfer.doneClose _ _ q239); clear p s altitude_mass hs e; intro fld kit L n hn bar _ _ _ maps p s e a₀ _ _ _ _)
    exact a₀.altitude_clip e
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   let q4 := (Slot.a s)⁻¹
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   have q7 := Tropic.Op.subRow q6 (heval (cloud z p) (altitude z s)) (q4 - (Slot.b s)⁻¹)
   let q8 := heval (cloud z p) (altitude z s) - (q4 - (Slot.b s)⁻¹)
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := dust z p
   let q11 := Tropic.Step.one q6
   let q12 : (Hy ℝ) := hnatCast q2.n
   let q13 : (Tropic.Basis q6) := { base := 37, env := Tropic.fork q6 13 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q4 - (Slot.b s)⁻¹) fun h => heval (cloud z p) (altitude z s)))
                                      (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q4 - (Slot.b s)⁻¹ - heval (cloud z p) (altitude z s)) fun h => 2 * (q10 / Slot.a s)) (Tropic.fork q6 5 (fun h => q10 / Slot.a s) fun h => Tropic.Op.sub q6
                                      (q4 - (Slot.b s)⁻¹ - heval (cloud z p) (altitude z s)) (2 * (q10 / Slot.a s))))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q3) (Tropic.fork q6 8 (fun h => q11) fun h => q3))
                                      (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => hnatCast q2.T ^ 4) fun h => q12) (Tropic.fork q6 12 (fun h => q10) fun h => q4)))) (Tropic.fork q6 20 (Tropic.fork q6 16 (Tropic.fork q6 14 (fun h =>
     Tropic.Step.cost q6 (slotCap z)) (Tropic.fork q6 15 (fun h => slotCap z) fun h => q12⁻¹)) (Tropic.fork q6 18 (Tropic.fork q6 17 (fun h => hnatCast q2.T) fun h => floorWide z) (Tropic.fork q6 19 (fun h => Tropic.Step.cost q6
     (floorWide z)) fun h => Scale.v (d z)))) (Tropic.fork q6 24 (Tropic.fork q6 22 (Tropic.fork q6 21 (fun h => Tropic.Step.cost q6 (Scale.v (d z))) fun h => q2.bar) (Tropic.fork q6 23 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q6
     (Scale.v q2.h))) (Tropic.fork q6 26 (Tropic.fork q6 25 (fun h => Tropic.Op.sub q6 q10 (hexp (-q12))) fun h => hexp (-q12)) (Tropic.fork q6 27 (fun h => Tropic.Op.sub q6 (hexp (-q12)) q12⁻¹) fun h => Tropic.Op.sub q6 q4
     (slotCap z))))) }
   have q14 := Tropic.spot_intro q6 q13 1 (q4 - (Slot.b s)⁻¹) 37 rfl rfl
   have q15 := Tropic.spot_intro q6 q13 2 (heval (cloud z p) (altitude z s)) 37 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q8 37 rfl rfl) _ _ q14 _ _ q15 q7
   have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 3 _ 37 rfl rfl) _ _ q15 _ _ q14 (@Tropic.Op.subRow q6 _ _))
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro q6 q13 3 _ 37 rfl rfl) l
   have q20 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q18) (Tropic.Pack.spot (Nat.pow 37 3)) q19
   have q24 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q25 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q2.bar q11) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
   have q26 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q11 (And.left q24) (Tropic.Step.cmp_z _ _ _ _ q25)
   have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q13 _ _ (@Tropic.spot_intro q6 q13 4 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 5 _ 37 rfl rfl) 1 2 (@Tropic.Op.scaleMul q6 _ _ _ 1 2 rfl (@Tropic.Op.castRow q6 2)))
   have q29 := Tropic.Lin.rzPlus _ _ _ q28 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 4 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 3 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ _))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q13 _ q16 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 3 _ 37 rfl rfl) _ _ q15 _ _ q14 (@Tropic.Op.subRow q6 _ _))) _ q29
   have q31 := Tropic.spot_intro q6 q13 5 (q10 / Slot.a s) 37 rfl rfl
   let q33 := Tropic.Step.two q6
   have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.sharp) (hnatCast q2.T) q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q2))
   have q37 := fun (q34 : (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :)) => have q36 := (@Iff.mp (Tropic.Good q6 false false (hnatCast q2.T ^ 4) :) (Tropic.Good q6 false false (hnatCast q2.T))
     (@Tropic.Step.pow_zero_link q6 _ _ 3 rfl) q34 :); (Tropic.Step.cmp_z _ _ _ _ q35 q36 :)
   have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl)
   let q39 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2.sharp) (slotCap z)) (floorWide z)) (Scale.v (d z))) (Scale.v q2.r)) (Scale.v q2.h)
   have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) 5
   have q41 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q43 := Tropic.Mag.ofUnit _ _ q33 _ (Tropic.Mag.negUnit _ _ _ q38)
   have q44 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.h) q3 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q24))
   have q45 := Tropic.Step.cmp_link _ q33 _ _ (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q44)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q6 q33 q3 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
   have q52 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))))) 37 rfl rfl
   have q54 := fun (q42 : Tropic.Cmp q6 q33 (Tropic.Step.cost q6 q3) q11) => have q46 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) q42 q45
     (Tropic.Mag.rootMark q6 q33) :); have q47 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q43 _ q46) (@Tropic.checked q6 q13 _ 37 rfl rfl) :);
     have q48 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.weak q6 q13 q33 q33 q3 _ (Tropic.spot_intro q6 q13 9 q3 37 rfl rfl) _ _
     (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.rootMark q6 q33)) :); have q50 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q33 _ q38) _ q49 :);
     have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 9 q3 37 rfl rfl) q51 q26 _ q50 q52 :); (Tropic.Mag.finish _ _ q53 :)
   have q55 := Tropic.Mag.weak _ _ _ q33 _ _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 9 q3 37 rfl rfl) (Tropic.Step.cost_ub _ _ q54) q45 (Tropic.Mag.twoMark q6 q39)
   have q56 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q39 _ _ (@Tropic.Mag.leftMark q6 q39 _ _ (@Tropic.Mag.rootMark q6 q39)))
   have q57 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
   have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 9 q3 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q44) q57
   have q59 := Tropic.Mag.plus _ _ _ _ q41 _ (Tropic.Mag.plus _ _ _ _ q55 _ q58)
   have q60 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) _ q59 (@Tropic.checked q6 q13 _ 37 rfl rfl)
   let q63 := Tropic.Step.zero q6
   have q65 := fun (q62 : Tropic.Good q6 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q63 q10) (@And.left _ _ (@dust_fine qi1 z p)) (Tropic.Step.of_zero q6 q10 true q62)
   have q68 := fun (q66 : Tropic.Good q6 false false q4) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q6 q63 (HB.a (Slot.I s))) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 _ q4 rfl _ _) (@Tropic.Step.of_zero q6 q4 _ q66))
   have q69 := Tropic.Step.prod_nz q6 q10 q4 (q10 / Slot.a s) (Tropic.Op.divRow q6 q10 (HB.a (Slot.I s))) q65 q68
   have q70 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q13 12 q10 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 13 q4 37 rfl rfl) _ _ q31 (Tropic.Op.divRow q6 q10 (HB.a (Slot.I s))) q69
   have q71 := Tropic.spot_intro q6 q13 14 (Tropic.Step.cost q6 (slotCap z)) 37 rfl rfl
   have q72 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
   have q73 := Tropic.spot_intro q6 q13 15 (slotCap z) 37 rfl rfl
   have q74 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (slotCap z) q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q75 := Tropic.Mag.weak _ _ _ q33 _ _ q73 _ _ q71 (Tropic.Step.cost_lb q6 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q6 q39)
   have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q71 q72) _ q75
   have q77 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q70) _ q76
   have q79 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.sharp) q12 (hnatCast q2.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q2))
   have q80 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q13 11 q12 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 16 (q12⁻¹) 37 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79)
   have q81 := Tropic.Mag.ofUnit _ _ q39 _ (Tropic.Mag.negUnit _ _ _ q80)
   have q82 := Tropic.Mag.ofUnit _ _ q39 _ (@Tropic.Mag.negUnit q6 q13 _ (@Tropic.Mag.ofPow q6 q13 _ _ (@Tropic.spot_intro q6 q13 17 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 10 _ 37 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q6 _ _ q11 q35)))
   have q83 := Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.times q6 q13 q39 _ (@Tropic.Mag.strong q6 q13 q39 _ q11 _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 17 _ 37 rfl rfl) q35 q26) 4)
   have q85 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 25 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 26 _ 37 rfl rfl) q10 _
     (Tropic.spot_intro q6 q13 12 q10 37 rfl rfl) (@Tropic.Op.subRow q6 q10 _)) _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 27 _ 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 16 (q12⁻¹) 37 rfl rfl) _ _
     (@Tropic.spot_intro q6 q13 26 _ 37 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
   have q86 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q10 (hexp (-q12)))) (@Tropic.Op.leSub q6 q10 _) (@And.left _ _ (@And.right _ _ (@dust_fine qi1 z p)))
   have q87 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q13 25 _ 37 rfl rfl) q86
   have q88 := Tropic.Lin.plus _ _ _ _ _ q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25))) q87
   have q90 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (hexp (-q12)) q12⁻¹)) (@Tropic.Op.leSub q6 _ _) (@And.right _ _ (@And.right _ _ (@dust_fine qi1 z p)))
   have q91 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q6 q13 27 _ 37 rfl rfl) q90
   have q94 := fun (q84 : ¬Tropic.Cmp q6 q33 q10 q12⁻¹) => have q89 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q13 16 (q12⁻¹) 37 rfl rfl) q84 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 16))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27))) q91 :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 37 12)) (Tropic.spot_intro q6 q13 12 q10 37 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.Pack.spot (Nat.pow 37 26)))
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 27)) (Tropic.Pack.spot
                                                                                            (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 26))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 25)))) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))))
                                                                                            (Tropic.Lin.plus _ _ _ _ _ q88 _ q92) 0 (@Tropic.checked q6 q13 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q63 q10) (@And.left _ _
     (@dust_fine qi1 z p))) :)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 12 q10 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 16 (q12⁻¹) 37 rfl rfl) (Classical.byContradiction q94) q65 (Tropic.Mag.twoMark q6 q39)
   have q99 := Tropic.spot_intro q6 q13 28 (Tropic.Op.sub q6 q4 (slotCap z)) 37 rfl rfl
   have q100 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q4 (slotCap z))) (Tropic.Op.leSub q6 q4 (slotCap z)) (And.left (@And.right _ _ hs))
   have q105 := fun (q103 : Tropic.Good q6 true true q4) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s))) (Tropic.Op.ltNot q6 q63 (HB.a (Slot.I s))) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 _ q4 rfl _ _) q103)
   have q107 := fun (q98 : ¬Tropic.Promo q6 true q4 (slotCap z)) => have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q73 q98) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 28))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q99 q100) :); have q102 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q13 _ q4 _ (@Tropic.Lin.radd q6 q13 _ _ (@Tropic.spot_intro q6 q13 28 _ 37 rfl rfl) _ _ q73 q4 _
     (Tropic.spot_intro q6 q13 13 q4 37 rfl rfl) (@Tropic.Op.subRow q6 q4 _))) _ q101 :); (Tropic.Lin.finish q6 q13 true q4 true (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.spot_intro q6 q13 13 q4 37 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 28)) (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 37 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 37 28))))) q102 0 (@Tropic.checked q6 q13 _ 37 rfl rfl) q105 :)
   have q108 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107)
   have q109 := Tropic.Mag.weak _ _ _ q33 _ _ (Tropic.spot_intro q6 q13 13 q4 37 rfl rfl) _ _ q73 q108 q68 (Tropic.Mag.twoMark q6 q39)
   have q113 := Tropic.spot_intro q6 q13 18 (floorWide z) 37 rfl rfl
   have q114 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap z) (floorWide z) q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q115 := Tropic.spot_intro q6 q13 19 (Tropic.Step.cost q6 (floorWide z)) 37 rfl rfl
   have q116 := Tropic.Mag.marked _ _ _ _ _ q115 (@Tropic.Mag.rightMark q6 q39 _ _ q56)
   have q117 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (floorWide z) q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q118 := Tropic.Mag.weak _ _ _ q33 _ _ q113 _ _ q115 (Tropic.Step.cost_lb q6 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q117) (Tropic.Mag.twoMark q6 q39)
   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ q113 q114 q26 _ q119 (@Tropic.checked q6 q13 _ 37 rfl rfl)
   have q121 := Tropic.spot_intro q6 q13 20 (Scale.v (d z)) 37 rfl rfl
   have q122 := @Iff.mp _ (¬Tropic.Cmp q6 (floorWide z) (Scale.v (d z)) q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q123 := Tropic.spot_intro q6 q13 21 (Tropic.Step.cost q6 (Scale.v (d z))) 37 rfl rfl
   have q124 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q39 _ _ (@Tropic.Mag.leftMark q6 q39 _ _ (@Tropic.Mag.rootMark q6 q39)))
   have q125 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) (Scale.v (d z)) q11) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
   have q126 := Tropic.Mag.weak _ _ _ q33 _ _ q121 _ _ q123 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q39)
   have q127 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q123 q124) _ q126
   have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ q127
   have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ q121 q122 q26 _ q128 (@Tropic.checked q6 q13 _ 37 rfl rfl)
   have q131 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 22 q2.bar 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) (And.left q24) (Tropic.Step.cmp_z _ _ _ _ q25) (@Tropic.Mag.rightMark q6 q39 _ _
     (@Tropic.Mag.leftMark q6 q39 _ _ (@Tropic.Mag.rootMark q6 q39)))
   have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 22 q2.bar 37 rfl rfl) q25 q26 _ q131 (@Tropic.checked q6 q13 _ 37 rfl rfl)
   have q133 := Tropic.spot_intro q6 q13 23 (Scale.v q2.h) 37 rfl rfl
   have q134 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q13 24 _ 37 rfl rfl) (@Tropic.Mag.rightMark q6 q39 _ _ (@Tropic.Mag.rootMark q6 q39))
   have q135 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.r) (Scale.v q2.h) q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q24))
   have q136 := Tropic.Mag.weak _ _ _ q33 _ _ q133 _ _ (@Tropic.spot_intro q6 q13 24 _ 37 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q6 q39)
   have q137 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ (Tropic.Mag.plus _ _ _ _ q134 _ q136)
   have q138 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ q133 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q24))) q26 _ q137 (@Tropic.checked q6 q13 _ 37 rfl rfl)
   have q140 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ (@Tropic.Mag.plus q6 q13 q39 _ (@Tropic.Mag.marked q6 q13 q39 q3 _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) q60) _ (@Tropic.Mag.weak q6 q13 q39 q33 q3 _
     (Tropic.spot_intro q6 q13 9 q3 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 7 _ 37 rfl rfl) (Tropic.Step.cost_lb q6 q3) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q6 q39)))
   have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 9 q3 37 rfl rfl) q44 q26 _ q140 q52
   have q145 := Tropic.spot_intro q6 q13 6 (Tropic.Op.sub q6 (q4 - (Slot.b s)⁻¹ - heval (cloud z p) (altitude z s)) (2 * (q10 / Slot.a s))) 37 rfl rfl
   have q146 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (q4 - (Slot.b s)⁻¹ - heval (cloud z p) (altitude z s)) (2 * (q10 / Slot.a s)))) (@Tropic.Op.leSub q6 _ _) r
   have q155 := fun (q1 : ¬AlmostEq q3 (heval (cloud z p) (altitude z s)) (q4 - (Slot.b s)⁻¹)) => have q23 := (fun (q22 : ¬Tropic.Cmp q6 q3 q11 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q22) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q13 8 q11 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q8 37 rfl rfl) (Classical.byContradiction q23) q26 q60 :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q40 _ q61) _ q77 :);
     have q96 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 :); have q143 := (fun (q32 : Tropic.Cmp q6 q33 q8 (q10 / Slot.a s)) => have q97 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q13 0 q8 37 rfl rfl) _ _ q31 q32 q96 (Tropic.Mag.twoMark q6 q39) :); have q110 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q97 _ q109) :); have q111 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q81 _ q83) _ q110 :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q13 10 _ 37 rfl rfl) _ _ (Tropic.spot_intro q6 q13 11 q12 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@Settings.bounds q2))) q37 _ (Tropic.Mag.plus _ _ _ _ q78 _ q111) (@Tropic.checked q6 q13 _ 37 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q112 q120) q129 :);
     have q139 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q130 q132) q138 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q141) :) :); have q144 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q31 q143) 2 :); have q147 := (Tropic.Lin.plus _ _ _ _ _ q144 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q145 q146) :);
     have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q30) _ q147 :); have q150 := (fun (q27 : ¬Tropic.Good q6 true false q8) => Tropic.Lin.finish q6 q13 true q8 false (Tropic.Pack.spot (Nat.pow 37 0))
     (Tropic.spot_intro q6 q13 0 q8 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 6))
     (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 6))))) q148 0 (@Tropic.checked q6 q13 _ 37 rfl rfl) q27 :); have q153 := (fun (q21 : Tropic.Good q6 true true q8) => have q151 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q150) q21 :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q23) q26 q151 :) :); (Tropic.Lin.finish q6 q13 true q8 true (Tropic.Pack.spot (Nat.pow 37 0)) (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
                                                                                      (Nat.pow 37 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1)))))) (Tropic.Pack.spot (Nat.pow 37 3))) q20 0
                                                                                      (@Tropic.checked q6 q13 _ 37 rfl rfl) q153 :)
   exact Classical.byContradiction q155)


lemma altitude_total (hp : z.Has p) (hs : z.Live s)
    {d : ℝˢ} (md : z.G.Mod d) (f : z.Cell p → ℝˢ) (hf : Native f)
    (on : ∀ c : z.Cell p, c.Lit s → f c =ₐ[z.G.v] d / c.pitch s)
    (off : ∀ c : z.Cell p, ¬ c.Lit s → f c =ₐ[z.G.v] 0) :
    heval (z.cloud p) f =ₐ[z.G.v] d * (s.a⁻¹ - s.b⁻¹) := by
  have := z.mod_cloud hp
  refine (fun (h : heval (z.cloud p) f =ₐ[z.G.v] _) => h.trans) ?_ ((z.altitude_mass (p := p) hs).mul_left md)
  rw [← eval_mulNative (f := z.altitude (p := p) s) (hf := by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                                 (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {s : Stamp}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip (capture_3 p)), Atlas.altitude
                                                                 (capture_3 p) s i = f' i from (by
                                                                  set_option backward.isDefEq.respectTransparency false in
                                                                  rename_i qi1 _ _
                                                                  let q10 := fixed ℝ
                                                                  let q18 := atlases z
                                                                  let q27 := chip z p
                                                                  let q32 := Arr q27 q10
                                                                  have q127 := fun (q1 : ShelfModel.Stage) => have q125 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _
                                                                    (fun ρ => StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q123 := (fun (q4 : ShelfModel.Sample → Nat.Primes)
                                                                    (q5 : Rep q1 p q4) => have q121 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                    (fixed ℕ) _ z.n _ q6 q11 q7 :); have q119 := (fun (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ℝ) q10 _ z.bar _ q8 q12 q9 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q118 := (fun
                                                                    (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) (q17 : Rep q15.stage (maps z) q16) =>
                                                                    have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                                    (Rep.reidx q3 q15) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q21 (Rep.reidx q5 q15) :);
                                                                    have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q22 (Rep.reidx q7 q15) :); have q24 := (Transfer.Prog.models_push _
                                                                    (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q23 (Rep.reidx q9 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q16 q24 q17 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q25 :);
                                                                    have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q27 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i))))
                                                                    (@Transfer.Prog.models_empty q15.stage) q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q28
                                                                    (@Transfer.tr_std q15.stage Type ℝ) :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q116 := (fun (q19 : ShelfModel.Sample → Stamp)
                                                                    (q20 : Rep q15.stage s q19) => have q110 := (fun (q31 : Obj.El q32) (q33 : Reidx q15.stage) (q34 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q33.run i) (q4 (q15.run
                                                                    (q33.run i)))) → ℝ) (q35 : Rep q33.stage q31 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run
                                                                    (q33.run i))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q3 q15) q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                    (fun i => q4 (q15.run (q33.run i))) q36 (Rep.reidx (Rep.reidx q5 q15) q33) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run
                                                                    (q33.run i))) q37 (Rep.reidx (Rep.reidx q7 q15) q33) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q33.run i))) q38
                                                                    (Rep.reidx (Rep.reidx q9 q15) q33) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16
                                                                    (q33.run i)) q39 (@Rep.reidx _ q18 _ _ q16 q17 q33) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q40 :); have q108 := (fun
                                                                    (q42 : Obj.El q27) (q43 : Reidx q33.stage) (q44 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run (q43.run i))))))
                                                                    (q45 : Rep q43.stage q42 q44) => have q93 := (fun (q46 : ShelfModel.Stage) => have q91 := (fun (q47 : ShelfModel.Sample → StationField) (q48 : Rep q46 z.k q47) =>
                                                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q47 (@Transfer.Prog.models_empty q46) q48 :); have q89 := (fun
                                                                    (q49 : ShelfModel.Sample → ℕ) (q50 : Rep q46 z.n q49) => have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q49 q53 q50 :); have q87 := (fun
                                                                    (q51 : ShelfModel.Sample → ℝ) (q52 : Rep q46 z.bar q51) => have q55 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q51 q54 q52 :);
                                                                    have q56 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q55 :); have q86 := (fun (q57 : Reidx q46)
                                                                    (q58 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q47 (q57.run i)) p (q49 (q57.run i)) (q51 (q57.run i))) (q59 : Rep q57.stage (maps z) q58) =>
                                                                    have q64 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q47 (q57.run i)) (@Transfer.Prog.models_empty q57.stage)
                                                                    (Rep.reidx q48 q57) :); have q84 := (fun (q60 : ShelfModel.Sample → Nat.Primes) (q61 : Rep q57.stage p q60) => have q65 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Nat.Primes) hPrimes _ p _ q60 q64 q61 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q49 (q57.run i)) q65 (Rep.reidx q50 q57) :);
                                                                    have q67 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q51 (q57.run i)) q66 (Rep.reidx q52 q57) :); have q68 := (Transfer.Prog.models_push _
                                                                    (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ q58 q67 q59 :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip
                                                                    (ρ.2 ρ.1.1.1.2)) _ _ q68 :); have q82 := (fun (q62 : ShelfModel.Sample → Stamp) (q63 : Rep q57.stage s q62) => have q81 := (fun (q70 : Reidx q57.stage)
                                                                    (q71 : (i : ShelfModel.Sample) → Atlas.Chip (q58 (q70.run i) (q60 (q70.run i)))) (q72 : Rep q70.stage q42 q71) => have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    StationField) (fixed StationField) _ z.k _ (fun i => q47 (q57.run (q70.run i))) (@Transfer.Prog.models_empty q70.stage) (Rep.reidx (Rep.reidx q48 q57) q70) :);
                                                                    have q74 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q60 (q70.run i)) q73 (Rep.reidx q61 q70) :); have q75 := (Transfer.Prog.models_push _
                                                                    (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q49 (q57.run (q70.run i))) q74 (Rep.reidx (Rep.reidx q50 q57) q70) :); have q76 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    ℝ) q10 _ z.bar _ (fun i => q51 (q57.run (q70.run i))) q75 (Rep.reidx (Rep.reidx q52 q57) q70) :); have q77 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q58 (q70.run i)) q76 (@Rep.reidx _ q18 _ _ q58 q59 q70) :);
                                                                    have q78 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q62 (q70.run i)) q77 (Rep.reidx q63 q70) :);
                                                                    have q79 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q27 _ q42 _ q71 q78 q72 :); have q80 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                                    Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ q10 _ q79 (@Transfer.tr_std q70.stage Type ℝ) :); (Transfer.doneBase q70.stage _ q80 :) :);
                                                                    (Transfer.discharge _ _ q27 _ _ q69 q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q57.stage Type Stamp) q82 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q57.stage Type Nat.Primes) q84 :) :); (Transfer.discharge _ _ q18 _ _ q56 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q46 Type ℝ) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q46 Type ℕ) q89 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q46 (Type 1) StationField) q91 :) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run
                                                                    (q33.run (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q33) q43) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                    Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q33.run (q43.run i)))) q94 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q33) q43) :); have q96 := (Transfer.Prog.models_push _
                                                                    (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q33.run (q43.run i)))) q95 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q33) q43) :);
                                                                    have q97 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q33.run (q43.run i)))) q96 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q33) q43) :);
                                                                    have q98 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ (maps z) _ (fun i => q16 (q33.run (q43.run i))) q97
                                                                    (@Rep.reidx _ q18 _ _ _ (@Rep.reidx _ q18 _ _ q16 q17 q33) q43) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q19 (q33.run
                                                                    (q43.run i))) q98 (Rep.reidx (Rep.reidx q20 q33) q43) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q27 _ q42 _ q44 q99 q45 :);
                                                                    have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q93) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                    (GermKit.U.standard Type) _ q27 _ (fun i => Atlas.Chip (q16 (q33.run (q43.run i)) (q4 (q15.run (q33.run (q43.run i)))))) (@Transfer.Prog.models_empty q43.stage)
                                                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q98) :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q102
                                                                    (@Transfer.tr_std q43.stage Type ℝ) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q32 _ q31 _ (fun i => q34 (q43.run i)) q103 (Rep.reidx q35 q43) :);
                                                                    have q105 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q27 _ q42 _ q44 q104 q45 :); have q106 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                    (@ieval._proof_1 q27 q10 q31 q42) _ q105 :); (Transfer.tr_eq _ _ (altitude z s q42) (ieval q31 q42) _ _ q101 q106 :) :); (@Transfer.tr_all q33.stage q27 (fun i =>
                                                                    Atlas.Chip (q16 (q33.run i) (q4 (q15.run (q33.run i))))) (fun i => altitude z s i = ieval q31 i) (fun i i_1 => Atlas.altitude (q16 (q33.run i) (q4 (q15.run (q33.run i))))
                                                                    (q19 (q33.run i)) i_1 = q34 i i_1) q41 q108 :) :); have q111 := (@Transfer.tr_ex q15.stage q32 (fun i => Atlas.Chip (q16 i (q4 (q15.run i))) → ℝ) (fun f' =>
                                                                    ∀ (i : Obj.El q27), altitude z s i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q16 i (q4 (q15.run i)))), Atlas.altitude (q16 i (q4 (q15.run i)))
                                                                    (q19 i) i_1 = f' i_1) q30 q110 :); have q114 := (fun (q112 : ShelfModel.Sample) => @q0 (q2 (q15.run q112)) (q4 (q15.run q112)) (q6 (q15.run q112)) (q8 (q15.run q112))
                                                                    (q16 q112) (q19 q112) :); have q115 := (Transfer.finish (Native (I := q27) (altitude z s)) _ q111 q114 :); (Transfer.doneBase q15.stage _ q115 :) :);
                                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type Stamp) q116 :) :); (Transfer.discharge _ _ q18 _ _ q14 q118 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q1 Type ℝ) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q121 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                    (@Transfer.tr_std q1 Type Nat.Primes) q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q125 :)
                                                                  exact Transfer.doneClose _ _ q127); rename_i qc1 _; clear p s altitude_total hp hs f hf on off this qc1; intro capture p capture capture capture s); exact ⟨_,fun _ => rfl⟩)]
  apply eval_aeqNative _ (z.G.mod_mass (z.cloud p)) hf (by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
                                                              (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {d : ℝ} {s : Stamp}, ∃ (f' : Atlas.Chip (capture_3 p) → ℝ), ∀ (i : Atlas.Chip
                                                              (capture_3 p)), d * Atlas.altitude (capture_3 p) s i = f' i from (by
                                                               set_option backward.isDefEq.respectTransparency false in
                                                               rename_i qi1
                                                               let q10 := fixed ℝ
                                                               let q19 := atlases z
                                                               let q30 := chip z p
                                                               let q35 := Arr q30 q10
                                                               have q136 := fun (q1 : ShelfModel.Stage) => have q134 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 StationField) (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q132 := (fun (q4 : ShelfModel.Sample → Nat.Primes) (q5 : Rep q1 p q4) =>
                                                                 have q130 := (fun (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q1 z.n q6) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ q6 q11 q7 :); have q128 := (fun
                                                                 (q8 : ShelfModel.Sample → ℝ) (q9 : Rep q1 z.bar q8) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ q8 q12 q9 :);
                                                                 have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q126 := (fun (q15 : Reidx q1)
                                                                 (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q6 (q15.run i)) (q8 (q15.run i))) => let q18 := (q15.stage :); fun (q17 : Rep q18
                                                                 (maps z) q16) => have q24 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q18)
                                                                 (Rep.reidx q3 q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run i)) q24 (Rep.reidx q5 q15) :);
                                                                 have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run i)) q25 (Rep.reidx q7 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℝ) q10 _ z.bar _ (fun i => q8 (q15.run i)) q26 (Rep.reidx q9 q15) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _
                                                                 (maps z) _ q16 q27 q17 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q28 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q30 _ (fun i => Atlas.Chip (q16 i (q4 (q15.run i)))) (@Transfer.Prog.models_empty q18) q29 :); have q32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Type) (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q31 (@Transfer.tr_std q18 Type ℝ) :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :);
                                                                 have q124 := (fun (q20 : ShelfModel.Sample → ℝ) (q21 : Rep q18 d q20) => have q122 := (fun (q22 : ShelfModel.Sample → Stamp) (q23 : Rep q18 s q22) => have q116 := (fun
                                                                 (q34 : Obj.El q35) (q36 : Reidx q18) (q37 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q36.run i) (q4 (q15.run (q36.run i)))) → ℝ) (q38 : Rep q36.stage q34 q37) =>
                                                                 have q39 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q36.run i))) (@Transfer.Prog.models_empty q36.stage)
                                                                 (Rep.reidx (Rep.reidx q3 q15) q36) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q4 (q15.run (q36.run i))) q39 (Rep.reidx
                                                                 (Rep.reidx q5 q15) q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q36.run i))) q40 (Rep.reidx
                                                                 (Rep.reidx q7 q15) q36) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q36.run i))) q41 (Rep.reidx (Rep.reidx q9 q15) q36) :);
                                                                 have q43 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q16 (q36.run i)) q42
                                                                 (@Rep.reidx q18 q19 _ _ q16 q17 q36) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q43 :); have q114 := (fun (q45 : Obj.El q30)
                                                                 (q46 : Reidx q36.stage) (q47 : (i : ShelfModel.Sample) → Atlas.Chip (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i)))))) (q48 : Rep q46.stage q45 q47) =>
                                                                 have q49 := (@instMulHy._proof_1 ℝ Real.instMul d (altitude z s q45) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ d _ (fun i => q20 (q36.run (q46.run i)))
                                                                 (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx q21 q36) q46) :); have q98 := (fun (q51 : ShelfModel.Stage) => have q96 := (fun
                                                                 (q52 : ShelfModel.Sample → StationField) (q53 : Rep q51 z.k q52) => have q58 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ q52
                                                                 (@Transfer.Prog.models_empty q51) q53 :); have q94 := (fun (q54 : ShelfModel.Sample → ℕ) (q55 : Rep q51 z.n q54) => have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                 (fixed ℕ) _ z.n _ q54 q58 q55 :); have q92 := (fun (q56 : ShelfModel.Sample → ℝ) (q57 : Rep q51 z.bar q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℝ) q10 _ z.bar _ q56 q59 q57 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q60 :); have q91 := (fun
                                                                 (q62 : Reidx q51) (q63 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q52 (q62.run i)) p (q54 (q62.run i)) (q56 (q62.run i))) (q64 : Rep q62.stage (maps z) q63) =>
                                                                 have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q52 (q62.run i)) (@Transfer.Prog.models_empty q62.stage)
                                                                 (Rep.reidx q53 q62) :); have q89 := (fun (q65 : ShelfModel.Sample → Nat.Primes) (q66 : Rep q62.stage p q65) => have q70 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Nat.Primes) hPrimes _ p _ q65 q69 q66 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q54 (q62.run i)) q70 (Rep.reidx q55 q62) :);
                                                                 have q72 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q56 (q62.run i)) q71 (Rep.reidx q57 q62) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ q63 q72 q64 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q73 :);
                                                                 have q87 := (fun (q67 : ShelfModel.Sample → Stamp) (q68 : Rep q62.stage s q67) => have q86 := (fun (q75 : Reidx q62.stage) (q76 : (i : ShelfModel.Sample) → Atlas.Chip (q63
                                                                 (q75.run i) (q65 (q75.run i)))) (q77 : Rep q75.stage q45 q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q52
                                                                 (q62.run (q75.run i))) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx (Rep.reidx q53 q62) q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 Nat.Primes) hPrimes _ p _ (fun i => q65 (q75.run i)) q78 (Rep.reidx q66 q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q54 (q62.run
                                                                 (q75.run i))) q79 (Rep.reidx (Rep.reidx q55 q62) q75) :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ z.bar _ (fun i => q56 (q62.run (q75.run i))) q80
                                                                 (Rep.reidx (Rep.reidx q57 q62) q75) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q63
                                                                 (q75.run i)) q81 (@Rep.reidx _ q19 _ _ q63 q64 q75) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q67 (q75.run i)) q82
                                                                 (Rep.reidx q68 q75) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q45 _ q76 q83 q77 :); have q85 := (Transfer.Prog.fits _
                                                                 (fun ρ => ℝ) (fun ρ => Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ q10 _ q84 (@Transfer.tr_std q75.stage Type ℝ) :); (Transfer.doneBase q75.stage _ q85 :) :);
                                                                 (Transfer.discharge _ _ q30 _ _ q74 q86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q62.stage Type Stamp) q87 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q62.stage Type Nat.Primes) q89 :) :); (Transfer.discharge _ _ q19 _ _ q61 q91 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                 (@Transfer.tr_std q51 Type ℝ) q92 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51 Type ℕ) q94 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q51
                                                                 (Type 1) StationField) q96 :) :); have q99 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ z.k _ (fun i => q2 (q15.run (q36.run (q46.run i))))
                                                                 (@Transfer.Prog.models_empty q46.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q36) q46) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                                                 (fun i => q4 (q15.run (q36.run (q46.run i)))) q99 (Rep.reidx (Rep.reidx (Rep.reidx q5 q15) q36) q46) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                 (fixed ℕ) _ z.n _ (fun i => q6 (q15.run (q36.run (q46.run i)))) q100 (Rep.reidx (Rep.reidx (Rep.reidx q7 q15) q36) q46) :); have q102 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 ℝ) q10 _ z.bar _ (fun i => q8 (q15.run (q36.run (q46.run i)))) q101 (Rep.reidx (Rep.reidx (Rep.reidx q9 q15) q36) q46) :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                 (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ (maps z) _ (fun i => q16 (q36.run (q46.run i))) q102 (@Rep.reidx _ q19 _ _ _
                                                                 (@Rep.reidx q18 q19 _ _ q16 q17 q36) q46) :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q22 (q36.run (q46.run i))) q103
                                                                 (Rep.reidx (Rep.reidx q23 q36) q46) :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) q30 _ q45 _ q47 q104 q48 :);
                                                                 have q106 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q98) _ q105 :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q10 _ (altitude z s q45) _
                                                                 (fun i => Atlas.altitude (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run (q46.run i))))) (q22 (q36.run (q46.run i))) (q47 i)) q50 q106 :);
                                                                 have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q30 _ (fun i => Atlas.Chip (q16 (q36.run (q46.run i)) (q4 (q15.run (q36.run
                                                                 (q46.run i)))))) (@Transfer.Prog.models_empty q46.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q103) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                 (GermKit.U.standard Type) _ q10 _ (fun i => ℝ) q108 (@Transfer.tr_std q46.stage Type ℝ) :); have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q35 _ q34 _
                                                                 (fun i => q37 (q46.run i)) q109 (Rep.reidx q38 q46) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q30 _ q45 _ q47 q110 q48 :);
                                                                 have q112 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q30 q10 q34 q45) _ q111 :); (Transfer.tr_eq _ _ _ (ieval q34 q45) _ _
                                                                 (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q107) q112 :) :); (@Transfer.tr_all q36.stage q30 (fun i => Atlas.Chip (q16 (q36.run i) (q4 (q15.run (q36.run i))))) (fun i =>
                                                                 d * altitude z s i = ieval q34 i) (fun i i_1 => q20 (q36.run i) * Atlas.altitude (q16 (q36.run i) (q4 (q15.run (q36.run i)))) (q22
                                                                 (q36.run i)) i_1 = q37 i i_1) q44 q114 :) :); have q117 := (@Transfer.tr_ex q18 q35 (fun i => Atlas.Chip (q16 i (q4 (q15.run i))) → ℝ) (fun f' =>
                                                                 ∀ (i : Obj.El q30), d * altitude z s i = ieval f' i) (fun i f' => ∀ (i_1 : Atlas.Chip (q16 i (q4 (q15.run i)))), q20 i * Atlas.altitude (q16 i (q4 (q15.run i)))
                                                                 (q22 i) i_1 = f' i_1) q33 q116 :); have q120 := (fun (q118 : ShelfModel.Sample) => @q0 (q2 (q15.run q118)) (q4 (q15.run q118)) (q6 (q15.run q118)) (q8 (q15.run q118))
                                                                 (q16 q118) (q20 q118) (q22 q118) :); have q121 := (Transfer.finish (Native fun (i : Obj.El q30) => d * altitude z s i) _ q117 q120 :); (Transfer.doneBase q18 _ q121 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type Stamp) q122 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 Type ℝ) q124 :) :);
                                                                 (@Transfer.discharge.{1} q1 (Transfer.charge (Transfer.charge ShelfModel.Stage.first (fixed Stamp) s) q10 d) (Native fun (i : Obj.El q30) => d * altitude z s i) q19 (maps z)
                                                                 (fun i => (p : Nat.Primes) → Atlas (q2 i) p (q6 i) (q8 i)) q14 q126 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q128 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q132 :) :);
                                                                 (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q134 :)
                                                               exact Transfer.doneClose _ _ q136); clear p s altitude_total hp hs d md f hf on off this; intro capture p capture capture capture d s); exact ⟨_,fun _ => rfl⟩)
  intro (c : z.Cell p) _
  by_cases h : c.Lit s
  · rw [show z.altitude s c = (c.pitch s)⁻¹ by (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ)
                                                  (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (c : Atlas.Chip
                                                  (maps p)) {s : Stamp}, Atlas.Chip.Lit c s → let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.altitude
                                                  (maps p) s c = (Atlas.Chip.freq c s)⁻¹ from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   rename_i qi1 _
                                                   let q4 := fixed StationField
                                                   let q27 := fixed ℝ
                                                   let q53 := atlases z
                                                   let q54 := maps z
                                                   have q139 := fun (q92 : ShelfModel.Stage) => have q137 := (fun (q93 : ShelfModel.Sample → StationField) (q94 : Rep q92 z.k q93) => have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     StationField) q4 _ z.k _ q93 (@Transfer.Prog.models_empty q92) q94 :); have q135 := (fun (q95 : ShelfModel.Sample → ℕ) (q96 : Rep q92 z.n q95) => have q100 := (Transfer.Prog.models_push _
                                                     (fun ρ => ℕ) (fixed ℕ) _ z.n _ q95 q99 q96 :); have q133 := (fun (q97 : ShelfModel.Sample → ℝ) (q98 : Rep q92 z.bar q97) => have q101 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     ℝ) q27 _ z.bar _ q97 q100 q98 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q101 :); have q132 := (fun (q103 : Reidx q92)
                                                     (q104 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q93 (q103.run i)) p (q95 (q103.run i)) (q97 (q103.run i))) (q105 : Rep q103.stage q54 q104) =>
                                                     have q110 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q93 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q94 q103) :);
                                                     have q130 := (fun (q106 : ShelfModel.Sample → Nat.Primes) (q107 : Rep q103.stage p q106) => have q111 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Nat.Primes) hPrimes _ p _ q106 q110 q107 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q95 (q103.run i)) q111 (Rep.reidx q96 q103) :);
                                                     have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q97 (q103.run i)) q112 (Rep.reidx q98 q103) :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q104 q113 q105 :); have q115 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q114 :);
                                                     have q128 := (fun (q108 : ShelfModel.Sample → Stamp) (q109 : Rep q103.stage s q108) => have q127 := (fun (q116 : Reidx q103.stage) (q117 : (i : ShelfModel.Sample) → Atlas.Chip (q104
                                                     (q116.run i) (q106 (q116.run i)))) (q118 : Rep q116.stage c q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q93 (q103.run (q116.run i)))
                                                     (@Transfer.Prog.models_empty q116.stage) (Rep.reidx (Rep.reidx q94 q103) q116) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q106
                                                     (q116.run i)) q119 (Rep.reidx q107 q116) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q95 (q103.run (q116.run i))) q120 (Rep.reidx
                                                     (Rep.reidx q96 q103) q116) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q97 (q103.run (q116.run i))) q121 (Rep.reidx (Rep.reidx q98 q103) q116) :);
                                                     have q123 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q104 (q116.run i)) q122
                                                     (@Rep.reidx _ q53 _ q54 q104 q105 q116) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q108 (q116.run i)) q123 (Rep.reidx q109 q116) :);
                                                     have q125 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ q117 q124 q118 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ =>
                                                     Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ q27 _ q125 (@Transfer.tr_std q116.stage Type ℝ) :); (Transfer.doneBase q116.stage _ q126 :) :); (Transfer.discharge _ _
                                                     (chip z p) _ _ q115 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103.stage Type Stamp) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q103.stage Type Nat.Primes) q130 :) :); (Transfer.discharge _ _ q53 _ _ q102 q132 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q133 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) StationField) q137 :)
                                                   have q150 := @instInvHy._proof_1 ℝ Real.instInv (Cell.pitch c s)
                                                   have q200 := fun (q1 : ShelfModel.Stage) => have q198 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q196 := (fun (q5 : Reidx q1)
                                                     (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) => have q194 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K)
                                                     (q9 : Rep q7.stage z.kit q8) => have q192 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8 (q10.run i)) => have q190 := (fun
                                                     (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q188 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) =>
                                                     have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q186 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q184 := (fun
                                                     (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0)
                                                     (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20
                                                     (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q182 := (fun (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16
                                                     (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q18) q23 :); have q180 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q23.stage z.bar q25) =>
                                                     have q178 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25 (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q18) q23) q28 :);
                                                     have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run i))))))))
                                                     (@Transfer.Prog.models_empty q28.stage) q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :); have q44 := (Rep.reidx (Rep.reidx
                                                     (Rep.reidx q17 q18) q23) q28 :); have q176 := (fun (q34 : Reidx q28.stage) (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run
                                                     (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q14.run (q18.run (q23.run (q28.run
                                                     (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q37 :);
                                                     have q174 := (fun (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx
                                                     (Rep.reidx (Rep.reidx q26 q28) q34) q39 :); have q172 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run
                                                     (q41.run i))))))))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run
                                                     (q39.run (q41.run i))))))))))) (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx
                                                     (Rep.reidx (Rep.reidx q44 q34) q39) q41 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run
                                                     (q41.run i))))))) q43 q45 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46 (Rep.reidx q47 q41) :);
                                                     have q49 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q171 := (fun (q50 : Reidx q41.stage)
                                                     (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16
                                                     (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run (q41.run (q50.run i))))))) (q52 : Rep q50.stage q54 q51) => have q59 := (Rep.reidx
                                                     (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q169 := (fun (q55 : Reidx q50.stage) (q56 : ∀ (i : ShelfModel.Sample), q51
                                                     (q55.run i) = q51 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run
                                                     (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q55) :);
                                                     have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run i))))))) q61 (@Rep.reidx _ q27 _ _ _
                                                     (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51
                                                     (q55.run i)) q62 (@Rep.reidx _ q53 _ q54 q51 q52 q55) :); have q167 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) => have q64 := (Transfer.Prog.models_push _
                                                     (fun ρ => Nat.Primes) hPrimes _ p _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :); have q66 := (Transfer.tr_eq _ _ (atlas z p)
                                                     (atlas z p) _ _ q65 q65 :); have q166 := (fun (q67 : Reidx q55.stage) (q68 : ∀ (i : ShelfModel.Sample), q51 (q55.run (q67.run i)) (q57 (q67.run i)) = q51 (q55.run (q67.run i)) (q57
                                                     (q67.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run
                                                     (q41.run (q50.run (q55.run (q67.run i)))))))))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) :); have q70 := (Transfer.Prog.models_push _
                                                     (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run i)) q69 (Rep.reidx q58 q67) :); have q71 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q45 q50) q55) q67 :);
                                                     have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run
                                                     (q67.run i)))))))))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run
                                                     (q67.run i)))))))) q72 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run i))) q73 (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) :);
                                                     have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q165 := (fun (q76 : Reidx q67.stage) (q77 : (i : ShelfModel.Sample) → Atlas.Chip (q51
                                                     (q55.run (q67.run (q76.run i))) (q57 (q67.run (q76.run i))))) (q78 : Rep q76.stage c q77) => have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2
                                                     (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))))))))) (@Transfer.Prog.models_empty q76.stage)
                                                     (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run
                                                     (q76.run i))) q81 (Rep.reidx (Rep.reidx q58 q67) q76) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run
                                                     (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))))) q82 (@Rep.reidx _ _ _ _ _ q71 q76) :); have q84 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _
                                                     (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) q76 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run
                                                     (q50.run (q55.run (q67.run (q76.run i))))))))) q83 q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51
                                                     (q55.run (q67.run (q76.run i)))) q85 (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) :); have q87 := (Transfer.Prog.models_push _
                                                     (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q77 q86 q78 :); have q163 := (fun (q79 : ShelfModel.Sample → Stamp) (q80 : Rep q76.stage s q79) =>
                                                     have q88 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q79 q87 q80 :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q88 :);
                                                     have q162 := (fun (q90 : Reidx q76.stage) (q91 : ∀ (i : ShelfModel.Sample), Atlas.Chip.Lit (q77 (q90.run i)) (q79 (q90.run i))) => have q140 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run
                                                     (q90.run i)))))))))))))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) q90) :);
                                                     have q141 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q67) q76) q90 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run
                                                     (q90.run i)))) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run
                                                     (q67.run (q76.run (q90.run i)))))))))))) q142 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q71 q76) q90) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i =>
                                                     q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q90.run i)))))))))) q143 (@Rep.reidx _ q27 _ _ _ q84 q90) :); have q145 := (Rep.reidx
                                                     (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) q90 :); have q146 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run (q76.run (q90.run i))))) q144 q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Stamp) (fixed Stamp) _ s _ (fun i => q79 (q90.run i)) q146 (Rep.reidx q80 q90) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _
                                                     (fun i => q77 (q90.run i)) q147 (@Rep.reidx _ _ _ c q77 q78 q90) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q148 :);
                                                     have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.pitch._proof_1 qi1 z p c s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _ _ _ _ _ c _ _ q146
                                                     (@Rep.reidx _ _ _ c q77 q78 q90)) (Rep.reidx q80 q90)) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ (Cell.pitch c s) _ (fun i => Atlas.Chip.freq (q77 (q90.run i)) (q79
                                                     (q90.run i))) (@Transfer.Prog.models_empty q90.stage) q151 :); have q153 := (Transfer.tr_eq _ _ (altitude z s c) _ _ _ q149 (Transfer.Prog.rep_read _ _ _ _ _ q150 _ q152) :);
                                                     have q160 : (∀ (q154 : ShelfModel.Sample), let a₀ := q51 (q55.run (q67.run (q76.run (q90.run q154)))) (q57 (q67.run (q76.run (q90.run q154)))); let this := q35 (q39.run (q41.run (q50.run
                                                       (q55.run (q67.run (q76.run (q90.run q154))))))); let this := q40 (q41.run (q50.run (q55.run (q67.run (q76.run (q90.run q154)))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run
                                                       (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q90.run q154))))))))))))); let this := q42 (q50.run (q55.run (q67.run (q76.run (q90.run q154)))));
                                                       Atlas.altitude (q51 (q55.run (q67.run (q76.run (q90.run q154)))) (q57 (q67.run (q76.run (q90.run q154))))) (q79 (q90.run q154)) (q77 (q90.run q154)) = (Atlas.Chip.freq (q77
                                                       (q90.run q154)) (q79 (q90.run q154)))⁻¹) := (fun (q154 : ShelfModel.Sample) => let q155 := (q50.run (q55.run (q67.run (q76.run (q90.run q154)))) :); let q156 := (q41.run q155 :);
                                                     let q157 := (q39.run q156 :); let q158 := (q28.run (q34.run q157) :); (q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q158))))) _ _ (q24 q158) _ (q35 q157) (q40 q156) (q42 q155) _ _
                                                     (q91 q154) :) :); (Transfer.doneBase q90.stage _ (Transfer.finish _ _ q153 q160) :) :); (Transfer.dischargeProof _ _ _ h _ q89 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q76.stage Type Stamp) q163 :) :); (Transfer.discharge _ _ (chip z p) _ _ q75 q165 :) :); (Transfer.dischargeProof _ _ _ rfl _ q66 q166 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type Nat.Primes) q167 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                     (@Transfer.tr_eq _ q53 _ q54 q54 q51 q51 q52 q52) q169 :) :); (Transfer.discharge _ _ q53 _ _ q49 q171 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _
                                                     (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q172 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact
                                                     (IsHFinite z.L) _ q38) q174 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q33 q176 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                                     (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q180 :) :); (Transfer.dischargeProof _ _ _
                                                     (Settings.n_pos z.toSettings) _ q22 q182 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q184 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q14.stage Type ℕ) q186 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q188 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                     (@Transfer.tr_std q10.stage (Type 1) Type) q190 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q192 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q194 :) :);
                                                     (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q196 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q198 :)
                                                   exact Transfer.doneClose _ _ q200); rename_i qc0; clear p s altitude_total hp hs f hf on off this c qc0 h; intro fld kit L n hn bar _ _ _ maps p c s h a₀ _ _ _ _); exact if_pos h,
      ← div_eq_mul_inv]
    exact on c h
  · rw [show z.altitude s c = 0 by (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ)
                                      (hl : IsTotallyComplex fld.K) (hf : Finite L) (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} (c : Atlas.Chip
                                      (maps p)) {s : Stamp}, ¬Atlas.Chip.Lit c s → let a₀ := maps p; let this := hl; let this := hf; let this := Fintype.ofFinite L; let this := he; Atlas.altitude (maps p) s c = 0 from (by
                                       set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _
                                       let q4 := fixed StationField
                                       let q27 := fixed ℝ
                                       let q53 := atlases z
                                       let q54 := maps z
                                       have q139 := fun (q92 : ShelfModel.Stage) => have q137 := (fun (q93 : ShelfModel.Sample → StationField) (q94 : Rep q92 z.k q93) => have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                                         StationField) q4 _ z.k _ q93 (@Transfer.Prog.models_empty q92) q94 :); have q135 := (fun (q95 : ShelfModel.Sample → ℕ) (q96 : Rep q92 z.n q95) => have q100 := (Transfer.Prog.models_push _ (fun ρ =>
                                         ℕ) (fixed ℕ) _ z.n _ q95 q99 q96 :); have q133 := (fun (q97 : ShelfModel.Sample → ℝ) (q98 : Rep q92 z.bar q97) => have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ q97 q100 q98 :);
                                         have q102 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q101 :); have q132 := (fun (q103 : Reidx q92)
                                         (q104 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q93 (q103.run i)) p (q95 (q103.run i)) (q97 (q103.run i))) (q105 : Rep q103.stage q54 q104) => have q110 := (Transfer.Prog.models_push _
                                         (fun ρ => StationField) q4 _ z.k _ (fun i => q93 (q103.run i)) (@Transfer.Prog.models_empty q103.stage) (Rep.reidx q94 q103) :); have q130 := (fun (q106 : ShelfModel.Sample → Nat.Primes)
                                         (q107 : Rep q103.stage p q106) => have q111 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q106 q110 q107 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                         (fixed ℕ) _ z.n _ (fun i => q95 (q103.run i)) q111 (Rep.reidx q96 q103) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q97 (q103.run i)) q112
                                         (Rep.reidx q98 q103) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ q104 q113 q105 :); have q115 := (Transfer.Prog.rep_readType _
                                         (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q114 :); have q128 := (fun (q108 : ShelfModel.Sample → Stamp) (q109 : Rep q103.stage s q108) => have q127 := (fun (q116 : Reidx q103.stage)
                                         (q117 : (i : ShelfModel.Sample) → Atlas.Chip (q104 (q116.run i) (q106 (q116.run i)))) (q118 : Rep q116.stage c q117) => have q119 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
                                         (fun i => q93 (q103.run (q116.run i))) (@Transfer.Prog.models_empty q116.stage) (Rep.reidx (Rep.reidx q94 q103) q116) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _
                                         (fun i => q106 (q116.run i)) q119 (Rep.reidx q107 q116) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q95 (q103.run (q116.run i))) q120 (Rep.reidx
                                         (Rep.reidx q96 q103) q116) :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q97 (q103.run (q116.run i))) q121 (Rep.reidx (Rep.reidx q98 q103) q116) :);
                                         have q123 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q104 (q116.run i)) q122 (@Rep.reidx _ q53 _ q54 q104 q105 q116) :);
                                         have q124 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q108 (q116.run i)) q123 (Rep.reidx q109 q116) :); have q125 := (Transfer.Prog.models_push _ (fun ρ =>
                                         Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ q117 q124 q118 :); have q126 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Atlas.altitude (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ q27 _ q125
                                         (@Transfer.tr_std q116.stage Type ℝ) :); (Transfer.doneBase q116.stage _ q126 :) :); (Transfer.discharge _ _ (chip z p) _ _ q115 q127 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                         (@Transfer.tr_std q103.stage Type Stamp) q128 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q103.stage Type Nat.Primes) q130 :) :); (Transfer.discharge _ _ q53 _ _ q102 q132 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℝ) q133 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 Type ℕ) q135 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q92 (Type 1) StationField) q137 :)
                                       have q198 := fun (q1 : ShelfModel.Stage) => have q196 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q194 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2
                                         (q5.run i) = q2 (q5.run i)) => have q192 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q190 := (fun
                                         (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8 (q10.run i)) => have q188 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q186 := (fun
                                         (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q184 := (fun
                                         (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q182 := (fun (q18 : Reidx q14.stage) (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) =>
                                         have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
                                         have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                         ρ.1.2 < ρ.2) _ _ q21 :); have q180 := (fun (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q36 := (Rep.reidx (Rep.reidx
                                         (Rep.reidx q13 q14) q18) q23 :); have q178 := (fun (q25 : ShelfModel.Sample → ℝ) (q26 : Rep q23.stage z.bar q25) => have q176 := (fun (q28 : Reidx q23.stage) (q29 : ∀ (i : ShelfModel.Sample), q25
                                         (q28.run i) = q25 (q28.run i)) => have q31 := (Rep.reidx (Rep.reidx (Rep.reidx q30 q18) q23) q28 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run
                                         (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run i)))))))) (@Transfer.Prog.models_empty q28.stage) q31 :); have q33 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q32 :);
                                         have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q28 :); have q174 := (fun (q34 : Reidx q28.stage) (q35 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run
                                         (q18.run (q23.run (q28.run (q34.run i))))))))).K) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _ (fun i => q12 (q14.run (q18.run (q23.run (q28.run
                                         (q34.run i)))))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q36 q28) q34) :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q37 :); have q172 := (fun
                                         (q39 : Reidx q34.stage) (q40 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run i)))))))) => have q47 := (Rep.reidx (Rep.reidx
                                         (Rep.reidx q26 q28) q34) q39 :); have q170 := (fun (q41 : Reidx q39.stage) (q42 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))))) =>
                                         have q43 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i)))))))))))
                                         (@Transfer.Prog.models_empty q41.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q44 q34) q39) q41 :);
                                         have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run i))))))) q43 q45 :);
                                         have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run i))))) q46 (Rep.reidx q47 q41) :); have q49 := (Transfer.Prog.rep_readType _
                                         (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q48 :); have q169 := (fun (q50 : Reidx q41.stage) (q51 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run
                                         (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))))))) p (q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run i)))))))) (q25 (q28.run (q34.run (q39.run
                                         (q41.run (q50.run i))))))) (q52 : Rep q50.stage q54 q51) => have q59 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q31 q34) q39) q41) q50 :); have q167 := (fun
                                         (q55 : Reidx q50.stage) (q56 : ∀ (i : ShelfModel.Sample), q51 (q55.run i) = q51 (q55.run i)) => have q60 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run
                                         (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))))))) (@Transfer.Prog.models_empty q55.stage) (Rep.reidx q59 q55) :);
                                         have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run i))))))))) q60 (@Rep.reidx _ _ _ _ _
                                         (@Rep.reidx _ _ _ _ _ q45 q50) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run i))))))) q61
                                         (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _
                                         (fun i => q51 (q55.run i)) q62 (@Rep.reidx _ q53 _ q54 q51 q52 q55) :); have q165 := (fun (q57 : ShelfModel.Sample → Nat.Primes) (q58 : Rep q55.stage p q57) =>
                                         have q64 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q57 q63 q58 :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q64 :);
                                         have q66 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q65 q65 :); have q164 := (fun (q67 : Reidx q55.stage) (q68 : ∀ (i : ShelfModel.Sample), q51 (q55.run (q67.run i)) (q57 (q67.run i)) = q51
                                         (q55.run (q67.run i)) (q57 (q67.run i))) => have q69 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run
                                         (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run i)))))))))))))) (@Transfer.Prog.models_empty q67.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) :);
                                         have q70 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run i)) q69 (Rep.reidx q58 q67) :); have q71 := (Rep.reidx (@Rep.reidx _ _ _ _ _
                                         (@Rep.reidx _ _ _ _ _ q45 q50) q55) q67 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run
                                         (q55.run (q67.run i)))))))))) q70 q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run
                                         (q67.run i)))))))) q72 (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) :); have q74 := (Transfer.Prog.models_push _ (fun ρ =>
                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run i))) q73 (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) :);
                                         have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q74 :); have q163 := (fun (q76 : Reidx q67.stage) (q77 : (i : ShelfModel.Sample) → Atlas.Chip (q51 (q55.run
                                         (q67.run (q76.run i))) (q57 (q67.run (q76.run i))))) (q78 : Rep q76.stage c q77) => have q81 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run
                                         (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))))))))) (@Transfer.Prog.models_empty q76.stage) (@Rep.reidx _ q4 _ _ _
                                         (@Rep.reidx _ q4 _ _ _ (Rep.reidx q59 q55) q67) q76) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57 (q67.run (q76.run i))) q81 (Rep.reidx
                                         (Rep.reidx q58 q67) q76) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run
                                         (q76.run i))))))))))) q82 (@Rep.reidx _ _ _ _ _ q71 q76) :); have q84 := (Rep.reidx (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (@Rep.reidx _ q27 _ _ _ (Rep.reidx q47 q41) q50) q55) q67) q76 :);
                                         have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25 (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run i))))))))) q83 q84 :);
                                         have q86 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _ (fun i => q51 (q55.run (q67.run (q76.run i)))) q85 (@Rep.reidx _ q53 _ q54 _
                                         (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q77 q86 q78 :);
                                         have q161 := (fun (q79 : ShelfModel.Sample → Stamp) (q80 : Rep q76.stage s q79) => have q88 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ q79 q87 q80 :);
                                         have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q88 :); have q159 := (fun (q90 : Reidx q76.stage) (q91 : ∀ (i : ShelfModel.Sample), ¬Atlas.Chip.Lit (q77 (q90.run i))
                                         (q79 (q90.run i))) => have q140 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run
                                         (q50.run (q55.run (q67.run (q76.run (q90.run i)))))))))))))))) (@Transfer.Prog.models_empty q90.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
                                         (Rep.reidx q59 q55) q67) q76) q90) :); have q141 := (Rep.reidx (Rep.reidx (Rep.reidx q58 q67) q76) q90 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q57
                                         (q67.run (q76.run (q90.run i)))) q140 q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q28.run (q34.run (q39.run (q41.run (q50.run
                                         (q55.run (q67.run (q76.run (q90.run i)))))))))))) q142 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q71 q76) q90) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q27 _ z.bar _ (fun i => q25
                                         (q28.run (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q90.run i)))))))))) q143 (@Rep.reidx _ q27 _ _ _ q84 q90) :); have q145 := (Rep.reidx (@Rep.reidx _ q53 _ q54 _
                                         (@Rep.reidx _ q53 _ q54 _ (@Rep.reidx _ q53 _ q54 q51 q52 q55) q67) q76) q90 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q53 _ q54 _
                                         (fun i => q51 (q55.run (q67.run (q76.run (q90.run i))))) q144 q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q79 (q90.run i)) q146
                                         (Rep.reidx q80 q90) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2)) (chip z p) _ c _ (fun i => q77 (q90.run i)) q147 (@Rep.reidx _ _ _ c q77 q78 q90) :);
                                         have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q139) _ q148 :); have q150 := (Transfer.tr_eq _ _ (altitude z s c) _ _ _ q149 (@Transfer.tr_std q90.stage ℝ 0) :);
                                         have q157 : (∀ (q151 : ShelfModel.Sample), let a₀ := q51 (q55.run (q67.run (q76.run (q90.run q151)))) (q57 (q67.run (q76.run (q90.run q151)))); let this := q35 (q39.run (q41.run (q50.run (q55.run
                                           (q67.run (q76.run (q90.run q151))))))); let this := q40 (q41.run (q50.run (q55.run (q67.run (q76.run (q90.run q151)))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run (q23.run (q28.run
                                           (q34.run (q39.run (q41.run (q50.run (q55.run (q67.run (q76.run (q90.run q151))))))))))))); let this := q42 (q50.run (q55.run (q67.run (q76.run (q90.run q151))))); Atlas.altitude (q51 (q55.run
                                           (q67.run (q76.run (q90.run q151)))) (q57 (q67.run (q76.run (q90.run q151))))) (q79 (q90.run q151)) (q77 (q90.run q151)) = 0) := (fun (q151 : ShelfModel.Sample) => let q152 := (q50.run (q55.run
                                         (q67.run (q76.run (q90.run q151)))) :); let q153 := (q41.run q152 :); let q154 := (q39.run q153 :); let q155 := (q28.run (q34.run q154) :); (q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q155))))) _ _
                                         (q24 q155) _ (q35 q154) (q40 q153) (q42 q152) _ _ (q91 q151) :) :); (Transfer.doneBase q90.stage _ (Transfer.finish _ _ q150 q157) :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_not
                                         (Cell.Lit c s) _ q89) q159 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage Type Stamp) q161 :) :); (Transfer.discharge _ _ (chip z p) _ _ q75 q163 :) :);
                                         (Transfer.dischargeProof _ _ _ rfl _ q66 q164 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55.stage Type Nat.Primes) q165 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                         (@Transfer.tr_eq _ q53 _ q54 q54 q51 q51 q52 q52) q167 :) :); (Transfer.discharge _ _ q53 _ _ q49 q169 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _
                                         (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q36 q28) q34) q39)) q170 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact
                                         (IsHFinite z.L) _ q38) q172 :) :); (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q33 q174 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q176 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q178 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q180 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                         (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q182 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14.stage Type ℕ) q184 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                         (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q186 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q188 :) :); (Transfer.dischargeProof _ _ _ rfl _
                                         (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q190 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                                         (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q192 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q194 :) :);
                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q196 :)
                                       exact Transfer.doneClose _ _ q198); rename_i qc0; clear p s altitude_total hp hs f hf on off this c qc0 h; intro fld kit L n hn bar _ _ _ maps p c s h a₀ _ _ _ _); exact if_neg h, mul_zero]
    exact off c h


end Params
end OAI.NumberTheory.RankCircuits.Square
