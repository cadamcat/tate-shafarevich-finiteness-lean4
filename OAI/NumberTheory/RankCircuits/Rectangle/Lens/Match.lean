-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Room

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

structure LensMatch (_ : Atlas k₀ p n b) (s t : Stamp) (k : ℕ) : Prop where
  small : s.b ≤ b
  tall : t.b ≤ b
  pos : 0 < k
  pair : t.toBand = s.toBand.scale (rho p k)

namespace LensMatch
variable {A} {s t : Stamp} {k : ℕ} (h : A.LensMatch s t k)
include h

lemma lit (c : A.Chip) : c.Lit s ↔ c.Lit t := by
  rw [Chip.Lit,Chip.Lit,h.pair,Mesh.active_scale]

variable {c : A.Chip}

lemma step (l : c.Lit t) :
    (c.room t).j.val = (c.room s).j.val + k := by
  apply (Chip.at_slot l h.tall).unique _ (Chip.slim ..)
  rw [h.pair,Mesh.at_scale]
  exact Chip.at_slot ((h.lit _).mpr l) h.small

lemma lt (l : c.Lit t) : (c.room s).j < (c.room t).j := by
  change (c.room s).j.val < (c.room t).j.val
  rw [h.step l]
  have := h.pos; omega

lemma on (l : c.Lit t) :
    (c.room s).j < (c.room t).j ∧
    (c.room s).m = s.m n ∧ (c.room t).m = t.m n :=
  ⟨h.lt l, Chip.room_on ((h.lit _).mpr l),Chip.room_on l⟩

lemma off (l : ¬ c.Lit t) :
    (c.room s).m = 0 ∧ (c.room t).m = 0 :=
  ⟨Chip.room_off ((h.lit _).not.mpr l),Chip.room_off l⟩

end LensMatch

variable {A}
open Chip in
lemma Chip.same {c : A.Chip} {s w : Stamp} (l : c.Lit s)
    (e : w.toBand = s.toBand) :
    (c.room w).j = (c.room s).j ∧ (c.room w).m = w.m n := by
  refine ⟨?_,room_on (by rw [Lit,e]; exact l)⟩
  simp [room,index,e]

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

def LensMatch (s t : Slot) (p : HPrime) (k : ℕˢ) :=
  Transfer.Prog.readProp ((_ : (_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2)
    (delta% ρ.2))) × Stamp) × Stamp) × ℕ) (fun ρ => Atlas.LensMatch ((delta% (delta% (delta% (delta% ρ.1).1).1).2) (delta% (delta% (delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).1).1).2)) (delta% (delta% (delta% ρ.1).1).2)
    (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p
    (delta% (delta% ρ.1).2) (delta% ρ.2))) × Stamp) × Stamp) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas
    (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) × Stamp) (fun ρ => Stamp) (fixed Stamp) (Transfer.Prog.push
    ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2))) (fun ρ => Stamp) (fixed Stamp)
    (Transfer.Prog.push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas (delta% (delta% (delta% (delta% ρ.1).1).1).2) p (delta% (delta% ρ.1).2) (delta% ρ.2)) (atlases z)
    (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push
    ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty (delta% z.toAmbient.1)) p) (delta% z.toSettings.9)) (delta% z.toSettings.6))
    (maps z)) s) t) k)

variable {z} {s t : Slot} {k : ℕˢ}

set_option maxHeartbeats 4000000 in
lemma Pairing.fit (h : z.Pairing s t p k) : z.LensMatch s t p k := by
  have hs := h.low; have ht := h.high
  have i : s.b ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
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
  have j : t.b ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.bar
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.two q4
                              let q6 := Tropic.Step.one q4
                              have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q8 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                              have q9 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                   (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 2 (Tropic.Step.cost q4 (slotCap z)) 11 rfl rfl
                              have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                              have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                              have q12 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q9 q11)
                              have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (slotCap z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                              have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 3 (slotCap z) 11 rfl rfl
                              have q15 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (d z)) (slotCap z)) (floorWide z))
                              have q16 := Tropic.Mag.weak _ _ _ q5 _ _ q14 _ _ q9 (Tropic.Step.cost_lb q4 (slotCap z)) (Tropic.Step.cmp_z _ _ _ _ q13) q15
                              have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 8 _ 11 rfl rfl) q2 _ (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) _ _
                                (@Tropic.spot_intro q4 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q2))) _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 10 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 _ 9 _ 11 rfl rfl)
                                (@Tropic.Op.subRow q4 _ _))
                              have q22 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 8 (Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) 11 rfl rfl
                              have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 10 (Tropic.Op.sub q4 (HB.b (Slot.I t)) (slotCap z)) 11 rfl rfl
                              have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I t)) (slotCap z))) (Tropic.Op.leSub q4 (HB.b (Slot.I t)) (slotCap z)) (@And.left _ _ ht)
                              have q28 := And.right (And.right (Settings.gaps z.toSettings))
                              have q29 := @Iff.mp (0 < q2) (¬Tropic.Good q4 true true q2) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q2) (And.left q28)
                              have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (d z)) q2 q6) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
                              have q37 := @Iff.mp _ (¬Tropic.Cmp q4 (slotCap z) (floorWide z) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                              have q38 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (floorWide z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                              have q39 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 4 (floorWide z) 11 rfl rfl
                              have q40 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 5 (Tropic.Step.cost q4 (floorWide z)) 11 rfl rfl
                              have q41 := Tropic.Mag.weak _ _ _ q5 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q4 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q38) q15
                              have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q10)) _ q41
                              have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q42
                              have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) q37 q8 _ q43 (@Tropic.checked q4 _ _ 11 rfl rfl)
                              have q45 := @Iff.mp _ (¬Tropic.Cmp q4 (floorWide z) (Scale.v (d z)) q6) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                              have q46 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.u) (Scale.v (d z)) q6) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
                              have q47 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 6 (Scale.v (d z)) 11 rfl rfl
                              have q48 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z))
                                                                    (Tropic.fork q4 3 (fun h => slotCap z) fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h =>
                                Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z)))) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b
                                (Slot.I t)) (slotCap z)))) }) 7 (Tropic.Step.cost q4 (Scale.v (d z))) 11 rfl rfl
                              have q49 := Tropic.Mag.weak _ _ _ q5 _ _ q47 _ _ q48 (Tropic.Step.cost_lb q4 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q46) q15
                              have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ q49
                              have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl))) _ q50
                              have q52 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q6 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 6 _ 11 rfl rfl) q45 q8 _ q51 (@Tropic.checked q4 _ _ 11 rfl rfl)
                              have q54 := fun (q1 : ¬Slot.b t ≤ q2) => have q21 := (fun (q19 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I t)) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2)
                                (@Tropic.Step.sign_cover q4 _ q19)) :); have q23 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q22 (Classical.byContradiction q21) :); have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q18)
                                (Tropic.Pack.spot (Nat.pow 11 8)) q23 :); have q31 := (fun (q17 : ¬Tropic.Promo q4 true q2 (slotCap z)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q14 q17) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q25 q26) :); (Tropic.Lin.finish q4
                                ({ base := 11, env := Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => q2) (Tropic.fork q4 2 (fun h => Tropic.Step.cost q4 (slotCap z)) (Tropic.fork q4 3 (fun h => slotCap z)
                                     fun h => floorWide z))) (Tropic.fork q4 7 (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (floorWide z)) (Tropic.fork q4 6 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q4 (Scale.v (d z))))
                                (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q2) (Tropic.fork q4 9 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) (slotCap z)))) }) true q2 true (Tropic.Pack.spot
                                (Nat.pow 11 1)) (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
                                (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 11 10))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q29 :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :);
                                have q34 := (Tropic.Mag.weak _ _ _ q5 _ _ (@Tropic.spot_intro q4 _ 1 q2 11 rfl rfl) _ _ q14 q32 (Tropic.Step.cmp_z _ _ _ _ q33) q15 :); have q35 := (Tropic.Mag.plus _ _ _ _ q12 _
                                (Tropic.Mag.plus _ _ _ _ q16 _ q34) :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q2 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                (@And.right _ _ (@gaps_d z))) q8 _ q35 (@Tropic.checked q4 _ _ 11 rfl rfl) :); have q53 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q44) q52 :); (Tropic.Mag.finish _ _ q53 :)
                              exact Classical.byContradiction q54)
  have l := h.pos; have a := h.left; have b := h.right
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ), ∀ (x21 : IsTotallyComplex fld.K), ∀ (x22 : Finite L), ∀ (x23 : Nonempty L), ∀ (maps : (p : Nat.Primes) → Atlas fld p n bar), ∀ {x25 : Nat.Primes}, ∀ {x26 : Stamp}, (x26.b ≤ bar) → ∀ {x28 : Stamp}, (x28.b ≤ bar) → ∀ {x30 : ℕ}, (@LT.lt ℕ _
     (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x30) → x28.a = Nat.cast x25.val ^ x30 * x26.a → x28.b = Nat.cast x25.val ^ x30 * x26.b → let a₀ := maps x25; let this := x21; let this := x22; let this := Fintype.ofFinite L; let this := x23;
     Atlas.LensMatch (maps x25) x26 x28 x30 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      let q14 := z.toSettings
      let q28 := fixed ℝ
      let q70 := fixed Stamp
      let q73 := fixed Band
      let q104 := HPrime.num p ^ k
      have q105 := @instMulHy._proof_1 ℝ Real.instMul q104 (Slot.a s)
      have q106 := @instPowHy._proof_1 ℝ ℕ NPow.toPow (HPrime.num p) k
      have q107 := @hnatCast._proof_1 ℝ Real.instNatCast (HPrime.nat p)
      have q126 := @instMulHy._proof_1 ℝ Real.instMul q104 (Slot.b s)
      have q209 := fun (q1 : ShelfModel.Stage) => have q207 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q205 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q203 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q201 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q199 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage q14.L q12) => have q197 := (fun (q15 : Reidx q10.stage) (q16 : ∀ (i : ShelfModel.Sample), q12 (q15.run i) = q12 (q15.run i)) =>
        have q31 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q15 :); have q195 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : Rep q15.stage q14.n q17) => have q193 := (fun (q19 : Reidx q15.stage)
        (q20 : ∀ (i : ShelfModel.Sample), q17 (q19.run i) = q17 (q19.run i)) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℕ 0) :);
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run i)) q21 (Rep.reidx q18 q19) :); have q23 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q22 :); have q191 := (fun
        (q24 : Reidx q19.stage) (q25 : ∀ (i : ShelfModel.Sample), 0 < q17 (q19.run (q24.run i))) => have q37 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q15) q19) q24 :); have q189 := (fun (q26 : ShelfModel.Sample → ℝ)
        (q27 : Rep q24.stage q14.bar q26) => have q187 := (fun (q29 : Reidx q24.stage) (q30 : ∀ (i : ShelfModel.Sample), q26 (q29.run i) = q26 (q29.run i)) => have q32 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q19) q24) q29 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run i)))))))) (@Transfer.Prog.models_empty q29.stage) q32 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q33 :); have q45 := (Rep.reidx (Rep.reidx (Rep.reidx q18 q19) q24) q29 :); have q185 := (fun (q35 : Reidx q29.stage)
        (q36 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run i))))))))).K) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q14.L _ (fun i => q12 (q15.run (q19.run (q24.run (q29.run (q35.run i)))))) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx (Rep.reidx q37 q29) q35) :); have q39 := (Transfer.Prog.tr_readProp _
        (fun ρ => Finite ρ.2) _ _ q38 :); have q183 := (fun (q40 : Reidx q35.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run i)))))))) => have q48 := (Rep.reidx (Rep.reidx
        (Rep.reidx q27 q29) q35) q40 :); have q181 := (fun (q42 : Reidx q40.stage) (q43 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))) =>
        have q44 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))))))) (@Transfer.Prog.models_empty q42.stage)
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) :); have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q45 q35) q40) q42 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _
        (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run i))))))) q44 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run i))))) q47
        (Rep.reidx q48 q42) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q49 :); have q180 := (fun (q51 : Reidx q42.stage)
        (q52 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run i)))))))))))) p (q17 (q19.run (q24.run (q29.run (q35.run (q40.run
        (q42.run (q51.run i)))))))) (q26 (q29.run (q35.run (q40.run (q42.run (q51.run i))))))) (q53 : Rep q51.stage (maps z) q52) => have q58 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q32 q35) q40) q42) q51 :); have q178 := (fun (q54 : Reidx q51.stage) (q55 : ∀ (i : ShelfModel.Sample), q52 (q54.run i) = q52 (q54.run i)) => have q59 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run i))))))))))))) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q58 q54) :);
        have q60 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17 (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run i))))))))) q59 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q46 q51) q54) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run i))))))) q60 (@Rep.reidx _ q28 _ _ _
        (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q54) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q52 (q54.run i)) q61
        (@Rep.reidx _ _ _ _ q52 q53 q54) :); have q176 := (fun (q56 : ShelfModel.Sample → Nat.Primes) (q57 : Rep q54.stage p q56) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q56 q62 q57 :);
        have q64 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q63 :); have q65 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q64 q64 :); have q175 := (fun (q66 : Reidx q54.stage)
        (q67 : ∀ (i : ShelfModel.Sample), q52 (q54.run (q66.run i)) (q56 (q66.run i)) = q52 (q54.run (q66.run i)) (q56 (q66.run i))) => have q173 := (fun (q68 : ShelfModel.Sample → Stamp) (q69 : Rep q66.stage s q68) =>
        have q71 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q70 _ s _ q68 (@Transfer.Prog.models_empty q66.stage) q69 :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q71 :);
        have q74 := (Transfer.Prog.models_push _ (fun ρ => Band) q73 _ (Slot.I s) _ (fun i => (q68 i).toBand) (@Transfer.Prog.models_empty q66.stage) q72 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q74 :);
        have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.b s) _ (fun i => (q68 i).b) (@Transfer.Prog.models_empty q66.stage) q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26
        (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run i)))))))) q76 (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q54) q66) :); have q78 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q77 :); have q172 := (fun (q79 : Reidx q66.stage) (q80 : ∀ (i : ShelfModel.Sample), (q68 (q79.run i)).b ≤ q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run (q79.run i))))))))) =>
        have q88 := (Rep.reidx (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ (Rep.reidx q48 q42) q51) q54) q66) q79 :); have q140 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q46 q51) q54) q66) q79 :); have q170 := (fun (q81 : ShelfModel.Sample → Stamp) (q82 : Rep q79.stage t q81) => have q83 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q70 _ t _ q81
        (@Transfer.Prog.models_empty q79.stage) q82 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Band) q73 _ (Slot.I t) _ (fun i => (q81 i).toBand)
        (@Transfer.Prog.models_empty q79.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I t)) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.b t) _ (fun i => (q81 i).b)
        (@Transfer.Prog.models_empty q79.stage) q86 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run (q79.run i))))))))) q87 q88 :);
        have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q89 :); have q169 := (fun (q91 : Reidx q79.stage) (q92 : ∀ (i : ShelfModel.Sample), (q81 (q91.run i)).b ≤ q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run
        (q66.run (q79.run (q91.run i)))))))))) => have q95 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q91.stage) (@Transfer.tr_std q91.stage ℕ 0) :); have q108 := (Rep.reidx
        (Rep.reidx (Rep.reidx q57 q66) q79) q91 :); have q145 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q52 q53 q54) q66) q79) q91 :); have q167 := (fun (q93 : ShelfModel.Sample → ℕ)
        (q94 : Rep q91.stage k q93) => have q96 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q93 q95 q94 :); have q97 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q96 :); have q166 := (fun
        (q98 : Reidx q91.stage) (q99 : ∀ (i : ShelfModel.Sample), 0 < q93 (q98.run i)) => have q100 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q70 _ t _ (fun i => q81 (q91.run (q98.run i))) (@Transfer.Prog.models_empty q98.stage)
        (Rep.reidx (Rep.reidx q82 q91) q98) :); have q101 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 t) _ q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Band) q73 _ (Slot.I t) _ (fun i => (q81 (q91.run
        (q98.run i))).toBand) (@Transfer.Prog.models_empty q98.stage) q101 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I t)) _ q102 :); have q109 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run (q79.run (q91.run (q98.run i))))) (@Transfer.Prog.models_empty q98.stage) (Rep.reidx q108 q98) :); have q110 := (Transfer.Prog.rep_read _ _ _ _ _ (HPrime.nat._proof_1 p) _ q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HPrime.nat p) _ (fun i => (q56 (q66.run (q79.run (q91.run (q98.run i))))).val) (@Transfer.Prog.models_empty q98.stage) q110 :);
        have q112 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (HPrime.num p) _ (fun i => Nat.cast (q56 (q66.run (q79.run (q91.run (q98.run i))))).val) (@Transfer.Prog.models_empty q98.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q111) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q93 (q98.run i)) q112 (Rep.reidx q94 q98) :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q28 _ q104 _ ((fun i => Nat.cast (q56 (q66.run (q79.run (q91.run (q98.run i))))).val ^ q93 (q98.run i) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q98.stage) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q113) :);
        have q115 := (Rep.reidx (Rep.reidx (Rep.reidx q69 q79) q91) q98 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q70 _ s _ (fun i => q68 (q79.run (q91.run (q98.run i)))) (@Transfer.Prog.models_empty q98.stage) q115 :);
        have q117 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Band) q73 _ (Slot.I s) _ (fun i => (q68 (q79.run (q91.run (q98.run i)))).toBand)
        (@Transfer.Prog.models_empty q98.stage) q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.a._proof_1 (Slot.I s)) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (Slot.a s) _ (fun i => (q68 (q79.run
        (q91.run (q98.run i)))).a) q114 q119 :); have q121 := (Transfer.tr_eq _ _ (Slot.a t) _ _ _ q103 (Transfer.Prog.rep_read _ _ _ _ _ q105 _ q120) :); have q137 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q58 q54) q66) q79) q91) q98 :); have q165 := (fun (q122 : Reidx q98.stage) (q123 : (∀ (i : ShelfModel.Sample), (q81 (q91.run (q98.run (q122.run i)))).a = Nat.cast (q56 (q66.run (q79.run (q91.run
        (q98.run (q122.run i)))))).val ^ q93 (q98.run (q122.run i)) * (q68 (q79.run (q91.run (q98.run (q122.run i))))).a :)) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Band) q73 _ (Slot.I t) _ (fun i => (q81 (q91.run (q98.run
        (q122.run i)))).toBand) (@Transfer.Prog.models_empty q122.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q73 (Slot.I._proof_1 t) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q70 _ t _ _ (@Transfer.Prog.models_empty q122.stage)
        (@Rep.reidx _ q70 _ t _ (Rep.reidx (Rep.reidx q82 q91) q98) q122))) :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I t)) _ q124 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HPrime.nat p) _ (fun i => (q56 (q66.run (q79.run (q91.run (q98.run (q122.run i)))))).val) (@Transfer.Prog.models_empty q122.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (HPrime.nat._proof_1 p) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ p _ _ (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx _ _ _ p _ (Rep.reidx q108 q98) q122))) :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ (HPrime.num p) _ (fun i => Nat.cast (q56 (q66.run
        (q79.run (q91.run (q98.run (q122.run i)))))).val) (@Transfer.Prog.models_empty q122.stage) (Transfer.Prog.rep_read _ _ _ _ _ q107 _ q127) :); have q129 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q93
        (q98.run (q122.run i))) q128 (Rep.reidx (Rep.reidx q94 q98) q122) :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q104 _ ((fun i => Nat.cast (q56 (q66.run (q79.run (q91.run (q98.run (q122.run i)))))).val ^ q93
        (q98.run (q122.run i)) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q122.stage) (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q129) :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Band) q73 _ (Slot.I s) _ (fun i =>
        (q68 (q79.run (q91.run (q98.run (q122.run i))))).toBand) (@Transfer.Prog.models_empty q122.stage) (@Transfer.Prog.rep_read _ _ _ _ _ q73 (Slot.I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q70 _ s _ _
        (@Transfer.Prog.models_empty q122.stage) (@Rep.reidx _ q70 _ s _ q115 q122))) :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _
        (Slot.b s) _ (fun i => (q68 (q79.run (q91.run (q98.run (q122.run i))))).b) q130 q132 :); have q134 := (Transfer.tr_eq _ _ (Slot.b t) _ _ _ q125 (Transfer.Prog.rep_read _ _ _ _ _ q126 _ q133) :); have q141 := (Rep.reidx (Rep.reidx
        (Rep.reidx q140 q91) q98) q122 :); have q149 := (Rep.reidx (Rep.reidx (Rep.reidx q82 q91) q98) q122 :); have q164 := (fun (q135 : Reidx q122.stage) (q136 : (∀ (i : ShelfModel.Sample), (q81 (q91.run (q98.run (q122.run
        (q135.run i))))).b = Nat.cast (q56 (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run i))))))).val ^ q93 (q98.run (q122.run (q135.run i))) * (q68 (q79.run (q91.run (q98.run (q122.run (q135.run i)))))).b :)) =>
        have q138 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run (q79.run (q91.run (q98.run
        (q122.run (q135.run i))))))))))))))))))) (@Transfer.Prog.models_empty q135.stage) (Rep.reidx (Rep.reidx q137 q122) q135) :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q56 (q66.run
        (q79.run (q91.run (q98.run (q122.run (q135.run i))))))) q138 (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (Rep.reidx q108 q98) q122) q135) :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14.n _ (fun i => q17
        (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run i))))))))))))))) q139 (Rep.reidx q141 q135) :); have q143 := (Rep.reidx (@Rep.reidx _ q28 _ _ _
        (@Rep.reidx _ q28 _ _ _ (@Rep.reidx _ q28 _ _ _ q88 q91) q98) q122) q135 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q28 _ q14.bar _ (fun i => q26 (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run
        (q79.run (q91.run (q98.run (q122.run (q135.run i))))))))))))) q142 q143 :); have q146 := (Rep.reidx (Rep.reidx (Rep.reidx q145 q98) q122) q135 :); have q147 := (Transfer.Prog.models_push _ (fun ρ =>
        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q52 (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run i)))))))) q144 q146 :); have q148 := (Transfer.Prog.models_push _ (fun ρ =>
        Stamp) q70 _ s _ (fun i => q68 (q79.run (q91.run (q98.run (q122.run (q135.run i)))))) q147 (@Rep.reidx _ q70 _ s _ (@Rep.reidx _ q70 _ s _ q115 q122) q135) :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Stamp) q70 _ t _
        (fun i => q81 (q91.run (q98.run (q122.run (q135.run i))))) q148 (Rep.reidx q149 q135) :); have q151 := (Rep.reidx (Rep.reidx (Rep.reidx q94 q98) q122) q135 :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _
        (fun i => q93 (q98.run (q122.run (q135.run i)))) q150 q151 :); have q153 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.LensMatch (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) _ _ q152 :);
        have q162 : (∀ (q154 : ShelfModel.Sample), let a₀ := q52 (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154))))))) (q56 (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154))))))); let this := q36 (q40.run
          (q42.run (q51.run (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154)))))))))); let this := q41 (q42.run (q51.run (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154)))))))));
          let this := Fintype.ofFinite (q12 (q15.run (q19.run (q24.run (q29.run (q35.run (q40.run (q42.run (q51.run (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154)))))))))))))))); let this := q43 (q51.run (q54.run
          (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154)))))))); Atlas.LensMatch (q52 (q54.run (q66.run (q79.run (q91.run (q98.run (q122.run (q135.run q154))))))) (q56 (q66.run (q79.run (q91.run (q98.run (q122.run
          (q135.run q154)))))))) (q68 (q79.run (q91.run (q98.run (q122.run (q135.run q154)))))) (q81 (q91.run (q98.run (q122.run (q135.run q154))))) (q93 (q98.run (q122.run (q135.run q154))))) := (fun (q154 : ShelfModel.Sample) =>
        let q155 := (q98.run (q122.run (q135.run q154)) :); let q156 := (q54.run (q66.run (q79.run (q91.run q155))) :); let q157 := (q51.run q156 :); let q158 := (q42.run q157 :); let q159 := (q40.run q158 :); let q160 := (q29.run
        (q35.run q159) :); (q0 _ (q8 (q10.run (q15.run (q19.run (q24.run q160))))) _ _ (q25 q160) _ (q36 q159) (q41 q158) (q43 q157) (q52 q156) (q80 (q91.run q155)) (q92 q155) (q99 (q122.run (q135.run q154))) (q123 (q135.run q154))
        (q136 q154) :) :); have q163 := (Transfer.finish (LensMatch z s t p k) _ q153 q162 :); (Transfer.doneBase q135.stage _ q163 :) :); (Transfer.dischargeProof _ _ _ b _ q134 q164 :) :);
        (Transfer.dischargeProof _ _ _ a _ q121 q165 :) :); (Transfer.dischargeProof _ _ _ l _ q97 q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q91.stage Type ℕ) q167 :) :);
        (Transfer.dischargeProof _ _ _ j _ q90 q169 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q79.stage Type Stamp) q170 :) :); (Transfer.dischargeProof _ _ _ i _ q78 q172 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q66.stage Type Stamp) q173 :) :); (Transfer.dischargeProof _ _ _ rfl _ q65 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54.stage Type Nat.Primes) q176 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q52 q52 q53 q53) q178 :) :); (Transfer.discharge _ _ (atlases z) _ _ q50 q180 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty q14) _
        (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q37 q29) q35) q40)) q181 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite q14) _ (Transfer.tr_fact (IsHFinite q14.L) _ q39) q183 :) :);
        (Transfer.dischargeProof _ _ _ (Ambient.complex z.toAmbient) _ q34 q185 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q27 q27) q187 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q24.stage Type ℝ) q189 :) :); (Transfer.dischargeProof _ _ _ (Settings.n_pos q14) _ q23 q191 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q18 q18) q193 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage Type ℕ) q195 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q197 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage
        (Type 1) Type) q199 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q201 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q203 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q205 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q207 :)
      exact Transfer.doneClose _ _ q209); clear p s t k fit h hs ht i j l a b; intro fld kit L n hn bar _ _ _ maps p s i t j k l a b a₀ _ _ _ _)
  refine ⟨i,j,l,Band.ext ?_ ?_⟩
  · rw [Band.a_scale _ (rho_pos ..),a,rho,zpow_natCast]
  · rw [Band.b_scale _ (rho_pos ..),b,rho,zpow_natCast]

lemma LensMatch.lit (h : z.LensMatch s t p k) (c : z.Cell p) :
    c.Lit s ↔ c.Lit t := by
  (suffices q0 : ∀ (fld : StationField), (@Kit fld.K _ (NF.kits._proof_1 ⟨PUnit.unit, fld⟩)) → ∀ (L : Type), ∀ (n : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) n) → ∀ (bar : ℝ) (hl : IsTotallyComplex fld.K) (hf : Finite L)
     (he : Nonempty L) (maps : (p : Nat.Primes) → Atlas fld p n bar) {p : Nat.Primes} {s t : Stamp} {k : ℕ}, Atlas.LensMatch (maps p) s t k → ∀ (c : Atlas.Chip (maps p)), let a₀ := maps p; let this := hl; let this := hf;
     let this := Fintype.ofFinite L; let this := he; Atlas.Chip.Lit c s ↔ Atlas.Chip.Lit c t from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := fixed StationField
      have q157 := fun (q1 : ShelfModel.Stage) => have q155 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 z.k q2) => have q153 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q151 := (fun (q7 : Reidx q5.stage) (q8 : (i : ShelfModel.Sample) → Kit (q2 (q5.run (q7.run i))).K) (q9 : Rep q7.stage z.kit q8) => have q149 := (fun (q10 : Reidx q7.stage) (q11 : ∀ (i : ShelfModel.Sample), q8 (q10.run i) = q8
        (q10.run i)) => have q147 := (fun (q12 : ShelfModel.Sample → Type) (q13 : Rep q10.stage z.L q12) => have q145 := (fun (q14 : Reidx q10.stage) (q15 : ∀ (i : ShelfModel.Sample), q12 (q14.run i) = q12 (q14.run i)) =>
        have q29 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q7) q10) q14 :); have q143 := (fun (q16 : ShelfModel.Sample → ℕ) (q17 : Rep q14.stage z.n q16) => have q141 := (fun (q18 : Reidx q14.stage)
        (q19 : ∀ (i : ShelfModel.Sample), q16 (q18.run i) = q16 (q18.run i)) => have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q18.stage) (@Transfer.tr_std q18.stage ℕ 0) :);
        have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run i)) q20 (Rep.reidx q17 q18) :); have q22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q21 :); have q139 := (fun
        (q23 : Reidx q18.stage) (q24 : ∀ (i : ShelfModel.Sample), 0 < q16 (q18.run (q23.run i))) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q13 q14) q18) q23 :); have q137 := (fun (q25 : ShelfModel.Sample → ℝ)
        (q26 : Rep q23.stage z.bar q25) => have q135 := (fun (q27 : Reidx q23.stage) (q28 : ∀ (i : ShelfModel.Sample), q25 (q27.run i) = q25 (q27.run i)) => have q30 := (Rep.reidx (Rep.reidx (Rep.reidx q29 q18) q23) q27 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q27.run i)))))))) (@Transfer.Prog.models_empty q27.stage) q30 :);
        have q32 := (Transfer.Prog.tr_readProp _ (fun ρ => IsTotallyComplex ρ.2.K) _ _ q31 :); have q43 := (Rep.reidx (Rep.reidx (Rep.reidx q17 q18) q23) q27 :); have q133 := (fun (q33 : Reidx q27.stage)
        (q34 : ∀ (i : ShelfModel.Sample), IsTotallyComplex (q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q27.run (q33.run i))))))))).K) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ z.L _
        (fun i => q12 (q14.run (q18.run (q23.run (q27.run (q33.run i)))))) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx (Rep.reidx q35 q27) q33) :); have q37 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q36 :);
        have q131 := (fun (q38 : Reidx q33.stage) (q39 : ∀ (i : ShelfModel.Sample), Finite (q12 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run i)))))))) => have q46 := (Rep.reidx (Rep.reidx (Rep.reidx q26 q27) q33) q38 :);
        have q129 := (fun (q40 : Reidx q38.stage) (q41 : ∀ (i : ShelfModel.Sample), Nonempty (q12 (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))) => have q42 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run i))))))))))) (@Transfer.Prog.models_empty q40.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ q30 q33) q38) q40) :); have q44 := (Rep.reidx (Rep.reidx (Rep.reidx q43 q33) q38) q40 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run i))))))) q42 q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run i))))) q45 (Rep.reidx q46 q40) :);
        have q48 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q47 :); have q128 := (fun (q49 : Reidx q40.stage) (q50 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q5.run (q7.run
        (q10.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))))))) p (q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run i)))))))) (q25 (q27.run (q33.run (q38.run (q40.run
        (q49.run i))))))) (q51 : Rep q49.stage (maps z) q50) => have q56 := (Rep.reidx (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ q30 q33) q38) q40) q49 :); have q126 := (fun (q52 : Reidx q49.stage)
        (q53 : ∀ (i : ShelfModel.Sample), q50 (q52.run i) = q50 (q52.run i)) => have q57 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run i))))))))))))) (@Transfer.Prog.models_empty q52.stage) (Rep.reidx q56 q52) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run
        (q33.run (q38.run (q40.run (q49.run (q52.run i))))))))) q57 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q44 q49) q52) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run i))))))) q58 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q52) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2)
        (atlases z) _ (maps z) _ (fun i => q50 (q52.run i)) q59 (@Rep.reidx _ _ _ _ q50 q51 q52) :); have q124 := (fun (q54 : ShelfModel.Sample → Nat.Primes) (q55 : Rep q52.stage p q54) => have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ q54 q60 q55 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@atlas._proof_1 qi1 z p) _ q61 :); have q63 := (Transfer.tr_eq _ _ (atlas z p) (atlas z p) _ _ q62 q62 :); have q123 := (fun
        (q64 : Reidx q52.stage) (q65 : ∀ (i : ShelfModel.Sample), q50 (q52.run (q64.run i)) (q54 (q64.run i)) = q50 (q52.run (q64.run i)) (q54 (q64.run i))) => have q72 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _
        (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))))))))) (@Transfer.Prog.models_empty q64.stage) (@Rep.reidx _ q4 _ _ _
        (Rep.reidx q56 q52) q64) :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q54 (q64.run i)) q72 (Rep.reidx q55 q64) :); have q74 := (Rep.reidx (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ q44 q49) q52) q64 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run i)))))))))) q73 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run i)))))))) q75 (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q46 q40) q49) q52) q64) :); have q77 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run
        (q64.run i))) q76 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q50 q51 q52) q64) :); have q121 := (fun (q66 : ShelfModel.Sample → Stamp) (q67 : Rep q64.stage s q66) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ q66 q77 q67 :); have q119 := (fun (q68 : ShelfModel.Sample → Stamp) (q69 : Rep q64.stage t q68) => have q79 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _ q68 q78 q69 :); have q117 := (fun
        (q70 : ShelfModel.Sample → ℕ) (q71 : Rep q64.stage k q70) => have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q70 q79 q71 :); have q81 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.LensMatch
        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2 ρ.2) _ _ q80 :); have q116 := (fun (q82 : Reidx q64.stage) (q83 : ∀ (i : ShelfModel.Sample), Atlas.LensMatch (q50 (q52.run (q64.run (q82.run i))) (q54 (q64.run (q82.run i)))) (q66
        (q82.run i)) (q68 (q82.run i)) (q70 (q82.run i))) => have q84 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run
        (q49.run (q52.run (q64.run (q82.run i))))))))))))))) (@Transfer.Prog.models_empty q82.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx q56 q52) q64) q82) :); have q85 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q54 (q64.run (q82.run i))) q84 (Rep.reidx (Rep.reidx q55 q64) q82) :); have q86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run
        (q38.run (q40.run (q49.run (q52.run (q64.run (q82.run i))))))))))) q85 (@Rep.reidx _ _ _ _ _ q74 q82) :); have q87 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx q46 q40) q49) q52) q64) q82 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run (q82.run i))))))))) q86 q87 :);
        have q89 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run (q64.run (q82.run i)))) q88 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ q50 q51 q52) q64) q82) :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q89 :); have q115 := (fun (q91 : Reidx q82.stage) (q92 : (i : ShelfModel.Sample) → Atlas.Chip (q50
        (q52.run (q64.run (q82.run (q91.run i)))) (q54 (q64.run (q82.run (q91.run i)))))) (q93 : Rep q91.stage c q92) => have q94 := (Transfer.Prog.models_push _ (fun ρ => StationField) q4 _ z.k _ (fun i => q2 (q5.run (q7.run (q10.run
        (q14.run (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run (q82.run (q91.run i)))))))))))))))) (@Transfer.Prog.models_empty q91.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (Rep.reidx q56 q52) q64) q82) q91) :); have q95 := (Rep.reidx (Rep.reidx (Rep.reidx q55 q64) q82) q91 :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q54 (q64.run
        (q82.run (q91.run i)))) q94 q95 :); have q97 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ z.n _ (fun i => q16 (q18.run (q23.run (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run (q82.run
        (q91.run i)))))))))))) q96 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ q74 q82) q91) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ z.bar _ (fun i => q25 (q27.run (q33.run (q38.run (q40.run (q49.run (q52.run
        (q64.run (q82.run (q91.run i)))))))))) q97 (@Rep.reidx _ _ _ _ _ q87 q91) :); have q99 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q50 q51 q52) q64) q82) q91 :);
        have q100 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ (fun i => q50 (q52.run (q64.run (q82.run (q91.run i))))) q98 q99 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) (chip z p) _ c _ q92 q100 q93 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q66 (q82.run
        (q91.run i))) q101 (Rep.reidx (Rep.reidx q67 q82) q91) :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ t _
        (fun i => q68 (q82.run (q91.run i))) q101 (Rep.reidx (Rep.reidx q69 q82) q91) :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q104 :); have q106 := (Transfer.tr_iff (Cell.Lit c s)
        (Cell.Lit c t) _ _ q103 q105 :); have q113 : (∀ (q107 : ShelfModel.Sample), let a₀ := q50 (q52.run (q64.run (q82.run (q91.run q107)))) (q54 (q64.run (q82.run (q91.run q107)))); let this := q34 (q38.run (q40.run (q49.run (q52.run
                                           (q64.run (q82.run (q91.run q107))))))); let this := q39 (q40.run (q49.run (q52.run (q64.run (q82.run (q91.run q107)))))); let this := Fintype.ofFinite (q12 (q14.run (q18.run (q23.run (q27.run
                                           (q33.run (q38.run (q40.run (q49.run (q52.run (q64.run (q82.run (q91.run q107))))))))))))); let this := q41 (q49.run (q52.run (q64.run (q82.run (q91.run q107))))); Atlas.Chip.Lit (q92 q107) (q66
                                           (q82.run (q91.run q107))) ↔ Atlas.Chip.Lit (q92 q107) (q68 (q82.run (q91.run q107)))) := (fun (q107 : ShelfModel.Sample) => let q108 := (q49.run (q52.run (q64.run (q82.run (q91.run q107)))) :);
        let q109 := (q40.run q108 :); let q110 := (q38.run q109 :); let q111 := (q27.run (q33.run q110) :); (q0 _ (q8 (q10.run (q14.run (q18.run (q23.run q111))))) _ _ (q24 q111) _ (q34 q110) (q39 q109) (q41 q108) _ (q83 (q91.run q107))
        (q92 q107) :) :); (Transfer.doneBase q91.stage _ (Transfer.finish _ _ q106 q113) :) :); (Transfer.discharge _ _ (chip z p) _ _ q90 q115 :) :); (Transfer.dischargeProof _ _ _ h _ q81 q116 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q64.stage Type ℕ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type Stamp) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64.stage Type Stamp) q121 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ q63 q123 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q52.stage Type Nat.Primes) q124 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ _ _ _ _ q50 q50 q51 q51) q126 :) :); (Transfer.discharge _ _ (atlases z) _ _ q48 q128 :) :); (Transfer.dischargeProof _ _ _ (Settings.nonempty z.toSettings) _ (@Transfer.tr_nonempty _ _ _ (@Rep.reidx _ _ _ _ _
        (Rep.reidx (Rep.reidx q35 q27) q33) q38)) q129 :) :); (Transfer.dischargeProof _ _ _ (Settings.finite z.toSettings) _ (Transfer.tr_fact (IsHFinite z.L) _ q37) q131 :) :); (Transfer.dischargeProof _ _ _
        (Ambient.complex z.toAmbient) _ q32 q133 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q26 q26) q135 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q23.stage Type ℝ) q137 :) :);
        (Transfer.dischargeProof _ _ _ (Settings.n_pos z.toSettings) _ q22 q139 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q17 q17) q141 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q14.stage Type ℕ) q143 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q13 q13) q145 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage (Type 1) Type) q147 :) :);
        (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q8 q8 q9 q9) q149 :) :); (Transfer.discharge _ _ (NF.kits z.k) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ _ q2 q3 q5))) q151 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q153 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q155 :)
      exact Transfer.doneClose _ _ q157); clear p s t k lit h c; intro fld kit L n hn bar _ _ _ maps p s t k h c a₀ _ _ _ _); exact h.lit c

end Params
end OAI.NumberTheory.RankCircuits.Square
