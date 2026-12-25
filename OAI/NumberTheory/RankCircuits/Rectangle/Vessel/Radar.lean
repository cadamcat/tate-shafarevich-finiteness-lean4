-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Lens.Cell

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}

lemma bow_part (l : t ≤ s) (x) (K : z.soil p) :
    (z.bow s.a x - z.bow t.a x).Sends K (z.ghost t) := by
  intro c y _
  by_cases h : c.Lit t
  · rw [Rod.sub_hit,bow,bow]
    by_cases k : c ∈ z.fog s.a x
    · rw [z.prune_on k,z.prune_on ((h.fog l x).mp k),sub_self]; simp
    · rw [z.prune_off k,z.prune_off ((h.fog l x).not.mp k),sub_self]; simp
  · exact z.ghost_all h _

def rotor (s p a) (x : ℝˢ) : RadialView (z.hull s p a).obj :=
  fun y => z.sail s s p a a (z.bow x y)

/-- Radial projectors on slot by arc masks. -/
def radar (s p a) := z.rotor s p a s.a

theorem legal_rotor : Legal z.rotor := by unfold rotor; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => Plot.app (Plot.app
                                            (Plot.app (Plot.app (Plot.app (Plot.app (legal_sail z J_4) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
                                            (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹NSA.Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app
                                            (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_4) (Plot.app
                                            (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_2› J_4) (Plot.app
                                            (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_2› J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                            (legal_ieval_const r_3 J_4) (plot_id J_4))))) (Transfer.Prog.plot_read
  ((ρ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type) × (Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop)) (fun ρ => Atlas.Rod
  (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.1.2) (fun ρ => Atlas.prune ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × Type)
  (fun ρ => Atlas.Chip (ρ.1.2 ρ.1.1.1.1.2) → Prop) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => Type)
  (Transfer.Prog.plot_push ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ =>
  Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
  (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto z.n J_4)) (legal_auto z.bar J_4)) (legal_auto (maps z.toParams) J_4)) (legal_auto z.L J_4)) (Transfer.Prog.plot_read
  ((_ : (_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) × ℝ) (fun ρ => Atlas.Chip (ρ.1.1.2 ρ.1.1.1.1.1.2) → Prop) (fun ρ => Atlas.Fog
  (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((_ : (ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push
     ((ρ : (_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) × ((p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2)) (fun ρ => ℝ) (Transfer.Prog.plot_push
     ((_ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) × ℝ) (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℕ) (fun ρ => ℝ)
     (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField)
     (fixed StationField) Transfer.Prog.empty z.toAmbient.1) J_4) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4)
     (plot_id J_4)))))) (legal_auto z.n J_4)) (legal_auto z.bar J_4)) (legal_auto (maps z.toParams) J_4)) (Plot.app (Plot.asLegal ‹NSA.Plot x_3› J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) ‹NSA.Plot x_4›))))
theorem legal_radar : Legal z.radar := by unfold radar; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (legal_rotor z J_2) (Plot.app
                                            (Plot.asLegal ‹NSA.Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹NSA.Plot x_1› J_2) (Plot.app
                                            (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹NSA.Plot x_2›) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
  (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app
  (Plot.asLegal ‹NSA.Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))
variable (hp : z.Has p) (hs : z.Live s)
variable (ha : z.Valid a) (hb : z.Valid b)

include hp hs ha

lemma cruise_rotor (x y) : z.Cruise (z.rotor s p a x y) (z.bow x y) :=
  z.plot_sail hp hs hs ha ha (z.bow_sends ..)

lemma cruise_radar (x) : z.Cruise (z.radar s p a x) (z.bow s.a x) := z.cruise_rotor hp hs ha ..

lemma rotor_rainbow :
    z.Rainbow (z.hull s p a) (z.stern (p := p) s a) (z.bowtop s a)
      (z.rotor s p a) (z.bar*s.t) s.a s.b where
  model := z.model_hull hp hs ha
  legal := by exact fun I => Plot.app (Plot.app (Plot.app (Plot.app (legal_rotor z I) (legal_auto s I)) (legal_auto p I)) (legal_auto a I)) (legal_auto (Slot.a s) I)
  sign x y := (z.cruise_rotor hp hs ha x y).paints
  pos := s.a_pos
  le := s.lt.le
  cap := s.b_le.trans (by rw [mul_comm]; gcongr <;> (first
                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                        have q4 := Tropic.Step.inv_good q3 (HB.a (Slot.I s)) ((Slot.a s)⁻¹) rfl true false
                                                        have q6 := Tropic.Op.ltNot q3 (Tropic.Step.zero q3) (HB.a (Slot.I s))
                                                        have q8 := fun (q5 : ¬Tropic.Good q3 true false (Slot.a s)⁻¹) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q3 true true (HB.a (Slot.I s))) q6 (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                          (@Tropic.Step.inv_good q3 _ _ rfl _ _) (@Tropic.Step.sign_cover q3 _ q5))
                                                        have q9 := fun (q1 : ¬0 ≤ Slot.a s) => q1 (Iff.mp q4 (Classical.byContradiction q8))
                                                        exact Classical.byContradiction q9)
                                                     | (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        have q4 := Tropic.Op.leSub ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }) 2 (HPrime.num p)
                                                        have q5 := @Iff.mpr _ (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } true true
                                                          (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 } 2 (HPrime.num p))) q4 (@Iff.mp _ _ q4 (@HPrime.num_two_le p))
                                                        exact Classical.byContradiction (fun (q1 : ¬2 ≤ HPrime.num p) => q1 q5))))
  md := by (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 _
            let q2 := z.toParams
            let q3 := q2.toSettings
            let q4 := q3.G
            let q5 := q3.bar
            let q6 := q5 * Slot.t s
            have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
            let q9 := Scale.v q3.u
            let q10 := Tropic.Step.one q8
            have q11 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q5 q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
            let q12 := Scale.v q3.r
            have q13 := Tropic.Step.cmp_link q8 q12 q5 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
            have q15 := Tropic.Op.ltNot q8 (Tropic.Step.zero q8) (Slot.t s)
            have q17 := fun (q14 : Tropic.Good q8 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q8 true true (Slot.t s)) q15 (Slot.t_pos s) (Tropic.Step.of_zero q8 (Slot.t s) true q14)
            have q18 := Tropic.Step.prod_nz q8 q5 (Slot.t s) q6 rfl (Tropic.Step.cmp_z _ _ _ _ q11) q17
            let q19 := slotCap q2
            let q20 := floorWide q2
            let q21 := Scale.v (d q2)
            have q22 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 2 q5 13 rfl rfl
            have q23 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 3 (Slot.t s) 13 rfl rfl
            have q24 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 1 q6 13 rfl rfl
            have q25 := Tropic.Mag.ofMul _ _ _ _ q22 _ _ q23 _ _ q24 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q6) q18
            have q26 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q12) (Scale.v q3.h)) q19) q20) q21) _ q25
            have q27 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q12) (Scale.v q3.h)) q19) q20) q21)
            have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q27)
            have q29 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28)
            have q30 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (@Tropic.spot_intro q8 _ 0 q10 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11) (Tropic.Mag.rightMark _ _ _ _ q29)
            have q31 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q19 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
            let q32 := Tropic.Step.two q8
            have q33 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 5 q19 13 rfl rfl
            have q34 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 4 (Tropic.Step.cost q8 q19) 13 rfl rfl
            have q35 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Scale.v q4) q12) (Scale.v q3.h)) q19) q20) q21)
            have q36 := Tropic.Mag.weak _ _ _ q32 _ _ q33 _ _ q34 (Tropic.Step.cost_lb q8 q19) (Tropic.Step.cmp_z _ _ _ _ q31) q35
            have q38 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 14 (Tropic.Op.sub q8 (Slot.t s) q19) 13 rfl rfl
            have q39 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q19)) (Tropic.Op.leSub q8 (Slot.t s) q19) (@And.right _ _ (@And.right _ _ hs))
            have q43 := fun (q37 : ¬Tropic.Promo q8 true (Slot.t s) q19) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (@Tropic.Lin.ofNotPromo q8 _ _ _ q19 _ q33 q37) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 13 14))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 _ _ _ _ (@Tropic.Lin.radd q8 _ _ _
              (@Tropic.spot_intro q8 _ 14 _ 13 rfl rfl) q19 _ q33 _ _ q23 (@Tropic.Op.subRow q8 _ q19))) _ q40 :);
              (Tropic.Lin.finish q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s) fun h =>
                                         Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v q3.h)) fun h =>
                 Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13 (fun h =>
                 Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 13 3)) q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 14))
                 (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 14))))) q41 0
                 (@Tropic.checked q8 _ _ 13 rfl rfl) (@Iff.mp _ _ q15 (Slot.t_pos s)) :)
            have q44 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43)
            have q45 := Tropic.Mag.weak _ _ _ q32 _ _ q23 _ _ q33 q44 q17 q35
            have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q19 _ (@Tropic.spot_intro q8 _ 4 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q19 q28)) _ (Tropic.Mag.plus _ _ _ _ q36 _ q45)
            have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q30) _ q46
            have q48 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 0 q10 13 rfl rfl
            have q49 := Tropic.checked q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                               fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 (Scale.v q3.h))
              fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13 (fun h =>
              Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
            have q51 := @Iff.mp _ (¬Tropic.Cmp q8 q12 (Scale.v q3.h) q10) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
            have q52 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 6 (Scale.v q3.h) 13 rfl rfl
            have q53 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 7 (Tropic.Step.cost q8 (Scale.v q3.h)) 13 rfl rfl
            have q54 := Tropic.Mag.weak _ _ _ q32 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q8 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q51) q35
            have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q28))) _ q54
            have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q48)) _ q55
            have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q8 _ 6 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q13 _ q56 (@Tropic.checked q8 _ _ 13 rfl rfl)
            have q58 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.h) (Scale.v q4) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
            have q59 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 8 (Scale.v q4) 13 rfl rfl
            have q60 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 9 (Tropic.Step.cost q8 (Scale.v q4)) 13 rfl rfl
            have q61 := Tropic.Mag.weak _ _ _ q32 _ _ q59 _ _ q60 (Tropic.Step.cost_lb q8 (Scale.v q4)) (Tropic.Step.cmp_z _ _ _ _ q58) q35
            have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 9 _ 13 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ q12 q29)) _ q61
            have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q48)) _ q62
            have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q8 _ 8 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q13 _ q63 (@Tropic.checked q8 _ _ 13 rfl rfl)
            have q66 := @Iff.mp _ (¬Tropic.Cmp q8 q19 q20 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
            have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q20 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
            have q68 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 10 q20 13 rfl rfl
            have q69 := Tropic.spot_intro q8 ({ base := 13, env := Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q10) (Tropic.fork q8 1 (fun h => q6) fun h => q5)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => Slot.t s)
                                                  fun h => Tropic.Step.cost q8 q19) (Tropic.fork q8 5 (fun h => q19) fun h => Scale.v q3.h))) (Tropic.fork q8 10 (Tropic.fork q8 8 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8
              (Scale.v q3.h)) fun h => Scale.v q4) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 (Scale.v q4)) fun h => q20)) (Tropic.fork q8 12 (Tropic.fork q8 11 (fun h => Tropic.Step.cost q8 q20) fun h => q21) (Tropic.fork q8 13
              (fun h => Tropic.Step.cost q8 q21) fun h => Tropic.Op.sub q8 (Slot.t s) q19))) }) 11 (Tropic.Step.cost q8 q20) 13 rfl rfl
            have q70 := Tropic.Mag.weak _ _ _ q32 _ _ q68 _ _ q69 (Tropic.Step.cost_lb q8 q20) (Tropic.Step.cmp_z _ _ _ _ q67) q35
            have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q20 _ (@Tropic.spot_intro q8 _ 11 _ 13 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q20 (Tropic.Mag.leftMark _ _ _ _ q27))) _ q70
            have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q48)) _ q71
            have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q8 _ 10 q20 13 rfl rfl) q66 q13 _ q72 (@Tropic.checked q8 _ _ 13 rfl rfl)
            have q74 := @Iff.mp _ (¬Tropic.Cmp q8 q20 q21 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
            have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ q48)) _ (@Tropic.Mag.plus q8 _ _ _ (@Tropic.Mag.marked q8 _ _ q21 _ (@Tropic.spot_intro q8 _ 13 _ 13 rfl rfl)
              (@Tropic.Mag.rightMark q8 _ _ q21 q27)) _ (@Tropic.Mag.weak q8 _ _ q32 q21 _ (@Tropic.spot_intro q8 _ 12 q21 13 rfl rfl) _ _ (@Tropic.spot_intro q8 _ 13 _ 13 rfl rfl) (@Tropic.Step.cost_lb q8 q21)
              (@Tropic.Step.cmp_z q8 q20 q21 q10 q74) q35))
            have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q8 _ 12 q21 13 rfl rfl) q74 q13 _ q75 (@Tropic.checked q8 _ _ 13 rfl rfl)
            have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q22 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q13 _ q30 (@Tropic.checked q8 _ _ 13 rfl rfl)
            have q80 := fun (q1 : ¬Scale.Mod q4 q6) => have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q24 q1 q13 _ q47 q49 :); have q65 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q57) q64 :);
              have q77 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q65 q73) q76 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q78) :)
            exact Classical.byContradiction q80)
  density c hc := by
    rw [stern,bowtop,←stroke_four_two,Wind.swap,density_wind]
    exact z.density_gust hs (by (set_option backward.isDefEq.respectTransparency false in
                                 rename_i qi1 _
                                 let q2 := z.toSettings
                                 let q3 := q2.bar
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q3 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                 have q7 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q3 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                 have q8 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                      (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 2 (Tropic.Step.cost q5
                                   (Scale.v q2.h)) 7 rfl rfl
                                 have q9 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                 have q10 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                 have q11 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                 let q12 := Tropic.Step.two q5
                                 have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                       (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 1 (Scale.v q2.h) 7 rfl rfl
                                 have q14 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q2.r) (Scale.v q2.h)) (Scale.v q2.G))
                                 have q15 := Tropic.Mag.weak _ _ _ q12 _ _ q13 _ _ q8 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q11) q14
                                 have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q8 q10) _ q15
                                 have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q16
                                 have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q7 _ q17
                                   (@Tropic.checked q5 _ _ 7 rfl rfl)
                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q5)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                 have q20 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                       (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 3 (Scale.v q2.G) 7 rfl rfl
                                 have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                       (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 4 (Tropic.Step.cost q5
                                   (Scale.v q2.G)) 7 rfl rfl
                                 have q22 := Tropic.Mag.weak _ _ _ q12 _ _ q20 _ _ q21 (Tropic.Step.cost_lb q5 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q19) q14
                                 have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q9)) _ q22
                                 have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 7 rfl rfl))) _ q23
                                 have q25 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                       (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                 have q26 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Scale.v q2.h) fun h => Tropic.Step.cost q5 (Scale.v q2.h)))
                                                                    (Tropic.fork q5 3 (fun h => Scale.v q2.G) (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.G)) fun h => q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                   (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
                                 have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q20 q19 q7 _ q24 q26
                                 have q30 := fun (q1 : ¬Scale.Mod q2.G q3) => have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) q1 q7 _ (@Tropic.Mag.weak q5 _ _ _ q3 _
                                   (@Tropic.spot_intro q5 _ 5 q3 7 rfl rfl) _ _ q25 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q6) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)))
                                   (@Tropic.checked q5 _ _ 7 rfl rfl) :); have q29 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q27) q28 :); (Tropic.Mag.finish _ _ q29 :)
                                 exact Classical.byContradiction q30)) (z.beats_bar p) a c (Cell.fog_lit.mp hc)
  total := by
    rw [mul_assoc, ←s.full.muOn,s.muOn_full]
    exact (z.model_hull hp hs ha).size.trans (z.vol_stern hp hs a)

lemma radar_on : (z.radar s p a).On s.a s.b := (z.rotor_rainbow hp hs ha).on

lemma radar_rank {x y} (c : s.Cell x y) :
    ((z.radar s p a).slice x y).range.dim = z.B * (z.unit * z.G.res (s.muOn x y)) := by
  have k := z.rotor_rainbow hp hs ha
  rw [radar,k.slice c.1 c.2.1 c.2.2]
  have d := k.dim c.1 c.2.1 c.2.2
  rw [mul_assoc,←c.muOn] at d
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  rw [z.payload (by (set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2
                     let q2 := z.toSettings
                     let q3 := q2.G
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := q2.bar
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                     have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q6 (Tropic.Step.one q5) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                     let q9 := q6 * Slot.muOn s x y
                     let q10 := Scale.R.val (Obj.Sub.dim (Hom.range (rotor z s p a x y)) / Chassis.unit z.toChassis)
                     have q11 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) 2 q6 13 rfl rfl
                     have q12 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) 1 (Slot.muOn s x y) 13 rfl rfl
                     have q13 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) 3 q9 13 rfl rfl
                     let q16 := Scale.v q3
                     let q20 := Tropic.Step.two q5
                     have q21 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 13 rfl rfl) q9 _ q13 q10 _ (@Tropic.spot_intro q5 _ 5 q10 13 rfl rfl)
                       (@Tropic.Op.subRow q5 q10 q9)))
                     have q23 := Tropic.Mag.strong _ _ q16 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl) _ _ q11 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q8
                     have q24 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) 5 q10 13 rfl rfl
                     have q25 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) 0 (Tropic.Step.one q5) 13 rfl rfl
                     have q26 := @Scale.R.mod q3 (Obj.Sub.dim (Hom.range (rotor z s p a x y)) / Chassis.unit z.toChassis)
                     have q32 := Tropic.spot_intro q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) 4 (q10 - q9) 13 rfl rfl
                     have q37 := @Iff.mp _ (¬Tropic.Cmp q5 q16 (Tropic.Step.one q5) (q10 - q9)) (@Iff.refl _) d
                     have q40 := Tropic.checked q5 ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9)
                       (Tropic.fork q5 4 (fun h => q10 - q9) fun h => q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                       (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))
                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                     have q42 := fun (q1 : ¬Scale.Mod q3 (Slot.muOn s x y)) => have q14 := (Tropic.Step.prod_nz q5 q6 (Slot.muOn s x y) q9 rfl (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Step.cmp_z q5 _ _ _ q1) :);
                       have q15 := (Tropic.Mag.ofMul _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q9) q14 :); have q17 := (Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q15) :); have q18 := (Tropic.Mag.plus _ _ _ _
                       (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl))) _ q17 :); have q31 := (fun (q22 : Tropic.Cmp q5 q20 q9 q10) => have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q24 _ _ q25 q26
                       (Tropic.Step.cmp_link _ _ _ _ q22 q14) (Tropic.Mag.rootMark q5 q16) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q24 q22 q14 (Tropic.Mag.twoMark q5 q16) :); have q29 := (Tropic.Mag.plus _ _ _ _ q23 _
                       (Tropic.Mag.plus _ _ _ _ q27 _ q28) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 13 rfl rfl) _ _ q12 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q18 _ q29) (@Tropic.checked q5 _ _ 13 rfl rfl) :);
                       (Tropic.Mag.finish _ _ q30 :) :); have q35 := (fun (q19 : ¬Tropic.Cmp q5 q20 q9 (q10 - q9)) => have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                       (Tropic.Lin.ofSmall _ _ false _ true _ _ q24 q31) (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q32 q19) :); (Tropic.Lin.finish q5
                       ({ base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) (Tropic.fork q5 1 (fun h => Slot.muOn s x y) fun h => q6)) (Tropic.fork q5 3 (fun h => q9) (Tropic.fork q5 4 (fun h => q10 - q9)
                       fun h => q10)) }) false q9 true (Tropic.Pack.spot (Nat.pow 13 3)) q13 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 3)))
                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q33) 0
                       (@Tropic.checked q5 _ _ 13 rfl rfl) q14 :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) q14 :); have q38 := (Tropic.Mag.strong _ _ q16 _ _ _ q32 _ _ q25 q37 q36 :);
                       have q39 := (Tropic.Mag.plus _ _ _ _ q38 _ (@Tropic.Mag.plus q5 _ q16 _ q23 _ (@Tropic.Mag.weak q5 _ q16 q20 q9 _ q13 _ _ q32 (Classical.byContradiction q35) q14 (Tropic.Mag.twoMark q5 q16))) :);
                       have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ q25 _ _ q12 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q18 _ q39) q40 :); (Tropic.Mag.finish _ _ q41 :)
                     exact Classical.byContradiction q42))]; exact (Scale.res_eq d.symm).symm

lemma clipHull_radar (l : t ≤ s) (x) :
    (z.clipHull s t p a).comp (z.radar s p a x) =
      (z.radar t p a x).comp (z.clipHull s t p a) := by
  have h := z.plot_clipHull hp hs ha l
  refine (h.comp (z.cruise_radar hp hs ha x)).eq_of
    ((z.cruise_radar hp (hs.mono l) ha x).comp h) ?_
  rw [one_mul,mul_one]
  exact (z.bow_part l x _).to (z.ghost_stern ..)

include hb

lemma radar_carry {A : z.localMat p} (h : z.Visa s a b A) (x) :
    (z.radar s p b x).comp (z.carry s p a b A) =
      (z.carry s p a b A).comp (z.radar s p a x) :=
  let k := z.cruise_poem hp hs ha hb h
  ((z.cruise_radar hp hs hb x).comp k).eq (k.comp (z.cruise_radar hp hs ha x)) (z.bow_comm ..)

end Boat
end OAI.NumberTheory.RankCircuits.Square
