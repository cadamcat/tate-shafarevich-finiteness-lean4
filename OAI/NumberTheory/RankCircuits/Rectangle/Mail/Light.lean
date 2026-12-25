-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: monochrome, now incl extra grid -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.WakeDigit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX Params Obj

namespace Boat
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s : Slot} {x y h : ℝˢ}

lemma launch₂_kernel (hp : z.Has p) (hs : z.Live s) (hx : z.Width x) :
    z.red₂ p (z.ev s x).ker.zone ≤ (z.launch₂ s p x).ker.zone := by
  have f := z.plot_launch₂ hp hs hx.strip
  rw [f.source.mark_zone f.ker f.low.pull]
  refine le_inf (z.Q.red_mono p (z.ev s x).ker.hi)
    ((z.monochrome hp (.inl hs) hx).trans (z.hot_mono hp le_sup_right ?_))
  rw [Rod.pull_iff,Rod.sends_one]
  exact sup_le (z.ghost_for ..) f.target.low

variable (hs : z.Extra s)
include hs

omit [Fair z] in
private lemma pitch {c : z.Cell p} (t : c.Lit s) : c.pitch s < s.b := by
  have l : s.b ≤ z.bar := by (set_option backward.isDefEq.respectTransparency false in
                              rename_i qi1
                              let q2 := z.toParams
                              let q3 := q2.toSettings
                              let q4 := q3.bar
                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                              let q7 := Tropic.Step.two q6
                              let q8 := Tropic.Step.one q6
                              have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v q3.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                              have q10 := Tropic.Step.cmp_link q6 (Scale.v q3.sharp) (Scale.v q3.G) q8 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                              let q11 := slotCap q2
                              let q12 := floorWide q2
                              have q13 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) 2
                                (Tropic.Step.cost q6 q11) 11 rfl rfl
                              have q14 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (d q2)) q11) q12)
                              have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                              have q16 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q13 q15)
                              let q17 := Scale.v q3.u
                              have q18 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q11 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                              have q19 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b
                                (Slot.I s)) q11))) }) 3 q11 11 rfl rfl
                              have q20 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (d q2)) q11) q12)
                              have q21 := Tropic.Mag.weak _ _ _ q7 _ _ q19 _ _ q13 (Tropic.Step.cost_lb q6 q11) (Tropic.Step.cmp_z _ _ _ _ q18) q20
                              have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 8 _ 11 rfl rfl) q4 _ (@Tropic.spot_intro q6 _ 1 q4 11 rfl rfl) _ _
                                (@Tropic.spot_intro q6 _ 9 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q4))) _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 10 _ 11 rfl rfl) q11 _ q19 _ _ (@Tropic.spot_intro q6 _ 9 _ 11 rfl rfl)
                                (@Tropic.Op.subRow q6 _ q11))
                              have q27 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) 8
                                (Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) 11 rfl rfl
                              have q30 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) 10
                                (Tropic.Op.sub q6 (HB.b (Slot.I s)) q11) 11 rfl rfl
                              have q31 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (HB.b (Slot.I s)) q11)) (Tropic.Op.leSub q6 (HB.b (Slot.I s)) q11) (@And.right _ _ (@And.right _ _ hs))
                              have q33 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                              have q34 := @Iff.mp (0 < q4) (¬Tropic.Good q6 true true q4) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q4) q33
                              have q38 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d q2)) q4 q8) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                              have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q12 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                              have q43 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                              have q44 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b
                                (Slot.I s)) q11))) }) 4 q12 11 rfl rfl
                              have q45 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) 5
                                (Tropic.Step.cost q6 q12) 11 rfl rfl
                              have q46 := Tropic.Mag.weak _ _ _ q7 _ _ q44 _ _ q45 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q43) q20
                              have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q12 _ (@Tropic.spot_intro q6 _ 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q12 q14)) _ q46
                              have q48 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl))) _ q47
                              have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 4 q12 11 rfl rfl) q42 q10 _ q48 (@Tropic.checked q6 _ _ 11 rfl rfl)
                              have q50 := @Iff.mp _ (¬Tropic.Cmp q6 q12 (Scale.v (d q2)) q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                              have q51 := @Iff.mp _ (¬Tropic.Cmp q6 q17 (Scale.v (d q2)) q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                              have q52 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) 6
                                (Scale.v (d q2)) 11 rfl rfl
                              have q53 := Tropic.spot_intro q6 ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3
                                                                    (fun h => q11) fun h => q12))) (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h =>
                                Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) 7
                                (Tropic.Step.cost q6 (Scale.v (d q2))) 11 rfl rfl
                              have q54 := Tropic.Mag.weak _ _ _ q7 _ _ q52 _ _ q53 (Tropic.Step.cost_lb q6 (Scale.v (d q2))) (Tropic.Step.cmp_z _ _ _ _ q51) q20
                              have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q6 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q14))) _ q54
                              have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl))) _ q55
                              have q57 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 0 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 _ 11 rfl rfl) q50 q10 _ q56 (@Tropic.checked q6 _ _ 11 rfl rfl)
                              have q59 := fun (q1 : ¬Slot.b s ≤ q4) => have q26 := (fun (q24 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I s)) q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q4)
                                (@Tropic.Step.sign_cover q6 _ q24)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q27 (Classical.byContradiction q26) :); have q29 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q23)
                                (Tropic.Pack.spot (Nat.pow 11 8)) q28 :); have q36 := (fun (q22 : ¬Tropic.Promo q6 true q4 q11) => have q32 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                                (@Tropic.Lin.ofNotPromo q6 _ q4 _ q11 _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q30 q31) :); (Tropic.Lin.finish q6
                                ({ base := 11, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q4) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q11) (Tropic.fork q6 3 (fun h => q11) fun h => q12)))
                                     (Tropic.fork q6 7 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q12) (Tropic.fork q6 6 (fun h => Scale.v (d q2)) fun h => Tropic.Step.cost q6 (Scale.v (d q2)))) (Tropic.fork q6 8 (fun h =>
                                Tropic.Op.sub q6 (HB.b (Slot.I s)) q4) (Tropic.fork q6 9 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q11))) }) true q4 true (Tropic.Pack.spot (Nat.pow 11 1))
                                (@Tropic.spot_intro q6 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot
                                (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))))
                                (Tropic.Lin.plus _ _ _ _ _ q29 _ q32) 0 (@Tropic.checked q6 _ _ 11 rfl rfl) q34 :) :); have q37 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q36) :); have q39 := (Tropic.Mag.weak _ _ _ q7 _ _
                                (@Tropic.spot_intro q6 _ 1 q4 11 rfl rfl) _ _ q19 q37 (Tropic.Step.cmp_z _ _ _ _ q38) q20 :); have q40 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q21 _ q39) :);
                                have q41 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q10 _ q40
                                (@Tropic.checked q6 _ _ 11 rfl rfl) :); have q58 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q49) q57 :); (Tropic.Mag.finish _ _ q58 :)
                              exact Classical.byContradiction q59)
  (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ)
     (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2) {c : Atlas.Chip (capture_3 p)} {s : Stamp}, Atlas.Chip.Lit c s → s.b ≤ capture_2 → Atlas.Chip.freq c s < s.b from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := z.toParams
      let q11 := fixed ℝ
      let q19 := atlases q4
      let q20 := maps q4
      let q30 := chip q4 p
      have q85 := fun (q1 : ShelfModel.Stage) => have q83 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q12 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q81 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q79 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q13 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q4.n _ q7 q12 q8 :); have q77 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q4.bar _ q9 q13 q10 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q14 :); have q76 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q16.run i)) p (q7
        (q16.run i)) (q9 (q16.run i))) (q18 : Rep q16.stage q20 q17) => have q21 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q16.run i)) (@Transfer.Prog.models_empty q16.stage)
        (@Rep.reidx q1 _ _ _ q2 q3 q16) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run i)) q21 (Rep.reidx q6 q16) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q4.n _ (fun i => q7 (q16.run i)) q22 (Rep.reidx q8 q16) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q4.bar _ (fun i => q9 (q16.run i)) q23 (@Rep.reidx q1 q11 _ _ q9 q10 q16) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ q17 q24 q18 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) _ _ q25 :);
        have q75 := (fun (q27 : Reidx q16.stage) (q28 : (i : ShelfModel.Sample) → Atlas.Chip (q17 (q27.run i) (q5 (q16.run (q27.run i))))) (q29 : Rep q27.stage c q28) => have q33 := (Transfer.Prog.models_push _ (fun ρ => StationField)
        (fixed StationField) _ q4.k _ (fun i => q2 (q16.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q16) q27) :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q27.run i))) q33 (Rep.reidx (Rep.reidx q6 q16) q27) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q16.run (q27.run i))) q34
        (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q16) q27) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q4.bar _ (fun i => q9 (q16.run (q27.run i))) q35 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx q1 q11 _ _ q9 q10 q16) q27) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q27.run i)) q36 (@Rep.reidx _ q19 _ q20 q17 q18 q27) :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q30 _ c _ q28 q37 q29 :); have q73 := (fun (q31 : ShelfModel.Sample → Stamp) (q32 : Rep q27.stage s q31) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Stamp)
        (fixed Stamp) _ s _ q31 q38 q32 :); have q40 := (Transfer.Prog.tr_readProp _ (fun ρ => Atlas.Chip.Lit ρ.1.2 ρ.2) _ _ q39 :); have q72 := (fun (q41 : Reidx q27.stage) (q42 : ∀ (i : ShelfModel.Sample), Atlas.Chip.Lit (q28 (q41.run i))
        (q31 (q41.run i))) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q31 (q41.run i)) (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q32 q41) :);
        have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (Slot.I._proof_1 s) _ q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q31 (q41.run i)).toBand)
        (@Transfer.Prog.models_empty q41.stage) q44 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Slot.b s) _ (fun i => (q31
        (q41.run i)).b) (@Transfer.Prog.models_empty q41.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q4.bar _ (fun i => q9 (q16.run (q27.run (q41.run i)))) q47 (@Rep.reidx _ q11 _ _ _ (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx q1 q11 _ _ q9 q10 q16) q27) q41) :); have q49 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q48 :); have q71 := (fun (q50 : Reidx q41.stage) (q51 : ∀ (i : ShelfModel.Sample), (q31 (q41.run
        (q50.run i))).b ≤ q9 (q16.run (q27.run (q41.run (q50.run i))))) => have q52 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q16) q27) q41) q50 :); have q53 := (Transfer.Prog.models_push _
        (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q16.run (q27.run (q41.run (q50.run i))))) (@Transfer.Prog.models_empty q50.stage) q52 :); have q54 := (Rep.reidx (Rep.reidx (Rep.reidx
        (Rep.reidx q6 q16) q27) q41) q50 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q16.run (q27.run (q41.run (q50.run i))))) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q16.run (q27.run (q41.run (q50.run i))))) q55 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q16) q27) q41) q50) :); have q57 := (Rep.reidx (@Rep.reidx _ q11 _ _ _
        (@Rep.reidx _ q11 _ _ _ (@Rep.reidx q1 q11 _ _ q9 q10 q16) q27) q41) q50 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ q4.bar _ (fun i => q9 (q16.run (q27.run (q41.run (q50.run i))))) q56 q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q19 _ q20 _ (fun i => q17 (q27.run (q41.run (q50.run i)))) q58 (@Rep.reidx _ q19 _ q20 _ (@Rep.reidx _ q19 _ q20 _
        (@Rep.reidx _ q19 _ q20 q17 q18 q27) q41) q50) :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Chip (ρ.2 ρ.1.1.1.2)) q30 _ c _ (fun i => q28 (q41.run (q50.run i))) q59 (@Rep.reidx _ q30 _ c _
        (@Rep.reidx _ q30 _ c q28 q29 q41) q50) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Stamp) (fixed Stamp) _ s _ (fun i => q31 (q41.run (q50.run i))) q60 (Rep.reidx (Rep.reidx q32 q41) q50) :);
        have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@Cell.pitch._proof_1 qi1 q4 p c s) _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Cell.pitch c s) _ (fun i => Atlas.Chip.freq (q28 (q41.run (q50.run i))) (q31
        (q41.run (q50.run i)))) (@Transfer.Prog.models_empty q50.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Band) (fixed Band) _ (Slot.I s) _ (fun i => (q31 (q41.run (q50.run i))).toBand)
        (@Transfer.Prog.models_empty q50.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (Slot.I._proof_1 s) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ s _ _ (@Transfer.Prog.models_empty q50.stage) (Rep.reidx
        (Rep.reidx q32 q41) q50))) :); have q65 := (Transfer.Prog.rep_read _ _ _ _ _ (HB.b._proof_1 (Slot.I s)) _ q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (Slot.b s) _ (fun i => (q31 (q41.run
        (q50.run i))).b) q63 q65 :); have q67 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q66 :); have q69 := (fun (q68 : ShelfModel.Sample) => q0 _ _ _ _ (q42 (q50.run q68)) (q51 q68) :); (Transfer.doneBase q50.stage _
        (Transfer.finish _ _ q67 q69) :) :); (Transfer.dischargeProof _ _ _ l _ q49 q71 :) :); (Transfer.dischargeProof _ _ _ t _ q40 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type Stamp) q73 :) :);
        (Transfer.discharge _ _ q30 _ _ q26 q75 :) :); (Transfer.discharge _ _ q19 _ _ q15 q76 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q77 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q79 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q81 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q83 :)
      exact Transfer.doneClose _ _ q85); clear p s hs pitch c t l; intro capture p capture capture capture c s t l); exact (Atlas.Chip.freq_lit t l).2

variable (hp : z.Has p)
include hp

-- As master_plain, sea_plain
omit [Fair z] in
private lemma shadow : z.sea ≤ z.stroke 8 ◃ z.plain (p := p) s := by
  have e : z.earth ≤ z.plain (p := p) s := by rw [plain_eq]; exact le_sup_left
  rw [sea_formula]
  refine sup_le ((Wind.mono _ e).trans (z.ballast_vs_gust (fun c k => ?_))) (Wind.mono _ e)
  have l : z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  rw [flag_canon,mul_one]
  have := z.pitch hs k
  obtain ⟨t,_,b⟩ := hs
  unfold loft at t
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := z.toParams
   let q3 := ask q2 p s
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q5 := Cell.height c (ieval (rhythm q2 8) c)
   let q6 := Cell.pitch c s
   let q7 := q5 * q6
   let q8 := q3 + q7
   let q9 : (Hy ℤ) := hnatCast (countMaster q2 p)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := (Slot.a s)⁻¹
   let q14 := q2.toSettings
   let q15 := q14.bar
   let q16 := q15 ^ 2
   let q17 := Tropic.Op.sub q12 q13 q16
   let q18 := Slot.t s * HPrime.log p
   let q19 := q3 - q18
   let q20 := Tropic.Step.one q12
   let q21 := slotCap q2
   let q22 := floorWide q2
   let q23 := Scale.v (d q2)
   have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q25 := q5 - 2 * q15
   let q26 := basic q2
   let q27 := bigger q2
   let q28 := Scale.v (Scale.mid q26 q27)
   let q29 := Scale.v q26
   let q30 := Scale.v q27
   let q31 := Tropic.Op.inv q12 2
   let q32 : (Tropic.Basis q12) := { base := 23, env := Tropic.fork q12 18 (Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q19) fun h => q20) (Tropic.fork q12 2 (fun h => q15) fun h => q16))
                                       (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q17) fun h => q3) (Tropic.fork q12 6 (fun h => q7) (Tropic.fork q12 7 (fun h => q8) fun h => Tropic.Op.sub q12 q8
                                       (hintCast q9 * HPrime.log p / hnatCast q14.n))))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => hintCast q9 * HPrime.log p / hnatCast q14.n) fun h => q18) (Tropic.fork q12 11
                                       (fun h => Tropic.Op.sub q12 q16 (hintCast q9 * HPrime.log p / hnatCast q14.n)) (Tropic.fork q12 12 (fun h => q13) fun h => Tropic.Op.sub q12 (HB.b (Slot.I s)) q6))) (Tropic.fork q12 15
                                       (Tropic.fork q12 14 (fun h => q6) fun h => HB.b (Slot.I s)) (Tropic.fork q12 16 (fun h => Tropic.Op.sub q12 (HB.b (Slot.I s)) q21) (Tropic.fork q12 17 (fun h => q21) fun h => q5)))))
                                       (Tropic.fork q12 27 (Tropic.fork q12 22 (Tropic.fork q12 20 (Tropic.fork q12 19 (fun h => Tropic.Step.cost q12 q21) fun h => q22) (Tropic.fork q12 21 (fun h => Tropic.Step.cost q12 q22) fun h => q23))
     (Tropic.fork q12 24 (Tropic.fork q12 23 (fun h => Tropic.Step.cost q12 q23) fun h => 2 * q15) (Tropic.fork q12 25 (fun h => q25) (Tropic.fork q12 26 (fun h => Tropic.Op.sub q12 (Slot.t s) q28) fun h => q28)))) (Tropic.fork q12 32
     (Tropic.fork q12 29 (Tropic.fork q12 28 (fun h => Slot.t s) fun h => HPrime.log p) (Tropic.fork q12 30 (fun h => Tropic.Step.cost q12 q28) (Tropic.fork q12 31 (fun h => q29) fun h => Tropic.Step.cost q12 q29))) (Tropic.fork q12 34
     (Tropic.fork q12 33 (fun h => q30) fun h => Tropic.Step.cost q12 q30) (Tropic.fork q12 35 (fun h => 1 / 2) (Tropic.fork q12 36 (fun h => q31) fun h => Tropic.Op.sub q12 (1 / 2) (HPrime.log p)))))) }
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q32 5 q3 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 7 q8 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q12 q32 _ _ (@Tropic.spot_intro q12 q32 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 9 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q12 q32 7 q8 23 rfl rfl) (@Tropic.Op.subRow q12 q8 _))
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 10 q18 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 5 q3 23 rfl rfl) (Tropic.Op.subRow q12 q3 q18)
   have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzPlus q12 q32 _ (@Tropic.Lin.radd q12 q32 _ _ (@Tropic.spot_intro q12 q32 11 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 9 _ 23 rfl rfl) q16 _
     (@Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) (@Tropic.Op.subRow q12 q16 _)) _ (@Tropic.Lin.radd q12 q32 q17 _ (@Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q16 _ (@Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) q13 _
     (@Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) (@Tropic.Op.subRow q12 q13 q16)))
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ q36
   let q39 := Tropic.Step.two q12
   let q40 := Scale.v q14.G
   have q41 := @Iff.mp _ (¬Tropic.Cmp q12 q40 q20 q25) (@Iff.refl _) (@beats_full qi1 q2 p c)
   have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q32 _ _ (@Tropic.spot_intro q12 q32 24 _ 23 rfl rfl) q15 _ (@Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) 1 2 (@Tropic.Op.scaleMul q12 _ q15 _ 1 2 rfl (@Tropic.Op.castRow q12 2)))
   have q44 := Tropic.Lin.rzPlus _ _ _ q43 _ (@Tropic.Lin.radd q12 q32 q25 _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 24 _ 23 rfl rfl) q5 _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl)
     (@Tropic.Op.subRow q12 q5 _))
   have q46 := @Iff.mp _ (¬Tropic.Cmp q12 q23 q15 q20) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
   have q47 := Tropic.Step.cmp_link q12 (Scale.v q14.r) q15 q20 (@And.right _ _ (@Settings.on_r q14)) (Tropic.Step.cmp_z _ _ _ _ q46)
   have q49 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q12 q32 _ (@Tropic.Lin.radd q12 q32 q17 _ (@Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) q13 _
     (@Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) (@Tropic.Op.subRow q12 q13 q16)))
   let q56 := Tropic.Step.zero q12
   let q57 := HB.a (Slot.I s)
   have q59 := fun (q55 : Tropic.Good q12 false false q13) => @Iff.mp (0 < q57) (¬Tropic.Good q12 true true q57) (Tropic.Op.ltNot q12 q56 q57) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q57 q13 rfl _ _)
     (@Tropic.Step.of_zero q12 q13 _ q55))
   let q61 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q23 q21) q22
   have q63 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q61 _ q22 (@Tropic.Mag.rootMark q12 q61))
   have q64 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q32 19 _ 23 rfl rfl) q63
   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q32 q61 _ (@Tropic.Mag.negUnit q12 q32 _ (@Tropic.Mag.ofPow q12 q32 q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) 2 rfl
     (Tropic.Step.cmp_z _ _ _ _ q46)))) _ q64
   let q66 := Scale.v q14.u
   have q67 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q21 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q68 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 17 q21 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 19 _ 23 rfl rfl) (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q12 q61)
   have q71 := fun (q69 : Tropic.Good q12 false false q16) => Tropic.Step.cmp_z _ _ _ _ q46 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q15 q16 1 rfl) q69)
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q32 _ (@Tropic.Lin.radd q12 q32 _ _ (@Tropic.spot_intro q12 q32 13 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q12 q32 14 q6 23 rfl rfl) _ _
     (@Tropic.spot_intro q12 q32 15 _ 23 rfl rfl) (@Tropic.Op.subRow q12 _ q6))) _ (@Tropic.Lin.radd q12 q32 _ _ (@Tropic.spot_intro q12 q32 16 _ 23 rfl rfl) q21 _ (Tropic.spot_intro q12 q32 17 q21 23 rfl rfl) _ _
     (@Tropic.spot_intro q12 q32 15 _ 23 rfl rfl) (@Tropic.Op.subRow q12 _ q21))
   have q82 := fun (q80 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 (HB.b (Slot.I s)) q6)) => Iff.mp (Tropic.Op.ltNot q12 q6 (HB.b (Slot.I s))) this (@Iff.mpr _ _ (@Tropic.Op.leSub q12 _ q6) (@Tropic.Step.sign_cover q12 _ q80))
   have q83 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q12 q32 13 _ 23 rfl rfl) (Classical.byContradiction q82)
   have q84 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q79) (Tropic.Pack.spot (Nat.pow 23 13)) q83
   have q86 := Tropic.spot_intro q12 q32 16 (Tropic.Op.sub q12 (HB.b (Slot.I s)) q21) 23 rfl rfl
   have q87 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (HB.b (Slot.I s)) q21)) (Tropic.Op.leSub q12 (HB.b (Slot.I s)) q21) b
   have q90 := fun (q78 : ¬Tropic.Promo q12 true q6 q21) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q32 17 q21 23 rfl rfl) q78 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 17))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q86 q87) :);
     (Tropic.Lin.finish q12 q32 true q6 true (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.spot_intro q12 q32 14 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot
        (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 16))))) (Tropic.Lin.plus _ _ _ _ _ q84 _ q88) 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q56 q6) (@Cell.pitch_pos qi1 q2 p c s)) :)
   have q91 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90)
   have q94 := fun (q92 : Tropic.Good q12 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q12 true true q6) (Tropic.Op.ltNot q12 q56 q6) (@Cell.pitch_pos qi1 q2 p c s) (Tropic.Step.of_zero q12 q6 true q92)
   have q95 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 14 q6 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 17 q21 23 rfl rfl) q91 q94 (Tropic.Mag.twoMark q12 q61)
   have q100 := @Iff.mp _ (¬Tropic.Cmp q12 q21 q22 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q101 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl)
   have q102 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q32 21 _ 23 rfl rfl) (@Tropic.Mag.rightMark q12 q61 _ q22 (@Tropic.Mag.rootMark q12 q61))
   have q103 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q22 q20) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q104 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 20 q22 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 21 _ 23 rfl rfl) (Tropic.Step.cost_lb q12 q22) (Tropic.Step.cmp_z _ _ _ _ q103) (Tropic.Mag.twoMark q12 q61)
   have q105 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q101) _ (Tropic.Mag.plus _ _ _ _ q102 _ q104)
   have q106 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 20 q22 23 rfl rfl) q100 q47 _ q105 (@Tropic.checked q12 q32 _ 23 rfl rfl)
   have q107 := @Iff.mp _ (¬Tropic.Cmp q12 q22 q23 q20) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q108 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q61 _ q22 (@Tropic.Mag.rootMark q12 q61))
   have q109 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q32 23 _ 23 rfl rfl) q108
   have q110 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q23 q20) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
   have q111 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 22 q23 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 23 _ 23 rfl rfl) (Tropic.Step.cost_lb q12 q23) (Tropic.Step.cmp_z _ _ _ _ q110) (Tropic.Mag.twoMark q12 q61)
   have q112 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q61 _ q101) _ (Tropic.Mag.plus _ _ _ _ q109 _ q111)
   have q113 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 22 q23 23 rfl rfl) q107 q47 _ q112 (@Tropic.checked q12 q32 _ 23 rfl rfl)
   have q128 := Tropic.Mag.strong _ _ q40 _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger q2))) q47
   have q140 := Tropic.spot_intro q12 q32 28 (Slot.t s) 23 rfl rfl
   have q141 := Tropic.spot_intro q12 q32 29 (HPrime.log p) 23 rfl rfl
   have q144 := fun (q142 : Tropic.Good q12 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s)) (Tropic.Op.ltNot q12 q56 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q12 (Slot.t s) true q142)
   have q146 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q20 2) (Tropic.Op.oneRow q12)
   have q147 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q32 35 (1 / 2) 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 36 q31 23 rfl rfl) _ _ q146
   have q148 := Tropic.Lin.rzPlus _ _ _ q147 _ (@Tropic.Lin.radd q12 q32 _ _ (@Tropic.spot_intro q12 q32 37 _ 23 rfl rfl) _ _ q141 _ _ (Tropic.spot_intro q12 q32 35 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q12 _ _))
   have q149 := Tropic.spot_intro q12 q32 37 (Tropic.Op.sub q12 (1 / 2) (HPrime.log p)) 23 rfl rfl
   have q150 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q12 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q153 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
   have q155 := fun (q145 : ¬Tropic.Promo q12 true q31 (HPrime.log p)) => have q151 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q141 q145) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 37))) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q149 q150) :); have q152 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q31 _ q148) _ q151 :);
     (Tropic.Lin.finish q12 q32 true q31 true (Tropic.Pack.spot (Nat.pow 23 36)) (Tropic.spot_intro q12 q32 36 q31 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 35)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 36)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 37)) (Tropic.Pack.spot (Nat.pow 23 29))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 35))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 37))))) q152 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q153) :)
   have q156 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155)
   have q159 := fun (q157 : Tropic.Good q12 false false q31) => Tropic.Op.scalePos _ _ _ _ q153 (Tropic.Step.of_zero _ _ true q157)
   have q160 := Tropic.Step.prod_nz q12 (Slot.t s) (HPrime.log p) q18 rfl q144 (Tropic.Step.cmp_link _ q39 _ _ q156 q159)
   have q161 := Tropic.Mag.ofMul _ _ _ _ q140 _ _ q141 _ _ (Tropic.spot_intro q12 q32 10 q18 23 rfl rfl) rfl q160
   let q162 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q30 q66) q29) q28
   have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q32 _ _ q101) _ (Tropic.Mag.ofUnit _ _ q162 _ q161)
   have q164 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q162 _ q29 (@Tropic.Mag.leftMark q12 q162 _ q28 (@Tropic.Mag.rootMark q12 q162)))
   have q165 := Tropic.Mag.weak _ _ _ _ _ _ q141 _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q14 p) hp) (Tropic.Step.cmp_link _ q39 _ _ q156 q159) q164
   have q166 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q32 30 _ 23 rfl rfl) (@Tropic.Mag.rightMark q12 q162 _ q28 (@Tropic.Mag.rootMark q12 q162))
   have q167 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q32 q162 _ (@Tropic.Mag.negUnit q12 q32 _ (@Tropic.Mag.ofPow q12 q32 q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) 2 rfl
     (Tropic.Step.cmp_z _ _ _ _ q46)))) _ (Tropic.Mag.plus _ _ _ _ q165 _ q166)
   have q168 := And.right (@Tropic.Op.impApp _ _ (@gaps_mid q26 q27) (@And.left _ _ (@gaps_bigger q2)))
   have q169 := @Iff.mp _ (¬Tropic.Cmp q12 q29 q28 q20) (@Iff.refl _) q168
   have q170 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 27 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 30 _ 23 rfl rfl) (Tropic.Step.cost_lb q12 q28) (Tropic.Step.cmp_z _ _ _ _ q169) (Tropic.Mag.twoMark q12 q162)
   have q171 := Tropic.Mag.strong _ _ q162 _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger q2))) q47
   have q176 := Tropic.spot_intro q12 q32 26 (Tropic.Op.sub q12 (Slot.t s) q28) 23 rfl rfl
   have q177 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (Slot.t s) q28)) (Tropic.Op.leSub q12 (Slot.t s) q28) t
   have q178 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q176 q177
   have q182 := fun (q174 : ¬Tropic.Promo q12 true (Slot.t s) q28) => have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q32 27 q28 23 rfl rfl) q174 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 27))) q175 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))) q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q32 _ _ _ (@Tropic.Lin.radd q12 q32 _ _
     (@Tropic.spot_intro q12 q32 26 _ 23 rfl rfl) q28 _ (Tropic.spot_intro q12 q32 27 q28 23 rfl rfl) _ _ q140 (@Tropic.Op.subRow q12 _ q28))) _ q179 :);
     (Tropic.Lin.finish q12 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 28)) q140 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.Pack.spot (Nat.pow 23 27))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 23 28)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))) q180 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q12 q56 (Slot.t s)) (Slot.t_pos s)) :)
   have q183 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q182)
   have q184 := Tropic.Mag.weak _ _ _ q39 _ _ q140 _ _ (Tropic.spot_intro q12 q32 27 q28 23 rfl rfl) q183 q144 (Tropic.Mag.twoMark q12 q162)
   have q189 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q32 32 _ 23 rfl rfl) (@Tropic.Mag.rightMark q12 q162 _ q29 (@Tropic.Mag.leftMark q12 q162 _ q28 (@Tropic.Mag.rootMark q12 q162)))
   have q190 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q29 q20) (@Iff.refl _) (@And.left _ _ (@gaps_basic q2))
   have q191 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 31 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 32 _ 23 rfl rfl) (Tropic.Step.cost_lb q12 q29) (Tropic.Step.cmp_z _ _ _ _ q190) (Tropic.Mag.twoMark q12 q162)
   have q192 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q162 _ q101) _ (Tropic.Mag.plus _ _ _ _ q189 _ q191)
   have q193 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 31 q29 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_basic q2))) q47 _ q192
     (@Tropic.checked q12 q32 _ 23 rfl rfl)
   have q194 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q162 _ q29 (@Tropic.Mag.leftMark q12 q162 _ q28 (@Tropic.Mag.rootMark q12 q162)))
   have q195 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q32 34 _ 23 rfl rfl) q194
   have q196 := @Iff.mp _ (¬Tropic.Cmp q12 q29 q30 q20) (@Iff.refl _) (@And.left _ _ (@gaps_bigger q2))
   have q197 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q12 q32 33 q30 23 rfl rfl) _ _ (@Tropic.spot_intro q12 q32 34 _ 23 rfl rfl) (Tropic.Step.cost_lb q12 q30) (Tropic.Step.cmp_z _ _ _ _ q196) (Tropic.Mag.twoMark q12 q162)
   have q198 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q162 _ q101) _ (Tropic.Mag.plus _ _ _ _ q195 _ q197)
   have q199 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 33 q30 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_bigger q2))) q47 _ q198
     (@Tropic.checked q12 q32 _ 23 rfl rfl)
   have q201 := And.left (@Tropic.Op.impApp _ _ (@gaps_mid q26 q27) (@And.left _ _ (@gaps_bigger q2)))
   have q202 := @Iff.mp _ (¬Tropic.Cmp q12 q28 q30 q20) (@Iff.refl _) q201
   have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 33 q30 23 rfl rfl) q202 q47 _ q198 (@Tropic.checked q12 q32 _ 23 rfl rfl)
   have q209 := @Iff.mp _ (Tropic.Good q12 true true q17) (Tropic.Op.leSub q12 q13 q16) qi2
   have q210 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q209
   have q211 := Tropic.spot_intro q12 q32 11 (Tropic.Op.sub q12 q16 (hintCast q9 * HPrime.log p / hnatCast q14.n)) 23 rfl rfl
   have q212 := @Iff.mp (wideMaster q2 ≤ fare q2 p q9) (Tropic.Good q12 true true (Tropic.Op.sub q12 q16 (hintCast q9 * HPrime.log p / hnatCast q14.n))) (@Tropic.Op.leSub q12 q16 _) l
   have q213 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q211 q212) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q210
   have q217 := fun (q215 : Tropic.Good q12 true true q13) => @Iff.mp (0 < q57) (¬Tropic.Good q12 true true q57) (Tropic.Op.ltNot q12 q56 q57) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q57 q13 rfl _ _) q215)
   have q221 := Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q12 q32 _ (@Tropic.Mag.ofPow q12 q32 q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) 2 rfl
     (Tropic.Step.cmp_z _ _ _ _ q46)))
   have q222 := Tropic.Mag.ofUnit _ _ q40 _ q101
   have q232 := fun (q230 : Tropic.Good q12 true true q16) => Tropic.Step.cmp_z _ _ _ _ q46 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q12 q15 q16 1 rfl) (@Tropic.Step.sign_zero q12 q16 (@Tropic.Step.pow_even q12 q15 q16 1 rfl) q230))
   have q278 := fun (q276 : ¬Tropic.Good q12 true false q13) => @Iff.mp (0 < q57) (¬Tropic.Good q12 true true q57) (Tropic.Op.ltNot q12 q56 q57) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q57 q13 rfl _ _)
     (@Tropic.Step.sign_cover q12 q13 q276))
   have q279 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) (Classical.byContradiction q278)
   have q280 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (@Tropic.Lin.ofGood q12 q32 _ q17 _ _ _ q211 q212) (Tropic.Pack.spot (Nat.pow 23 12)) q279
   have q290 := @Iff.mp _ (¬Tropic.Cmp q12 q40 q20 q19) (@Iff.refl _) (ask_approx _ hp s)
   have q291 := Tropic.checked q12 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl
   have q293 := fun (q1 : ¬q8 ≤ fare q2 p q9) => have q135 := (fun (q133 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q8 (hintCast q9 * HPrime.log p / hnatCast q14.n))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q8 _)
     (@Tropic.Step.sign_cover q12 _ q133)) :); have q136 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q12 q32 8 _ 23 rfl rfl) (Classical.byContradiction q135) :); have q226 := (fun (q50 : Tropic.Cmp q12 q39 q16 q13) =>
     have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) q50 q71 (Tropic.Mag.twoMark q12 q61) :); have q131 := (fun (q52 : Tropic.Cmp q12 q39 q13 q7) =>
     have q60 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 14 q6 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q52 q59) :);
     have q62 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q32 _ _ (@Tropic.Mag.ofOne q12 q32 _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q61 _ q60) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) q52 q59 (Tropic.Mag.twoMark q12 q61) :); have q76 := (fun (q74 : Tropic.Good q12 false false q5) => Tropic.Step.cmp_link _ _ _ _ q52 q59
     (Tropic.Step.prod_left q12 q5 q6 q7 rfl q74) :); have q115 := (fun (q54 : Tropic.Cmp q12 q39 q5 q15) => have q77 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) _ _
     (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q54 q76 (Tropic.Mag.twoMark q12 q61) :); have q96 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q77 _ q95) :); have q97 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q68 _ q72) _ q96 :); have q98 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q62 _ q65) _ q97 :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _
     (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q46 q47 _ q98 (@Tropic.checked q12 q32 _ 23 rfl rfl) :); have q114 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q99 q106) q113 :); (Tropic.Mag.finish _ _ q114 :) :);
     have q116 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q115 :); have q117 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q116 2 :); have q124 := (fun
     (q121 : Tropic.Good q12 true true q5) => have q122 := (Tropic.Step.sign_zero q12 q5 (@Cell.height_nonneg qi1 q2 p c _) q121 :); (Tropic.Step.cmp_link _ _ _ _ q52 q59 (Tropic.Step.prod_left q12 q5 q6 q7 rfl q122) :) :);
     have q126 := (fun (q53 : ¬Tropic.Promo q12 true q5 q25) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) q53 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ q117 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 25))) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q44) _ q119 :); (Tropic.Lin.finish q12 q32 true q5 true (Tropic.Pack.spot (Nat.pow 23 18))
     (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) q120 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) q124 :) :); have q127 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q126) :); have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q12 q32 q40 _ (@Tropic.Mag.strong q12 q32 q40 q39 q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q5 _
     (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) q115 (Tropic.Step.cmp_z _ _ _ _ q46)) _ (@Tropic.Mag.weak q12 q32 q40 q39 q5 _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) q25 _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) q127 q76
     (@Tropic.Mag.twoMark q12 q40))) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) q41 (Tropic.Step.cmp_link _ q39 _ _ q127 q76) _ q129
     (@Tropic.checked q12 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :); have q132 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) q131 :); have q137 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q132 (Tropic.Pack.spot (Nat.pow 23 8)) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q32 _ q13 _ q37) _ q137 :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) q50 q71 (Tropic.Mag.twoMark q12 q162) :); have q205 := (fun (q139 : Tropic.Cmp q12 q39 q13 q18) => have q173 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 10 q18 23 rfl rfl) q139 q59 (Tropic.Mag.twoMark q12 q162) :); have q185 := (Tropic.Mag.plus _ _ _ _ q172 _ (Tropic.Mag.plus _ _ _ _ q173 _ q184) :);
     have q186 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q171) _ q185 :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q167) _ q186 :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger q2))) q47 _ q187 (@Tropic.checked q12 q32 _ 23 rfl rfl) :);
     have q200 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q193) q199 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q200 q203) :) :); have q206 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q32 10 q18 23 rfl rfl) q205 :); have q219 := (fun (q51 : ¬Tropic.Promo q12 true q13 q19) => have q207 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) q51 :);
     have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q207 :); have q214 := (Tropic.Lin.plus _ _ _ _ _ q138 _
     (Tropic.Lin.plus _ _ _ _ _ q208 _ q213) :); (Tropic.Lin.finish q12 q32 true q13 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
     (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))) q214 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) q217 :) :); have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219) :);
     have q223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q32 q40 _ (@Tropic.Mag.strong q12 q32 q40 q23 q20 _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q46 q47) 2) _
     (@Tropic.Mag.plus q12 q32 q40 _ (@Tropic.Mag.weak q12 q32 q40 q39 q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) q13 _ (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) q50 q71 (@Tropic.Mag.twoMark q12 q40)) _
     (@Tropic.Mag.weak q12 q32 q40 q39 q13 _ (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) q19 _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) q220 q59 (@Tropic.Mag.twoMark q12 q40))) :); have q224 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q222 _ q221) _ q223 :); have q225 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@ask_approx q2 p hp s)) (Tropic.Step.cmp_link _ q39 _ _ q220 q59) _ q224 (@Tropic.checked q12 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q225 :) :); have q227 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q12 q32 12 q13 23 rfl rfl) q226 :); have q234 := (fun (q48 : ¬Tropic.Cmp q12 q39 q16 q17) => have q228 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q48 :);
     have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) q227 (Tropic.Pack.spot (Nat.pow 23 4)) q228 :); (Tropic.Lin.finish q12 q32 true q16 true (Tropic.Pack.spot (Nat.pow 23 3))
     (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))) (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q229) 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) q232 :) :);
     have q235 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q234) q71 :); have q262 := (fun (q38 : Tropic.Cmp q12 q39 q17 q7) => have q236 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) _ _
     (Tropic.spot_intro q12 q32 14 q6 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q38 q235) :); have q237 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q32 _ _
     (@Tropic.Mag.ofOne q12 q32 _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q61 _ q236) :); have q240 := (fun (q238 : Tropic.Good q12 false false q5) => Tropic.Step.cmp_link _ _ _ _ q38 q235
     (Tropic.Step.prod_left q12 q5 q6 q7 rfl q238) :); have q247 := (fun (q45 : Tropic.Cmp q12 q39 q5 q15) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) _ _
     (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q45 q240 (Tropic.Mag.twoMark q12 q61) :); have q242 := (Tropic.Mag.plus _ _ _ _ q241 _ (@Tropic.Mag.plus q12 q32 q61 _ q95 _ (@Tropic.Mag.weak q12 q32 q61 q39 q17 _
     (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q7 _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) q38 q235 (Tropic.Mag.twoMark q12 q61))) :); have q243 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q32 q61 _ q68 _
     (@Tropic.Mag.weak q12 q32 q61 q39 q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) (Classical.byContradiction q234) q71 (Tropic.Mag.twoMark q12 q61))) _ q242 :);
     have q244 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q237 _ q65) _ q243 :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q47 _ q244 (@Tropic.checked q12 q32 _ 23 rfl rfl) :); have q246 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q245 q106) q113 :); (Tropic.Mag.finish _ _ q246 :) :);
     have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q247 :); have q249 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q248 2 :); have q256 := (fun
     (q253 : Tropic.Good q12 true true q5) => have q254 := (Tropic.Step.sign_zero q12 q5 (@Cell.height_nonneg qi1 q2 p c _) q253 :); (Tropic.Step.cmp_link _ _ _ _ q38 q235 (Tropic.Step.prod_left q12 q5 q6 q7 rfl q254) :) :);
     have q258 := (fun (q42 : ¬Tropic.Promo q12 true q5 q25) => have q250 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) q42 :); have q251 := (Tropic.Lin.plus _ _ _ _ _ q249 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 25))) q250 :); have q252 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q44) _ q251 :); (Tropic.Lin.finish q12 q32 true q5 true (Tropic.Pack.spot (Nat.pow 23 18))
     (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 24)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 23 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) q252 0 (@Tropic.checked q12 q32 _ 23 rfl rfl) q256 :) :); have q259 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q258) :); have q260 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.plus q12 q32 q40 _ (@Tropic.Mag.strong q12 q32 q40 q39 q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q5 _
     (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) q247 (Tropic.Step.cmp_z _ _ _ _ q46)) _ (@Tropic.Mag.weak q12 q32 q40 q39 q5 _ (Tropic.spot_intro q12 q32 18 q5 23 rfl rfl) q25 _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) q259 q240
     (@Tropic.Mag.twoMark q12 q40))) :); have q261 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 25 q25 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) q41 (Tropic.Step.cmp_link _ q39 _ _ q259 q240) _ q260
     (@Tropic.checked q12 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q261 :) :); have q263 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q32 6 q7 23 rfl rfl) q262 :); have q264 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q263 (Tropic.Pack.spot (Nat.pow 23 8)) (@Tropic.Lin.ofGood q12 q32 _ q17 _ _ _ (@Tropic.spot_intro q12 q32 8 _ 23 rfl rfl) (Classical.byContradiction q135)) :);
     have q265 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q37) _ q264 :); have q272 := (fun (q266 : Tropic.Cmp q12 q39 q17 q18) => have q267 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q170 _ q171) _
     (@Tropic.Mag.plus q12 q32 q162 _ (@Tropic.Mag.weak q12 q32 q162 q39 q16 _ (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) (Classical.byContradiction q234) q71
     (Tropic.Mag.twoMark q12 q162)) _ (@Tropic.Mag.plus q12 q32 q162 _ q184 _ (@Tropic.Mag.weak q12 q32 q162 q39 q17 _ (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q18 _ (Tropic.spot_intro q12 q32 10 q18 23 rfl rfl) q266 q235
     (Tropic.Mag.twoMark q12 q162)))) :); have q268 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q167) _ q267 :); have q269 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) _ _
     (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger q2))) q47 _ q268 (@Tropic.checked q12 q32 _ 23 rfl rfl) :); have q270 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q269 q193) q199 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q270 q203) :) :); have q273 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q32 10 q18 23 rfl rfl) q272 :);
     have q284 := (fun (q282 : Tropic.Good q12 true false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q234) q71 (Tropic.Step.sign_zero _ _ q282 q209) :); have q286 := (fun (q10 : ¬Tropic.Promo q12 true q17 q19) =>
     have q274 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) q10 :); have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q273 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 23 0))) q274 :); have q281 := (Tropic.Lin.plus _ _ _ _ _ q265 _ (Tropic.Lin.plus _ _ _ _ _ q275 _ q280) :); (Tropic.Lin.finish q12 q32 true q17 false (Tropic.Pack.spot (Nat.pow 23 4))
     (@Tropic.spot_intro q12 _ 4 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 12))))) q281 0
     (@Tropic.checked q12 q32 _ 23 rfl rfl) q284 :) :); have q287 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q286) :); have q288 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q32 q40 _
     (@Tropic.Mag.strong q12 q32 q40 q23 q20 _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) q15 _ (Tropic.spot_intro q12 q32 2 q15 23 rfl rfl) q46 q47) 2) _ (@Tropic.Mag.plus q12 q32 q40 _ (@Tropic.Mag.weak q12 q32 q40 q39 q16 _
     (Tropic.spot_intro q12 q32 3 q16 23 rfl rfl) q17 _ (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) (Classical.byContradiction q234) q71 (@Tropic.Mag.twoMark q12 q40)) _ (@Tropic.Mag.weak q12 q32 q40 q39 q17 _
     (Tropic.spot_intro q12 q32 4 q17 23 rfl rfl) q19 _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) q287 q235 (@Tropic.Mag.twoMark q12 q40))) :); have q289 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q222 _ q221) _ q288 :);
     have q292 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q32 0 q19 23 rfl rfl) _ _ (Tropic.spot_intro q12 q32 1 q20 23 rfl rfl) q290 (Tropic.Step.cmp_link _ q39 _ _ q287 q235) _ q289 q291 :); (Tropic.Mag.finish _ _ q292 :)
   exact Classical.byContradiction q293)

lemma aux (e : x = s.t * p.log) (ny : 0 ≤ y) (nh : 0 ≤ h)
    (mh : h ≤ z.bar) (l : z.G.res (y + h*s.b) < z.G.res x) (ly : y ≤ x) :
    z.onMiddle p (z.ev s x).ker ≤ z.levelArc s p x y (z.G.res h) := by
  have md : z.d.Mod z.loft := by
    unfold d loft; rw [z.space]; simp only [Bool.cond_true]; (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _
                                                              let q2 := z.toParams
                                                              let q3 := bigger q2
                                                              let q4 := basic q2
                                                              let q5 := Scale.v (Scale.mid q4 q3)
                                                              have q6 := And.left (@Tropic.Op.impApp _ _ (@gaps_mid q4 q3) (@And.left _ _ (@gaps_bigger q2)))
                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                              let q9 := Tropic.Step.one q8
                                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q8 q5 (Scale.v q3) q9) (@Iff.refl _) q6
                                                              let q11 := Tropic.Step.two q8
                                                              let q12 := q2.toSettings
                                                              have q13 := @Iff.mp _ (¬Tropic.Cmp q8 q11 (Scale.v q12.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                              have q14 := Tropic.Step.cmp_link q8 (Scale.v q12.sharp) (Scale.v q12.G) q9 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                              have q15 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q4) (Scale.v q3) q9) (@Iff.refl _) (@And.left _ _ (@gaps_bigger q2))
                                                              have q16 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Scale.v q3) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                (Scale.v q3)) (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Step.cost q8 q5)) }) 1 (Scale.v q3) 7 rfl rfl
                                                              have q17 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Scale.v q3) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                (Scale.v q3)) (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Step.cost q8 q5)) }) 2 (Tropic.Step.cost q8 (Scale.v q3)) 7 rfl rfl
                                                              have q18 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 q5 (Scale.v q3))
                                                              have q19 := Tropic.Mag.weak _ _ _ q11 _ _ q16 _ _ q17 (Tropic.Step.cost_lb q8 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q15) q18
                                                              have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ _ _ (@Tropic.spot_intro q8 _ 2 _ 7 rfl rfl) (@Tropic.Mag.rightMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q19
                                                              have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 7 rfl rfl))) _ q20
                                                              have q22 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q10 q14 _ q21 (@Tropic.checked q8 _ _ 7 rfl rfl)
                                                              have q23 := And.right (@Tropic.Op.impApp _ _ (@gaps_mid q4 q3) (@And.left _ _ (@gaps_bigger q2)))
                                                              have q24 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q4) q5 q9) (@Iff.refl _) q23
                                                              have q25 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Scale.v q3) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                (Scale.v q3)) (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Step.cost q8 q5)) }) 3 q5 7 rfl rfl
                                                              have q26 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Scale.v q3) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8
                                                                (Scale.v q3)) (Tropic.fork q8 3 (fun h => q5) fun h => Tropic.Step.cost q8 q5)) }) 4 (Tropic.Step.cost q8 q5) 7 rfl rfl
                                                              have q27 := Tropic.Mag.weak _ _ _ q11 _ _ q25 _ _ q26 (Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q24) q18
                                                              have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 _ _ q5 _ (@Tropic.spot_intro q8 _ 4 _ 7 rfl rfl) (@Tropic.Mag.leftMark q8 _ q5 _ (@Tropic.Mag.rootMark q8 _))) _ q27
                                                              have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 7 rfl rfl))) _ q28
                                                              have q32 := fun (q1 : ¬Scale.Mod q3 q5) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 0 q9 7 rfl rfl) _ _
                                                                (@Tropic.spot_intro q8 _ 3 q5 7 rfl rfl) q1 q14 _ q29 (@Tropic.checked q8 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q30) :)
                                                              exact Classical.byContradiction q32)
  have hx : z.Width x := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             let q2 := z.toParams
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.two q5
                             let q7 := Slot.t s * HPrime.log p
                             let q9 := d q2
                             let q10 := Scale.v q9
                             let q11 := Tropic.Step.one q5
                             have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q15 := Tropic.Op.inv q5 2
                             let q16 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 x q7) (Tropic.fork q5 1 (fun h => q7) fun h => x)) (Tropic.fork q5 3 (fun h =>
                                                                q11) (Tropic.fork q5 4 (fun h => Slot.t s) fun h => HPrime.log p))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => loft q2) (Tropic.fork q5 7 (fun h => q10) fun h =>
                               Tropic.Step.cost q5 q10)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => 1 / 2) fun h => q15) (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) fun h => Tropic.Op.sub q5 (Slot.t s)
                               (loft q2)))) }
                             have q17 := Tropic.spot_intro q5 q16 0 (Tropic.Op.sub q5 x q7) 15 rfl rfl
                             have q18 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 x 15 rfl rfl) (Tropic.Op.subRow q5 x q7)
                             have q19 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q18)
                             have q21 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 x q7) e)
                             have q25 := Tropic.Op.ltNot q5 (Tropic.Step.zero q5) (Slot.t s)
                             have q27 := fun (q24 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q25 (Slot.t_pos s) (Tropic.Step.of_zero q5 (Slot.t s) true q24)
                             have q29 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q11 2) (Tropic.Op.oneRow q5)
                             have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q16 9 (1 / 2) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 10 q15 15 rfl rfl) _ _ q29
                             have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 11 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 5 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 9
                               (1 / 2) 15 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                             have q32 := Tropic.spot_intro q5 q16 5 (HPrime.log p) 15 rfl rfl
                             have q33 := Tropic.spot_intro q5 q16 11 (Tropic.Op.sub q5 (1 / 2) (HPrime.log p)) 15 rfl rfl
                             have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q5 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                             have q37 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                             have q39 := fun (q28 : ¬Tropic.Promo q5 true q15 (HPrime.log p)) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q28)
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q33 q34) :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q31) _ q35 :);
                               (Tropic.Lin.finish q5 q16 true q15 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q5 q16 10 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                  (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot
                                  (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) q36 0
                                  (@Tropic.checked q5 q16 _ 15 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q37) :)
                             have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                             have q43 := fun (q41 : Tropic.Good q5 false false q15) => Tropic.Op.scalePos _ _ _ _ q37 (Tropic.Step.of_zero _ _ true q41)
                             have q46 := fun (q44 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) q25 (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q44)
                             have q49 := fun (q47 : ¬Tropic.Good q5 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39) (Tropic.Step.sign_cover _ _ q47)
                             have q50 := Tropic.Step.prod_sign q5 (Slot.t s) (HPrime.log p) q7 rfl false false (Classical.byContradiction q46) (Classical.byContradiction q49)
                             have q52 := fun (q23 : Tropic.Good q5 true true q7) => Tropic.Step.prod_nz q5 (Slot.t s) (HPrime.log p) q7 rfl q27 (Tropic.Step.cmp_link _ q6 _ _ q40 q43) (Tropic.Step.sign_zero _ _ q50 q23)
                             have q54 := fun (q13 : ¬Tropic.Promo q5 true q7 x) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 x 15 rfl rfl) q13 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 15 2))) q20 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q17 q21) :);
                               (Tropic.Lin.finish q5 q16 true q7 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro q5 _ 1 q7 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot
                                  (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q5 q16 _ 15 rfl rfl) q52 :)
                             have q56 := fun (q12 : ¬Tropic.Good q5 true false x) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q54) (Tropic.Step.sign_cover _ _ q12)
                             let q59 := q2.toSettings
                             have q60 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q59.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q61 := Tropic.Step.cmp_link q5 (Scale.v q59.sharp) (Scale.v q59.G) q11 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q60)
                             have q62 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q16 3 q11 15 rfl rfl)
                             have q63 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 q10 (Scale.v q59.u)) _ (Tropic.Mag.negUnit _ _ _ q62)
                             have q66 := Tropic.spot_intro q5 q16 12 (Tropic.Op.sub q5 (Slot.t s) (loft q2)) 15 rfl rfl
                             have q67 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Slot.t s) (loft q2))) (@Tropic.Op.leSub q5 _ _) (@And.left _ _ hs)
                             have q71 := fun (q64 : ¬Tropic.Promo q5 true (Slot.t s) (loft q2)) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q16 6 _ 15 rfl rfl) q64 :); have q68 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q66 q67) :); have q69 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q5 q16 _ _ _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 12 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 (Slot.t s) 15 rfl rfl)
                               (@Tropic.Op.subRow q5 _ _))) _ q68 :); (Tropic.Lin.finish q5 q16 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q16 4 (Slot.t s) 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))))) q69 0 (@Tropic.checked q5 q16 _ 15 rfl rfl)
                                                                         (@Iff.mp _ _ q25 (Slot.t_pos s)) :)
                             have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
                             have q73 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q10 (Scale.v q59.u))
                             have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 6 (loft q2) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q11 15 rfl rfl) md (Tropic.Step.cmp_link _ q6 _ _ q72 q27)
                               (Tropic.Mag.leftMark _ _ _ _ q73)
                             have q75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (@Tropic.Mag.ofMul q5 q16 _ _ (@Tropic.spot_intro q5 q16 4 _ 15 rfl rfl) _ _ q32 q7 _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) rfl
                               (@Tropic.Step.prod_nz q5 _ _ q7 rfl q27 (Tropic.Step.cmp_link _ q6 _ _ q40 q43)))) _ q74
                             have q76 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q10 (Scale.v q59.u))
                             have q77 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 4 (Slot.t s) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 6 (loft q2) 15 rfl rfl) q72 q27 q76
                             have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54)
                             have q79 := Tropic.Step.prod_nz q5 (Slot.t s) (HPrime.log p) q7 rfl q27 (Tropic.Step.cmp_link _ q6 _ _ q40 q43)
                             have q83 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
                             have q85 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q59.u) q10 q11) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                             have q86 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q16 7 q10 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q85) q76
                             have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q10 _ (@Tropic.spot_intro q5 q16 8 _ 15 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q73)) _ q86
                             have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ q62) _ q87
                             have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 7 q10 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q61 _ q88
                               (@Tropic.checked q5 q16 _ 15 rfl rfl)
                             have q93 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 x q7) e)
                             have q96 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q54)
                             have q97 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 15 2))) 1))) 15 rfl rfl
                             have q99 := fun (q1 : ¬Width q2 x) => have q58 := (fun (q8 : Tropic.Cmp q5 q10 x q11) => have q57 := (@And.intro (0 ≤ x) (Scale.Mod q9 x) (Classical.byContradiction q56) q8 :); (q1 q57 :) :); have q91 := (fun
                               (q3 : Tropic.Cmp q5 q6 x q7) => have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q16 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) q3
                               (Tropic.Step.cmp_link _ q6 _ _ q78 q79) q76 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q16 _ _ _ _ q32 q11 _ (Tropic.spot_intro q5 q16 3 q11 15 rfl rfl) (@Tropic.Op.impApp _ _
                               (@Settings.on_p q59 p) hp) (Tropic.Step.cmp_link _ q6 _ _ q40 q43) (@Tropic.Mag.rightMark q5 _ q10 _ q73)) _ (Tropic.Mag.plus _ _ _ _ q77 _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _
                               (Tropic.Mag.plus _ _ _ _ q63 _ q75) _ q81 :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q16 2 x 15 rfl rfl) q58 q61 _ q82 q83 :);
                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q89) :) :); have q92 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 1 q7 15 rfl rfl) q91 :); have q94 := (Tropic.Lin.plus _ _ _ _
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q17 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ _
                               (Tropic.Lin.ofZero _ _ true x _ q18) _ q94 :); (Tropic.Lin.finish q5 q16 true x true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q16 2 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q95 0 q97 q96 :)
                             exact Classical.byContradiction q99)
  have hy : z.Width y := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 _
                             let q2 := z.toParams
                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                             let q6 := Tropic.Step.one q5
                             let q8 := q2.toSettings
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q8.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q10 := Tropic.Step.cmp_link q5 (Scale.v q8.sharp) (Scale.v q8.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => y) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 y x) }) 2 x 7 rfl rfl
                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => y) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 y x) }) 3
                               (Tropic.Op.sub q5 y x) 7 rfl rfl
                             have q14 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 y x)) (Tropic.Op.leSub q5 y x) ly
                             have q23 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => y) (Tropic.fork q5 2 (fun h => x) fun h => Tropic.Op.sub q5 y x) }) 0 q6 7 rfl rfl
                             have q27 := fun (q1 : ¬Width q2 y) => have q7 := (fun (q3 : Tropic.Cmp q5 (Scale.v (d q2)) y q6) => q1 (@And.intro _ _ ny q3) :); have q19 := (fun (q17 : Tropic.Good q5 true true y) =>
                               Tropic.Step.cmp_z _ _ _ _ q7 (Tropic.Step.sign_zero q5 y ny q17) :); have q21 := (fun (q11 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) y x) => have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Lin.ofGood _ _ _ y _ _ _ q13 q14) :); have q16 := (Tropic.Lin.plus _ _ _ _ _
                               (@Tropic.Lin.ofZero q5 _ _ y _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) x _ (@Tropic.spot_intro q5 _ 2 x 7 rfl rfl) y _ (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl)
                               (@Tropic.Op.subRow q5 y x))) _ q15 :); (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => y) (Tropic.fork q5 2 (fun h => x) fun h =>
                               Tropic.Op.sub q5 y x) }) true y true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3))
                               (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 7 3))))) q16 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q19 :) :); have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (@Tropic.Step.cmp_z q5 _ y q6 q7) :);
                               have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q23 (And.right hx) q22 (Tropic.Mag.rootMark q5 (Scale.v (d q2))) :); have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.weak q5 _ _ _ y _
                               (@Tropic.spot_intro q5 _ 1 y 7 rfl rfl) x _ q12 (Classical.byContradiction q21) (@Tropic.Step.cmp_z q5 _ y q6 q7) (@Tropic.Mag.twoMark q5 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 y 7 rfl rfl) q7 q10 _ q25 (@Tropic.checked q5 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q26 :)
                             exact Classical.byContradiction q27)
  let j := z.step p y
  let d := z.pulse p h
  have beat : z.Beats d h := z.beats_pulse nh p
  have plays := z.plays_of_beats beat (by (set_option backward.isDefEq.respectTransparency false in
                                           rename_i qi1 _
                                           let q2 := z.toSettings
                                           let q3 := q2.G
                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                           let q6 := q2.bar
                                           let q7 := Tropic.Step.one q5
                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q6 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                           have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q6 q7 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                           have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 2 q6 7 rfl rfl
                                           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 0 q7 7 rfl rfl
                                           have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r)) (Scale.v q2.h))
                                           have q13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                           have q14 := Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q8) q13
                                           let q16 := Tropic.Step.two q5
                                           have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 7 (Tropic.Op.sub q5 h q6) 7 rfl rfl
                                           have q18 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 h q6)) (Tropic.Op.leSub q5 h q6) mh
                                           have q26 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 1 h 7 rfl rfl
                                           have q27 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r)) (Scale.v q2.h))
                                           have q29 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                              (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 7 1)))))) 7 rfl rfl
                                           have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q2.h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                           have q32 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 3 (Scale.v q2.h) 7 rfl rfl
                                           have q33 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 4 (Tropic.Step.cost q5 (Scale.v q2.h)) 7 rfl rfl
                                           have q34 := Tropic.Mag.weak _ _ _ q16 _ _ q32 _ _ q33 (Tropic.Step.cost_lb q5 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q31) q27
                                           have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q12)) _ q34
                                           have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q11)) _ q35
                                           have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q9 _ q36
                                             (@Tropic.checked q5 _ _ 7 rfl rfl)
                                           have q38 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.h) (Scale.v q3) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                           have q39 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 5 (Scale.v q3) 7 rfl rfl
                                           have q40 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h))
                                                                                 (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5
                                             (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) 6 (Tropic.Step.cost q5 (Scale.v q3)) 7 rfl rfl
                                           have q41 := Tropic.Mag.weak _ _ _ q16 _ _ q39 _ _ q40 (Tropic.Step.cost_lb q5 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q38) q27
                                           have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 6 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) _ q41
                                           have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q11)) _ q42
                                           have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ (@Tropic.spot_intro q5 _ 5 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q9 _ q43
                                             (@Tropic.checked q5 _ _ 7 rfl rfl)
                                           have q46 := fun (q1 : ¬Scale.Mod q3 h) => have q23 := (fun (q21 : Tropic.Good q5 true true h) => Tropic.Step.cmp_z q5 (Scale.v q3) h q7 q1 (Tropic.Step.sign_zero q5 h nh q21) :); have q25 := (fun
                                             (q15 : ¬Tropic.Cmp q5 q16 h q6) => have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q10 q15) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 7 7))) (Tropic.Lin.ofGood _ _ _ h _ _ _ q17 q18) :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ h _ (@Tropic.Lin.radd q5 _ _ _
                                             (@Tropic.spot_intro q5 _ 7 _ 7 rfl rfl) q6 _ q10 h _ (@Tropic.spot_intro q5 _ 1 h 7 rfl rfl) (@Tropic.Op.subRow q5 h q6))) _ q19 :); (Tropic.Lin.finish q5
                                             ({ base := 7, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h_1 => h) (Tropic.fork q5 2 (fun h => q6) fun h => Scale.v q2.h)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                             (fun h => Tropic.Step.cost q5 (Scale.v q2.h)) fun h => Scale.v q3) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 (Scale.v q3)) fun h_1 => Tropic.Op.sub q5 h q6)) }) true h true
                                             (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 h 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 7)) (Tropic.Pack.spot (Nat.pow 7 2)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 7))))) q20 0
                                             (@Tropic.checked q5 _ _ 7 rfl rfl) q23 :) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ q10 (Classical.byContradiction q25) (Tropic.Step.cmp_z q5 (Scale.v q3) h q7 q1) q27 :);
                                             have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q26 q1 q9 _ (Tropic.Mag.plus _ _ _ _ q14 _ q28) q29 :); have q45 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q37) q44 :);
                                             (Tropic.Mag.finish _ _ q45 :)
                                           exact Classical.byContradiction q46))
  have k := z.stock_grid (z.shadow hs hp) j d fun c t => by
    have le : c.height (d c) * c.pitch s ≤ c.height (d c) * s.b :=
      mul_le_mul_of_nonneg_left (z.pitch hs t).le (by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       have q2 := fun (q1 : ¬0 ≤ Cell.height c (ieval d c)) => q1 (@Cell.height_nonneg qi1 _ p c _)
                                                       exact Classical.byContradiction q2))
    have cost : z.fare p j =ₐ[z.G.v] y := z.step_approx hp ny
    have fee := (beat c).mul_right (show z.G.Mod s.b from by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _
                                                              let q2 := z.toParams
                                                              let q3 := q2.toSettings
                                                              have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                              let q6 := Scale.v q3.u
                                                              let q7 := Tropic.Step.one q5
                                                              have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q3.bar q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                                              have q9 := Tropic.Step.cmp_link q5 (Scale.v q3.r) q3.bar q7 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                              let q10 := slotCap q2
                                                              let q11 := floorWide q2
                                                              have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3.G) q10) q11) (Scale.v
                                                                (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h))
                                                              have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12)
                                                              have q14 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q13)
                                                              let q15 := HB.b (Slot.I s)
                                                              have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q17 := Tropic.Op.sub q5 q15 (2 * Slot.a s)
                                                              let q18 := Tropic.Op.sub q5 q15 (HB.a (Slot.I s))
                                                              let q19 : (Tropic.Basis q5) := { base := 21, env := Tropic.fork q5 8 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q15) (Tropic.fork q5 2 (fun h =>
                                                                                                 Tropic.Step.cost q5 q10) fun h => q10)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q17) fun h => q11) (Tropic.fork q5 6 (fun h =>
                                                                                                 Tropic.Step.cost q5 q11) (Tropic.fork q5 7 (fun h => Scale.v (Params.d q2)) fun h => Tropic.Step.cost q5 (Scale.v (Params.d q2))))))
                                                                                                 (Tropic.fork q5 12 (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => q3.bar) fun h => Scale.v q3.h) (Tropic.fork q5 11 (fun h =>
                                                                Tropic.Step.cost q5 (Scale.v q3.h)) fun h => Scale.v q3.G)) (Tropic.fork q5 14 (Tropic.fork q5 13 (fun h => Tropic.Step.cost q5 (Scale.v q3.G)) fun h => q18) (Tropic.fork q5 15
                                                                (fun h => HB.a (Slot.I s)) (Tropic.fork q5 16 (fun h => 2 * Slot.a s) fun h => Tropic.Op.sub q5 q15 q10)))) }
                                                              have q20 := Tropic.spot_intro q5 q19 2 (Tropic.Step.cost q5 q10) 21 rfl rfl
                                                              have q21 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q14)
                                                              have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 21 rfl rfl))) _ q21
                                                              have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q10 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                              let q24 := Tropic.Step.two q5
                                                              have q25 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Scale.v q3.G) q10) q11) (Scale.v
                                                                (Params.d q2))) (Scale.v q3.r)) (Scale.v q3.h))
                                                              have q26 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 3 q10 21 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q5 q10) (Tropic.Step.cmp_z _ _ _ _ q23) q25
                                                              have q28 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 14 q18 21 rfl rfl) _ _
                                                                (@Tropic.spot_intro q5 q19 15 _ 21 rfl rfl) q15 _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) (@Tropic.Op.subRow q5 q15 _))) 2
                                                              have q29 := Tropic.spot_intro q5 q19 16 (2 * Slot.a s) 21 rfl rfl
                                                              have q30 := Tropic.spot_intro q5 q19 15 (HB.a (Slot.I s)) 21 rfl rfl
                                                              have q31 := Tropic.Op.scaleMul q5 2 (HB.a (Slot.I s)) (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q5 2)
                                                              have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q29 _ _ q30 _ _ q31)
                                                              have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 4 q17 21 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) (Tropic.Op.subRow q5 q15 (2 * Slot.a s))
                                                              have q34 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                                              have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 17 _ 21 rfl rfl) q10 _
                                                                (Tropic.spot_intro q5 q19 3 q10 21 rfl rfl) q15 _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) (@Tropic.Op.subRow q5 q15 q10)) _ q28) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                                              have q40 := Tropic.spot_intro q5 q19 17 (Tropic.Op.sub q5 q15 q10) 21 rfl rfl
                                                              have q41 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q15 q10)) (Tropic.Op.leSub q5 q15 q10) (@And.right _ _ (@And.right _ _ hs))
                                                              have q42 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q15 (2 * Slot.a s)) (b_le s)
                                                              have q43 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q5 q19 4 q17 21 rfl rfl) q42
                                                              have q44 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q40 q41) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 4))) q43
                                                              have q47 := fun (q45 : Tropic.Good q5 true true q18) => Iff.mp (Tropic.Op.ltNot q5 (HB.a (Slot.I s)) q15) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q15 _) q45)
                                                              have q49 := fun (q36 : ¬Tropic.Promo q5 true q18 q10) => have q38 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 3 q10 21 rfl rfl) q36 :);
                                                                have q39 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q38 :);
                                                                (Tropic.Lin.finish q5 q19 true q18 true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q5 q19 14 q18 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                   (Nat.pow 21 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 15)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 16)) 1)
                                                                   (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot
                                                                   (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q44) 1
                                                                   (@Tropic.checked q5 q19 _ 21 rfl rfl) q47 :)
                                                              have q50 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q49)
                                                              have q54 := fun (q51 : Tropic.Good q5 false false q18) => have q52 := (@Iff.mpr _ (Tropic.Good q5 true true q18) (Tropic.Op.leSub q5 q15 (HB.a (Slot.I s)))
                                                                (Tropic.Step.of_zero _ _ true q51) :); (Iff.mp (Tropic.Op.ltNot q5 (HB.a (Slot.I s)) q15) (HB.lt (Slot.I s)) q52 :)
                                                              have q55 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 14 q18 21 rfl rfl) _ _ (Tropic.spot_intro q5 q19 3 q10 21 rfl rfl) q50 q54 q25
                                                              have q59 := @Iff.mp _ (¬Tropic.Cmp q5 q10 q11 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                              have q60 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q11 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                              have q61 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q19 5 q11 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 6 _ 21 rfl rfl) (Tropic.Step.cost_lb q5 q11)
                                                                (Tropic.Step.cmp_z _ _ _ _ q60) q25
                                                              have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q19 _ q11 _ (@Tropic.spot_intro q5 q19 6 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q11
                                                                (Tropic.Mag.leftMark _ _ _ _ q13))) _ q61
                                                              have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofOne q5 q19 _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl))) _ q62
                                                              have q64 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q19 5 q11 21 rfl rfl) q59 q9 _ q63
                                                                (@Tropic.checked q5 q19 _ 21 rfl rfl)
                                                              have q65 := @Iff.mp _ (¬Tropic.Cmp q5 q11 (Scale.v (Params.d q2)) q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                              have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofOne q5 q19 _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl))) _ (@Tropic.Mag.plus q5 q19 _ _
                                                                (@Tropic.Mag.marked q5 q19 _ _ _ (@Tropic.spot_intro q5 q19 8 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q13)) _ (@Tropic.Mag.weak q5 q19 _ q24 _ _
                                                                (@Tropic.spot_intro q5 q19 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 8 _ 21 rfl rfl) (@Tropic.Step.cost_lb q5 _) (@Tropic.Step.cmp_z q5 q11 _ q7 q65) q25))
                                                              have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 7 _ 21 rfl rfl) q65 q9 _ q66
                                                                (@Tropic.checked q5 q19 _ 21 rfl rfl)
                                                              have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 9 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                (@gaps_d q2))) q9 _ (@Tropic.Mag.weak q5 q19 _ _ _ _ (@Tropic.spot_intro q5 q19 9 _ 21 rfl rfl) q7 _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) (@And.right _ _
                                                                (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q12))) (@Tropic.checked q5 q19 _ 21 rfl rfl)
                                                              have q70 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.r) (Scale.v q3.h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                                              have q71 := Tropic.Mag.weak _ _ _ q24 _ _ (@Tropic.spot_intro q5 q19 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 11 _ 21 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                                                (Tropic.Step.cmp_z _ _ _ _ q70) q25
                                                              have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q19 _ _ _ (@Tropic.spot_intro q5 q19 11 _ 21 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q12)) _ q71
                                                              have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofOne q5 q19 _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl))) _ q72
                                                              have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 10 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                (@Settings.on_h q3))) q9 _ q73 (@Tropic.checked q5 q19 _ 21 rfl rfl)
                                                              have q76 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3.h) (Scale.v q3.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                              have q77 := Tropic.Mag.weak _ _ _ q24 _ _ (@Tropic.spot_intro q5 q19 12 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 13 _ 21 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                                                (Tropic.Step.cmp_z _ _ _ _ q76) q25
                                                              have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q19 _ _ _ (@Tropic.spot_intro q5 q19 13 _ 21 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ q10 q14)) _ q77
                                                              have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q19 _ _ (@Tropic.Mag.ofOne q5 q19 _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl))) _ q78
                                                              have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 12 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                (@Settings.on_h q3))) q9 _ q79 (@Tropic.checked q5 q19 _ 21 rfl rfl)
                                                              have q94 := fun (q92 : ¬Tropic.Good q5 true false q18) => Iff.mp (Tropic.Op.ltNot q5 (HB.a (Slot.I s)) q15) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q5 q15 (HB.a
                                                                (Slot.I s))) (@Tropic.Step.sign_cover q5 q18 q92))
                                                              have q95 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q5 q19 14 q18 21 rfl rfl) (Classical.byContradiction q94)
                                                              have q96 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q95 2
                                                              have q97 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (@Tropic.Lin.ofGood q5 q19 _ q17 _ _ _ q40 q41) _ q96
                                                              have q108 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))))) 21 rfl rfl
                                                              have q113 := fun (q1 : ¬Scale.Mod q3.G (Slot.b s)) => have q82 := (fun (q35 : Tropic.Cmp q5 q24 q15 q18) => have q56 := (Tropic.Mag.plus _ _ _ _
                                                                (@Tropic.Mag.weak q5 q19 _ q24 q15 _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) q18 _ (Tropic.spot_intro q5 q19 14 q18 21 rfl rfl) q35
                                                                (@Tropic.Step.cmp_z q5 _ q15 q7 q1) q25) _ q55 :); have q57 := (Tropic.Mag.plus _ _ _ _ q22 _ (Tropic.Mag.plus _ _ _ _ q26 _ q56) :);
                                                                have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) q1 q9 _ q57
                                                                (@Tropic.checked q5 q19 _ 21 rfl rfl) :); have q68 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q58 q64) q67 :); have q75 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q68 q69) q74 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q80) :) :); have q83 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                (Tropic.spot_intro q5 q19 14 q18 21 rfl rfl) q82 :); have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 14)) q83 2 :); have q89 := (fun
                                                                (q27 : ¬Tropic.Cmp q5 q24 q15 q17) => have q85 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q19 4 q17 21 rfl rfl) q27 :);
                                                                have q86 := (Tropic.Lin.plus _ _ _ _ _ q84 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _
                                                                (Tropic.Lin.ofZero _ _ false q15 _ q34) _ q86 :); (Tropic.Lin.finish q5 q19 false q15 false (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl)
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot
                                                                (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                (Nat.pow 21 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4))
                                                                (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 14)) 2)
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) q87 0 (@Tropic.checked q5 q19 _ 21 rfl rfl) (@Tropic.Step.cmp_z q5 _ q15 q7 q1) :) :);
                                                                have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) _ _ (Tropic.spot_intro q5 q19 4 q17 21 rfl rfl) (Classical.byContradiction q89)
                                                                (@Tropic.Step.cmp_z q5 _ q15 q7 q1) q25 :); have q102 := (fun (q100 : Tropic.Good q5 true false q17) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q89)
                                                                (@Tropic.Step.cmp_z q5 _ q15 q7 q1) (Tropic.Step.sign_zero _ _ q100 q42) :); have q104 := (fun (q91 : ¬Tropic.Cmp q5 q24 q17 q10) =>
                                                                have q98 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q19 3 q10 21 rfl rfl) q91 :); have q99 := (Tropic.Lin.plus _ _ _ _ _
                                                                (@Tropic.Lin.ofZero q5 q19 _ q17 _ q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q98 :); (Tropic.Lin.finish q5 q19 true q17 false (Tropic.Pack.spot (Nat.pow 21 4))
                                                                (Tropic.spot_intro q5 q19 4 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))) 2)) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 15)) 2))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                (Nat.pow 21 14)) 2))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q97) 0 (@Tropic.checked q5 q19 _ 21 rfl rfl) q102 :) :); have q105 := (Tropic.Step.cmp_link _ _ _ _
                                                                (Classical.byContradiction q89) (@Tropic.Step.cmp_z q5 _ q15 q7 q1) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 4 q17 21 rfl rfl) _ _
                                                                (Tropic.spot_intro q5 q19 3 q10 21 rfl rfl) (Classical.byContradiction q104) q105 q25 :); have q107 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q90 _ q106) :);
                                                                have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 0 q7 21 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q15 21 rfl rfl) q1 q9 _
                                                                (Tropic.Mag.plus _ _ _ _ q22 _ q107) q108 :); have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q109 q64) q67 :); have q111 := (Tropic.Mag.joinOut _ _ _ _
                                                                (Tropic.Mag.joinOut _ _ _ _ q110 q69) q74 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q80) :)
                                                              exact Classical.byContradiction q113))
    have ax : z.ask p s =ₐ[z.G.v] x := by rw [e]; exact z.ask_approx hp s
    have my : z.G.Mod (y + h*s.b) := by (set_option backward.isDefEq.respectTransparency false in
                                         rename_i qi1 _
                                         let q2 := z.toParams
                                         let q3 := q2.toSettings
                                         let q4 := q3.G
                                         let q5 := h * Slot.b s
                                         let q6 := y + q5
                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                         let q9 := Scale.v q3.u
                                         let q10 := q3.bar
                                         let q11 := Tropic.Step.one q8
                                         have q12 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q10 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                         let q13 := Scale.v q3.r
                                         have q14 := Tropic.Step.cmp_link q8 q13 q10 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12)
                                         let q16 := Cell.height c (ieval d c)
                                         let q17 := Cell.pitch c s
                                         let q18 := q16 * q17
                                         let q19 := q16 * Slot.b s
                                         let q20 := Tropic.Op.sub q8 q18 q19
                                         let q21 := q16 * Slot.b s - h * Slot.b s
                                         let q22 := Scale.v q3.h
                                         let q23 := Scale.v q4
                                         let q24 := HB.b (Slot.I s)
                                         let q25 := slotCap q2
                                         let q26 := Tropic.Op.sub q8 q24 (HB.a (Slot.I s))
                                         have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q28 := Tropic.Op.sub q8 q24 (2 * Slot.a s)
                                         let q29 := floorWide q2
                                         let q30 := Scale.v (Params.d q2)
                                         let q31 : (Tropic.Basis q8) := { base := 21, env := Tropic.fork q8 12 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q11) (Tropic.fork q8 1 (fun h => q6) fun h => q21))
                                                                            (Tropic.fork q8 3 (fun h => q20) (Tropic.fork q8 4 (fun h => q19) fun h => q18))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => y)
                                                                            fun h => q10)) (Tropic.fork q8 10 (Tropic.fork q8 9 (fun h => q22) fun h => Tropic.Step.cost q8 q22) (Tropic.fork q8 11 (fun h => q23) fun h =>
                                                                            Tropic.Step.cost q8 q23)))) (Tropic.fork q8 19 (Tropic.fork q8 15 (Tropic.fork q8 13 (fun h_1 => Tropic.Op.sub q8 h q10) (Tropic.fork q8 14 (fun h_1 => h) fun h =>
                                           Tropic.Op.sub q8 q24 q25)) (Tropic.fork q8 17 (Tropic.fork q8 16 (fun h => q25) fun h => q24) (Tropic.fork q8 18 (fun h => q26) fun h => HB.a (Slot.I s)))) (Tropic.fork q8 22 (Tropic.fork q8 20
                                           (fun h => 2 * Slot.a s) (Tropic.fork q8 21 (fun h => q28) fun h => Tropic.Step.cost q8 q25)) (Tropic.fork q8 24 (Tropic.fork q8 23 (fun h => q29) fun h => Tropic.Step.cost q8 q29)
                                           (Tropic.fork q8 25 (fun h => q30) fun h => Tropic.Step.cost q8 q30)))) }
                                         have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 4 q19 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl)
                                           (Tropic.Op.subRow q8 q18 q19)
                                         have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 4 q19 21 rfl rfl)
                                           (Tropic.Op.subRow q8 q19 q5)
                                         have q34 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
                                         let q37 := Tropic.Step.two q8
                                         have q38 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q8 q31 _ (@Tropic.Lin.radd q8 q31 y _ (@Tropic.spot_intro q8 q31 7 y 21 rfl rfl) q5 _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) q6 _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) rfl) _ (@Tropic.Lin.rzPlus q8 q31 _ (@Tropic.Lin.rzNeg q8 q31 _ q32) _ (@Tropic.Lin.rzNeg q8 q31 _ q33)))
                                         have q41 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q23 q30) q13) q22)
                                         have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                         have q46 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q14 _
                                           (@Tropic.Mag.weak q8 q31 _ q13 q10 _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q11 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                           (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q8 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q41))) (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q47 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q22 q11) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                                         have q48 := Tropic.spot_intro q8 q31 10 (Tropic.Step.cost q8 q22) 21 rfl rfl
                                         have q49 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q23 q30) q13) q22)
                                         have q50 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q31 9 q22 21 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q8 q22) (Tropic.Step.cmp_z _ _ _ _ q47) q49
                                         have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q31 _ q22 _ (@Tropic.spot_intro q8 q31 10 _ 21 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q22 q41)) _ q50
                                         have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q31 _ _ (@Tropic.Mag.ofOne q8 q31 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl))) _ q51
                                         have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 9 q22 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@Settings.on_h q3))) q14 _ q52 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q55 := @Iff.mp _ (¬Tropic.Cmp q8 q22 q23 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                         have q56 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q31 11 q23 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 12 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q55) q49
                                         have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q31 _ q23 _ (@Tropic.spot_intro q8 q31 12 _ 21 rfl rfl) (@Tropic.Mag.leftMark q8 _ q23 q30 q42)) _ q56
                                         have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q31 _ _ (@Tropic.Mag.ofOne q8 q31 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl))) _ q57
                                         have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 11 q23 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                           (@Settings.on_h q3))) q14 _ q58 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q67 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q30 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                         have q68 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q29 q30) q13) q22) q23) q25)
                                         have q69 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q68)
                                         have q70 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q69)
                                         have q71 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q31 26 _ 21 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q70)
                                         have q72 := Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.weak q8 q31 _ q37 q30 _ (Tropic.spot_intro q8 q31 25 q30 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 26 _ 21 rfl rfl)
                                           (@Tropic.Step.cost_lb q8 q30) (@Tropic.Step.cmp_z q8 q29 q30 q11 q67) (@Tropic.Mag.twoMark q8 _))
                                         have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q31 _ _ (@Tropic.Mag.ofOne q8 q31 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl))) _ q72
                                         have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 25 q30 21 rfl rfl) q67 q14 _ q73 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q14 _
                                           (@Tropic.Mag.weak q8 q31 _ q13 q10 _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q11 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                           (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q8 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q69))) (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q76 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q31 _ _ (@Tropic.Mag.ofOne q8 q31 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl))) _ (@Tropic.Mag.plus q8 q31 _ _
                                           (@Tropic.Mag.marked q8 q31 _ q22 _ q48 (@Tropic.Mag.rightMark q8 _ _ q22 q69)) _ (@Tropic.Mag.weak q8 q31 _ q37 q22 _ (Tropic.spot_intro q8 q31 9 q22 21 rfl rfl) _ _ q48
                                           (Tropic.Step.cost_lb q8 q22) (Tropic.Step.cmp_z _ _ _ _ q47) (@Tropic.Mag.twoMark q8 _)))
                                         have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 9 q22 21 rfl rfl) q47 q14 _ q76 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q78 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q75) q77
                                         have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q31 _ _ (@Tropic.Mag.ofOne q8 q31 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl))) _ (@Tropic.Mag.plus q8 q31 _ _
                                           (@Tropic.Mag.marked q8 q31 _ q23 _ (@Tropic.spot_intro q8 q31 12 _ 21 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q23 (Tropic.Mag.leftMark _ _ _ _ q68))) _ (@Tropic.Mag.weak q8 q31 _ q37 q23 _
                                           (Tropic.spot_intro q8 q31 11 q23 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 12 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.twoMark q8 _)))
                                         have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 11 q23 21 rfl rfl) q55 q14 _ q79 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q99 := fun (q97 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q17) (@Cell.pitch_pos qi1 q2 p c s)
                                           (Tropic.Step.of_zero q8 q17 true q97)
                                         have q104 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q25 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                         have q105 := Tropic.spot_intro q8 q31 22 (Tropic.Step.cost q8 q25) 21 rfl rfl
                                         have q106 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q29 q30) q13) q22) q23) q25)
                                         have q107 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q104) q106
                                         have q108 := Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.weak q8 q31 _ q13 q10 _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q11 _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@And.right _ _
                                           (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q8 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q69)))
                                         have q110 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q31 _ (@Tropic.Lin.radd q8 q31 q26 _ (@Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 19 _ 21 rfl rfl) q24 _
                                           (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) (@Tropic.Op.subRow q8 q24 _))) 2
                                         have q111 := Tropic.spot_intro q8 q31 20 (2 * Slot.a s) 21 rfl rfl
                                         have q112 := Tropic.spot_intro q8 q31 19 (HB.a (Slot.I s)) 21 rfl rfl
                                         have q113 := Tropic.Op.scaleMul q8 2 (HB.a (Slot.I s)) (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q8 2)
                                         have q114 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q111 _ _ q112 _ _ q113)
                                         have q115 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) _ _ q111 _ _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) (Tropic.Op.subRow q8 q24 (2 * Slot.a s))
                                         have q116 := Tropic.Lin.rzPlus _ _ _ q110 _ (Tropic.Lin.rzPlus _ _ _ q114 _ q115)
                                         let q122 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q23 q25) q29) q30) q13) q22
                                         have q123 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q122 _ q13 (@Tropic.Mag.leftMark q8 q122 _ q22 (@Tropic.Mag.rootMark q8 q122)))
                                         have q124 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q123)
                                         have q126 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                           (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.rightMark q8 q122 _ q13 (@Tropic.Mag.leftMark q8 q122 _ q22 (@Tropic.Mag.rootMark q8 q122)))
                                         have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q31 q122 q37 q25 _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) _ _ q105 (Tropic.Step.cost_lb q8 q25) (Tropic.Step.cmp_z _ _ _ _ q104)
                                           (@Tropic.Mag.twoMark q8 q122)) _ q126
                                         have q136 := Tropic.spot_intro q8 q31 13 (Tropic.Op.sub q8 h q10) 21 rfl rfl
                                         have q137 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 h q10)) (Tropic.Op.leSub q8 h q10) mh
                                         have q151 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q31 _ (@Tropic.Lin.radd q8 q31 _ _ (@Tropic.spot_intro q8 q31 15 _ 21 rfl rfl) q25 _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) q24 _
                                           (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) (@Tropic.Op.subRow q8 q24 q25)) _ q110) _ (Tropic.Lin.rzPlus _ _ _ q114 _ q115)
                                         have q154 := Tropic.spot_intro q8 q31 15 (Tropic.Op.sub q8 q24 q25) 21 rfl rfl
                                         have q155 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q24 q25)) (Tropic.Op.leSub q8 q24 q25) (@And.right _ _ (@And.right _ _ hs))
                                         have q156 := @Iff.mp _ (Tropic.Good q8 true true q28) (Tropic.Op.leSub q8 q24 (2 * Slot.a s)) (b_le s)
                                         have q157 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) q156
                                         have q158 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q154 q155) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) q157
                                         have q161 := fun (q159 : Tropic.Good q8 true true q26) => Iff.mp (Tropic.Op.ltNot q8 (HB.a (Slot.I s)) q24) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q24 _) q159)
                                         have q163 := fun (q150 : ¬Tropic.Promo q8 true q26 q25) => have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) q150 :);
                                           have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q151) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q152 :);
                                           (Tropic.Lin.finish q8 q31 true q26 true (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.times
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) 2))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 2))))
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21)))))
                                              (Tropic.Lin.plus _ _ _ _ _ q153 _ q158) 1 (@Tropic.checked q8 q31 _ 21 rfl rfl) q161 :)
                                         have q164 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q163)
                                         have q168 := fun (q165 : Tropic.Good q8 false false q26) => have q166 := (@Iff.mpr _ (Tropic.Good q8 true true q26) (Tropic.Op.leSub q8 q24 (HB.a (Slot.I s))) (Tropic.Step.of_zero _ _ true q165) :);
                                           (Iff.mp (Tropic.Op.ltNot q8 (HB.a (Slot.I s)) q24) (HB.lt (Slot.I s)) q166 :)
                                         have q169 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) q164 q168 (Tropic.Mag.twoMark q8 q122)
                                         have q174 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q29 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                         have q175 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl)
                                         have q176 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q31 24 _ 21 rfl rfl) (@Tropic.Mag.rightMark q8 q122 _ q29 q123)
                                         have q177 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q29 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                         have q178 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q31 23 q29 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 24 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 q29) (Tropic.Step.cmp_z _ _ _ _ q177)
                                           (Tropic.Mag.twoMark q8 q122)
                                         have q179 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q175) _ (Tropic.Mag.plus _ _ _ _ q176 _ q178)
                                         have q180 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 23 q29 21 rfl rfl) q174 q14 _ q179 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q181 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q122 _ q13 (@Tropic.Mag.leftMark q8 q122 _ q22 (@Tropic.Mag.rootMark q8 q122)))
                                         have q182 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q31 26 _ 21 rfl rfl) q181
                                         have q183 := Tropic.Mag.plus _ _ _ _ q182 _ (@Tropic.Mag.weak q8 q31 q122 q37 q30 _ (Tropic.spot_intro q8 q31 25 q30 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 26 _ 21 rfl rfl)
                                           (@Tropic.Step.cost_lb q8 q30) (@Tropic.Step.cmp_z q8 q29 q30 q11 q67) (Tropic.Mag.twoMark q8 q122))
                                         have q184 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q175) _ q183
                                         have q185 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 25 q30 21 rfl rfl) q67 q14 _ q184 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q187 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@gaps_d q2))) q14 _ q126 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q188 := Tropic.Mag.marked _ _ _ _ _ q48 (@Tropic.Mag.rightMark q8 q122 _ q22 (@Tropic.Mag.rootMark q8 q122))
                                         have q189 := Tropic.Mag.plus _ _ _ _ q188 _ (@Tropic.Mag.weak q8 q31 q122 q37 q22 _ (Tropic.spot_intro q8 q31 9 q22 21 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q8 q22) (Tropic.Step.cmp_z _ _ _ _ q47)
                                           (Tropic.Mag.twoMark q8 q122))
                                         have q190 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q175) _ q189
                                         have q191 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 9 q22 21 rfl rfl) q47 q14 _ q190 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q193 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q175) _ (@Tropic.Mag.plus q8 q31 q122 _ (@Tropic.Mag.marked q8 q31 q122 q23 _ (@Tropic.spot_intro q8 q31 12 _ 21 rfl rfl)
                                           (@Tropic.Mag.leftMark q8 q122 q23 q25 (Tropic.Mag.leftMark _ _ _ _ q123))) _ (@Tropic.Mag.weak q8 q31 q122 q37 q23 _ (Tropic.spot_intro q8 q31 11 q23 21 rfl rfl) _ _
                                           (@Tropic.spot_intro q8 q31 12 _ 21 rfl rfl) (Tropic.Step.cost_lb q8 q23) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q8 q122)))
                                         have q194 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 11 q23 21 rfl rfl) q55 q14 _ q193 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q199 := @Iff.mp _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 q18 q19) le
                                         have q200 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) q199
                                         have q206 := fun (q204 : ¬Tropic.Good q8 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q17) (@Cell.pitch_pos qi1 q2 p c s)
                                           (Tropic.Step.sign_cover _ _ q204)
                                         have q207 := Tropic.Step.prod_sign q8 q16 q17 q18 rfl false false (@Cell.height_nonneg qi1 q2 p c (ieval d c)) (Classical.byContradiction q206)
                                         have q244 := fun (q242 : ¬Tropic.Good q8 true false q26) => Iff.mp (Tropic.Op.ltNot q8 (HB.a (Slot.I s)) q24) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q8 q24 (HB.a (Slot.I s)))
                                           (@Tropic.Step.sign_cover q8 q26 q242))
                                         have q245 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) (Classical.byContradiction q244)
                                         have q246 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 18)) q245 2
                                         have q247 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (@Tropic.Lin.ofGood q8 q31 _ q28 _ _ _ q154 q155) _ q246
                                         have q261 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q31 _ _ q175) _ (@Tropic.Mag.plus q8 q31 _ _ (@Tropic.Mag.marked q8 q31 _ q29 _ (@Tropic.spot_intro q8 q31 24 _ 21 rfl rfl)
                                           (@Tropic.Mag.leftMark q8 _ q29 q30 q70)) _ (@Tropic.Mag.weak q8 q31 _ q37 q29 _ (Tropic.spot_intro q8 q31 23 q29 21 rfl rfl) _ _ (@Tropic.spot_intro q8 q31 24 _ 21 rfl rfl)
                                           (Tropic.Step.cost_lb q8 q29) (Tropic.Step.cmp_z _ _ _ _ q177) q106))
                                         have q262 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 23 q29 21 rfl rfl) q174 q14 _ q261 (@Tropic.checked q8 q31 _ 21 rfl rfl)
                                         have q318 := Tropic.Lin.ofGood _ _ _ q20 false _ _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q207
                                         have q361 := Tropic.checked q8 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15))
                                           (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 21 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21))
                                           (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 18)) 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 21)) 1))) 21 rfl rfl
                                         have q381 := @Iff.mp _ (¬Tropic.Cmp q8 q23 q11 q21) (@Iff.refl _) fee
                                         have q384 := Tropic.checked q8 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
                                         have q386 := fun (q1 : ¬Scale.Mod q4 q6) => have q61 := (fun (q39 : Tropic.Cmp q8 q37 q6 y) => have q40 := (Tropic.Step.cmp_link _ _ _ _ q39 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) :);
                                           have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 7 y 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@And.right _ _ hy) q40 (Tropic.Mag.rightMark _ _ _ _ q42) :);
                                           have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q8 q31 _ q37 q6 _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) y _ (Tropic.spot_intro q8 q31 7 y 21 rfl rfl) q39
                                           (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (@Tropic.Mag.twoMark q8 _)) :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q44 (@Tropic.checked q8 q31 _ 21 rfl rfl) :); have q54 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q46) q53 :);
                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q59) :) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q31 7 y 21 rfl rfl) q61 :);
                                           have q63 := (Tropic.Lin.plus _ _ _ _ _ q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q62 :); have q83 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q31 _ q6 _
                                           (@Tropic.Lin.rzPlus q8 q31 _ (@Tropic.Lin.radd q8 q31 y _ (Tropic.spot_intro q8 q31 7 y 21 rfl rfl) q5 _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) q6 _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q8 q31 _ q33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q62 :); have q90 := (fun
                                           (q85 : Tropic.Cmp q8 q37 q6 q21) => have q86 := (Tropic.Step.cmp_link _ _ _ _ q85 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) :); have q87 := (Tropic.Mag.strong _ _ q23 _ _ _
                                           (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) fee) q86 :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q85 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q23) :);
                                           have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ (Tropic.Mag.plus _ _ _ _ q87 _ q88)
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q90 :);
                                           have q94 := (fun (q82 : ¬Tropic.Cmp q8 q37 q6 q19) => have q84 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q31 4 q19 21 rfl rfl) q82 :); have q92 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q84 (Tropic.Pack.spot (Nat.pow 21 2)) q91 :); (Tropic.Lin.finish q8 q31 false q6 true (Tropic.Pack.spot (Nat.pow 21 1))
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot
                                           (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))
                                           (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q92) 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) :) :); have q96 := (fun
                                           (q81 : Tropic.Good q8 false false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Step.prod_left q8 q16 q24 q19 rfl q81) :);
                                           have q130 := (fun (q128 : Tropic.Good q8 false false q24) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q94) (Tropic.Step.cmp_z q8 q23 q6 q11 q1)
                                           (Tropic.Step.prod_right q8 q16 q24 q19 rfl q128) :); have q209 := (fun (q203 : Tropic.Good q8 true true q18) => Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99
                                           (Tropic.Step.sign_zero _ _ q207 q203) :); have q276 := (fun (q64 : Tropic.Cmp q8 q37 q6 q18) => have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q64 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q122) :); have q217 := (fun (q117 : Tropic.Cmp q8 q37 q24 q26) =>
                                           have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) q117 q130 (Tropic.Mag.twoMark q8 q122) :); have q196 := (fun
                                           (q119 : Tropic.Promo q8 true q18 q5) => have q120 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q119) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) :);
                                           have q121 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) rfl q120 :);
                                           have q125 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q121) _ (Tropic.Mag.marked _ _ _ _ _ q105 q124) :); have q133 := (Tropic.Mag.weak _ _ _ q37 _ _
                                           (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q119) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99)
                                           (Tropic.Mag.twoMark q8 q122) :); have q143 := (fun (q140 : Tropic.Good q8 true true h) => have q141 := (Tropic.Step.prod_left q8 h q24 q5 rfl (Tropic.Step.sign_zero q8 h nh q140) :);
                                           (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q119) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) q141 :) :); have q145 := (fun (q134 : ¬Tropic.Cmp q8 q37 h q10) =>
                                           have q135 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q134 :); have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 8))) q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Lin.ofGood _ _ _ h _ _ _ q136 q137) :); have q139 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q31 _ h _
                                           (@Tropic.Lin.radd q8 q31 _ _ (@Tropic.spot_intro q8 q31 13 _ 21 rfl rfl) q10 _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) h _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl)
                                           (@Tropic.Op.subRow q8 h q10))) _ q138 :); (Tropic.Lin.finish q8 q31 true h true (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) q139 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) q143 :) :); have q148 := (fun (q146 : Tropic.Good q8 false false h) =>
                                           Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q119) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) (Tropic.Step.prod_left q8 h q24 q5 rfl q146) :);
                                           have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) (Classical.byContradiction q145) q148
                                           (Tropic.Mag.twoMark q8 q122) :); have q170 := (Tropic.Mag.plus _ _ _ _ q133 _ (Tropic.Mag.plus _ _ _ _ q149 _ q169) :); have q171 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q131 _ q132) _ q170 :); have q172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q127) _ q171 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q172 (@Tropic.checked q8 q31 _ 21 rfl rfl) :); have q186 := (Tropic.Mag.joinOut _ _ _ _
                                           (Tropic.Mag.joinOut _ _ _ _ q173 q180) q185 :); have q192 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q186 q187) q191 :); (Tropic.Mag.finish _ _
                                           (Tropic.Mag.joinOut _ _ _ _ q192 q194) :) :); have q197 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) q196 :); have q198 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q8 q31 _ q18 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q197 :); have q211 := (fun (q118 : ¬Tropic.Promo q8 true q18 q21) =>
                                           have q201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q118 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q200
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q201 :); (Tropic.Lin.finish q8 q31 true q18 true (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Lin.plus _ _ _ _ _ q198 _ q202) 0
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) q209 :) :); have q212 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q211) :); have q213 := (Tropic.Step.cmp_link _ q37 _ _ q212
                                           (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) :); have q214 := (Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl)
                                           (@Iff.mp _ _ (@Iff.refl _) fee) q213 :); have q215 := (Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.plus q8 q31 q23 _ (@Tropic.Mag.weak q8 q31 q23 q37 q6 _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q18 _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q64 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q23)) _
                                           (@Tropic.Mag.weak q8 q31 q23 q37 q18 _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q21 _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q212 (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99)
                                           (Tropic.Mag.twoMark q8 q23))) :); have q216 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q215
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q216 :) :); have q218 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) q217 :);
                                           have q219 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 18)) q218 2 :); have q224 := (fun (q109 : ¬Tropic.Cmp q8 q37 q24 q28) => have q220 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                           (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) q109 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ q219 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) q220 :);
                                           have q222 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q116) _ q221 :); (Tropic.Lin.finish q8 q31 false q24 false (Tropic.Pack.spot (Nat.pow 21 17))
                                           (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18))
                                           (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 21 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot
                                           (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 18)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 21))))) q222 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) q130 :) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) (Classical.byContradiction q224) q130 q106 :); have q226 := (Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.weak q8 q31 _ q37 q6 _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q18 _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q64 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) q106) :); have q252 := (fun
                                           (q250 : Tropic.Good q8 true false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q224) q130 (Tropic.Step.sign_zero _ _ q250 q156) :); have q254 := (fun
                                           (q241 : ¬Tropic.Cmp q8 q37 q28 q25) => have q248 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) q241 :); have q249 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q8 q31 _ q28 _ q151) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q248 :); (Tropic.Lin.finish q8 q31 true q28 false (Tropic.Pack.spot (Nat.pow 21 21))
                                           (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15))
                                           (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 21 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21))
                                           (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 18)) 2))) (Tropic.Lin.plus _ _ _ _ _ q249 _ q247) 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) q252 :) :);
                                           have q255 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q224) q130 :); have q256 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) (Classical.byContradiction q254) q255 q106 :); have q264 := (fun (q66 : Tropic.Promo q8 true q18 q5) => have q100 := (Tropic.Step.cmp_link _ q37 _ _
                                           (Tropic.Step.promo_cmp _ _ _ _ q66) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) :); have q101 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) rfl q100 :); have q102 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8
                                           (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q29 q30) q13) q22) q23) q25) _ q101 :); have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.marked q8 q31 _ q25 _
                                           (@Tropic.spot_intro q8 q31 22 _ 21 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q25 q68)) :); have q234 := (fun (q231 : Tropic.Good q8 true true h) => have q232 := (Tropic.Step.prod_left q8 h q24 q5 rfl
                                           (Tropic.Step.sign_zero q8 h nh q231) :); (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q66) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) q232 :) :); have q236 := (fun
                                           (q227 : ¬Tropic.Cmp q8 q37 h q10) => have q228 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q227 :); have q229 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q228 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Lin.ofGood _ _ _ h _ _ _ q136 q137) :);
                                           have q230 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q31 _ h _ (@Tropic.Lin.radd q8 q31 _ _ q136 q10 _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) h _
                                           (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (@Tropic.Op.subRow q8 h q10))) _ q229 :); (Tropic.Lin.finish q8 q31 true h true (Tropic.Pack.spot (Nat.pow 21 14))
                                           (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) q230 0
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) q234 :) :); have q239 := (fun (q237 : Tropic.Good q8 false false h) => Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q66)
                                           (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) (Tropic.Step.prod_left q8 h q24 q5 rfl q237) :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) (Classical.byContradiction q236) q239 q106 :); have q257 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q31 _ q37 q18 _
                                           (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q5 _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q66) (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) q106) _
                                           (Tropic.Mag.plus _ _ _ _ q240 _ q256) :); have q258 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q103 _ q108) _ (Tropic.Mag.plus _ _ _ _ q226 _ q257) :);
                                           have q259 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q258 (@Tropic.checked q8 q31 _ 21 rfl rfl) :);
                                           have q260 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q80) q259 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q260 q262) :) :);
                                           have q265 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q31 _ q18 _
                                           (Tropic.Lin.rzPlus _ _ _ q32 _ q33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q265 :); have q270 := (fun (q65 : ¬Tropic.Promo q8 true q18 q21) =>
                                           have q267 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q65 :); have q268 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) q200
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q267 :); (Tropic.Lin.finish q8 q31 true q18 true (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Lin.plus _ _ _ _ _ q266 _ q268) 0
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) q209 :) :); have q271 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q270) :); have q272 := (Tropic.Step.cmp_link _ q37 _ _ q271
                                           (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99) :); have q273 := (Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl)
                                           (@Iff.mp _ _ (@Iff.refl _) fee) q272 :); have q274 := (Tropic.Mag.plus _ _ _ _ q273 _ (@Tropic.Mag.plus q8 q31 q23 _ (@Tropic.Mag.weak q8 q31 q23 q37 q6 _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q18 _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q64 (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q23)) _
                                           (@Tropic.Mag.weak q8 q31 q23 q37 q18 _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q21 _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q271 (Tropic.Step.prod_nz q8 q16 q17 q18 rfl q96 q99)
                                           (Tropic.Mag.twoMark q8 q23))) :); have q275 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q274
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q275 :) :); have q277 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q31 5 q18 21 rfl rfl) q276 :);
                                           have q282 := (fun (q36 : ¬Tropic.Cmp q8 q37 q6 q20) => have q278 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) q36 :);
                                           have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q278 (Tropic.Pack.spot (Nat.pow 21 2)) q91 :); have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 5))) q277 _ q279 :); (Tropic.Lin.finish q8 q31 false q6 true (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))))
                                           (Tropic.Lin.plus _ _ _ _ _ q63 _ q280) 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) :) :); have q283 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q282) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) :); have q323 := (fun (q321 : Tropic.Good q8 true false q20) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q282)
                                           (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Step.sign_zero _ _ q321 q199) :); have q330 := (fun (q288 : Tropic.Cmp q8 q37 q24 q26) => have q315 := (fun (q290 : Tropic.Promo q8 true q20 q5) =>
                                           have q291 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q290) q283 :); have q292 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) rfl q291 :); have q293 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q292) _
                                           (Tropic.Mag.marked _ _ _ _ _ q105 q124) :); have q301 := (fun (q298 : Tropic.Good q8 true true h) => have q299 := (Tropic.Step.prod_left q8 h q24 q5 rfl (Tropic.Step.sign_zero q8 h nh q298) :);
                                           (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q290) q283 q299 :) :); have q303 := (fun (q294 : ¬Tropic.Cmp q8 q37 h q10) => have q295 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                           (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q294 :); have q296 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q295 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 13))) (Tropic.Lin.ofGood _ _ _ h _ _ _ q136 q137) :); have q297 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q31 _ h _ (@Tropic.Lin.radd q8 q31 _ _ q136 q10 _
                                           (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) h _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (@Tropic.Op.subRow q8 h q10))) _ q296 :); (Tropic.Lin.finish q8 q31 true h true (Tropic.Pack.spot
                                           (Nat.pow 21 14)) (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 8)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) q297 0
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) q301 :) :); have q306 := (fun (q304 : Tropic.Good q8 false false h) => Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q290) q283
                                           (Tropic.Step.prod_left q8 h q24 q5 rfl q304) :); have q307 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl)
                                           (Classical.byContradiction q303) q306 (Tropic.Mag.twoMark q8 q122) :); have q308 := (Tropic.Mag.plus _ _ _ _ q307 _ (@Tropic.Mag.plus q8 q31 q122 _ q169 _ (@Tropic.Mag.weak q8 q31 q122 q37 q20 _
                                           (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) q5 _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q290) q283 (Tropic.Mag.twoMark q8 q122))) :);
                                           have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q31 q122 _ (@Tropic.Mag.weak q8 q31 q122 q37 q24 _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) q26 _
                                           (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) q288 q130 (Tropic.Mag.twoMark q8 q122)) _ (@Tropic.Mag.weak q8 q31 q122 q37 q6 _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q20 _
                                           (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) (Classical.byContradiction q282) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q122))) _ q308 :); have q310 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q293 _ q127) _ q309 :); have q311 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q310 (@Tropic.checked q8 q31 _ 21 rfl rfl) :); have q312 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q311 q180) q185 :);
                                           have q313 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q312 q187) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q313 q194) :) :);
                                           have q316 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) q315 :); have q317 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 6))) q316 :); have q325 := (fun (q289 : ¬Tropic.Promo q8 true q20 q21) => have q319 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q289 :);
                                           have q320 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q318 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q319 :); (Tropic.Lin.finish q8 q31 true q20 false (Tropic.Pack.spot
                                           (Nat.pow 21 3)) (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                           (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 2))))) (Tropic.Lin.plus _ _ _ _ _ q317 _ q320) 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) q323 :) :); have q326 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q325) :);
                                           have q327 := (Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) fee)
                                           (Tropic.Step.cmp_link _ q37 _ _ q326 q283) :); have q328 := (Tropic.Mag.plus _ _ _ _ q327 _ (@Tropic.Mag.plus q8 q31 q23 _ (@Tropic.Mag.weak q8 q31 q23 q37 q6 _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q20 _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) (Classical.byContradiction q282) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q23)) _
                                           (@Tropic.Mag.weak q8 q31 q23 q37 q20 _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) q21 _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q326 q283 (Tropic.Mag.twoMark q8 q23))) :);
                                           have q329 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q328 (@Tropic.checked q8 q31 _ 21 rfl rfl) :);
                                           (Tropic.Mag.finish _ _ q329 :) :); have q331 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q31 18 q26 21 rfl rfl) q330 :); have q332 := (Tropic.Lin.times _ _ _ _
                                           (Tropic.Pack.spot (Nat.pow 21 18)) q331 2 :); have q337 := (fun (q287 : ¬Tropic.Cmp q8 q37 q24 q28) => have q333 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                           (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) q287 :); have q334 := (Tropic.Lin.plus _ _ _ _ _ q332 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) q333 :);
                                           have q335 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q116) _ q334 :); (Tropic.Lin.finish q8 q31 false q24 false (Tropic.Pack.spot (Nat.pow 21 17))
                                           (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 18))
                                           (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                           (Nat.pow 21 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot
                                           (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 18)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 21))))) q335 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) q130 :) :); have q338 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) (Classical.byContradiction q337) q130 (Tropic.Mag.twoMark q8 q122) :); have q339 := (Tropic.Mag.weak _ _ _ _ _ _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) (Classical.byContradiction q282) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q122) :);
                                           have q358 := (fun (q356 : Tropic.Good q8 true false q28) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q337) q130 (Tropic.Step.sign_zero _ _ q356 q156) :); have q363 := (fun
                                           (q355 : ¬Tropic.Cmp q8 q37 q28 q25) => have q359 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl) q355 :); have q360 := (Tropic.Lin.plus _ _ _ _ _
                                           (@Tropic.Lin.ofZero q8 q31 _ q28 _ q151) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) q359 :); (Tropic.Lin.finish q8 q31 true q28 false (Tropic.Pack.spot (Nat.pow 21 21))
                                           (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 15))
                                           (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 21 18)) (Tropic.Pack.spot (Nat.pow 21 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 21 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 21))
                                           (Tropic.Pack.spot (Nat.pow 21 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                           (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 18)) 2))) (Tropic.Lin.plus _ _ _ _ _ q360 _ q247) 0 q361 q358 :) :); have q364 := (Tropic.Step.cmp_link _ _ _ _
                                           (Classical.byContradiction q337) q130 :); have q365 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 21 q28 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 16 q25 21 rfl rfl)
                                           (Classical.byContradiction q363) q364 (Tropic.Mag.twoMark q8 q122) :); have q373 := (fun (q35 : Tropic.Promo q8 true q20 q5) => have q284 := (Tropic.Step.cmp_link _ q37 _ _
                                           (Tropic.Step.promo_cmp _ _ _ _ q35) q283 :); have q285 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 17 q24 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) rfl q284 :); have q286 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q122 _ q285) _ (Tropic.Mag.marked _ _ _ _ _ q105 q124) :); have q347 := (fun
                                           (q344 : Tropic.Good q8 true true h) => have q345 := (Tropic.Step.prod_left q8 h q24 q5 rfl (Tropic.Step.sign_zero q8 h nh q344) :); (Tropic.Step.cmp_link _ q37 _ _
                                           (Tropic.Step.promo_cmp _ _ _ _ q35) q283 q345 :) :); have q349 := (fun (q340 : ¬Tropic.Cmp q8 q37 h q10) => have q341 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                           (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) q340 :); have q342 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q341 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 13))) (Tropic.Lin.ofGood _ _ _ h _ _ _ q136 q137) :); have q343 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q31 _ h _ (@Tropic.Lin.radd q8 q31 _ _ q136 q10 _
                                           (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl) h _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (@Tropic.Op.subRow q8 h q10))) _ q342 :); (Tropic.Lin.finish q8 q31 true h true (Tropic.Pack.spot
                                           (Nat.pow 21 14)) (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.Pack.spot (Nat.pow 21 8)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) q343 0
                                           (@Tropic.checked q8 q31 _ 21 rfl rfl) q347 :) :); have q352 := (fun (q350 : Tropic.Good q8 false false h) => Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q35) q283
                                           (Tropic.Step.prod_left q8 h q24 q5 rfl q350) :); have q353 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q31 14 h 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 8 q10 21 rfl rfl)
                                           (Classical.byContradiction q349) q352 (Tropic.Mag.twoMark q8 q122) :); have q354 := (Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q35) q283 (Tropic.Mag.twoMark q8 q122) :); have q366 := (Tropic.Mag.plus _ _ _ _ q353 _
                                           (Tropic.Mag.plus _ _ _ _ q354 _ q365) :); have q367 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q338 _ q339) _ q366 :); have q368 := (Tropic.Mag.plus _ _ _ _
                                           (Tropic.Mag.plus _ _ _ _ q286 _ q127) _ q367 :); have q369 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _
                                           (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q368 (@Tropic.checked q8 q31 _ 21 rfl rfl) :); have q370 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q369 q180) q185 :);
                                           have q371 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q370 q187) q191 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q371 q194) :) :);
                                           have q374 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 6 q5 21 rfl rfl) q373 :); have q375 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 6))) q374 :); have q379 := (fun (q15 : ¬Tropic.Promo q8 true q20 q21) => have q376 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q15 :);
                                           have q377 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q318 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q376 :); (Tropic.Lin.finish q8 q31 true q20 false (Tropic.Pack.spot
                                           (Nat.pow 21 3)) (@Tropic.spot_intro q8 _ 3 q20 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                           (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 6)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 21 2))))) (Tropic.Lin.plus _ _ _ _ _ q375 _ q377) 0 (@Tropic.checked q8 q31 _ 21 rfl rfl) q323 :) :); have q380 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q379) :);
                                           have q382 := (Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) q381 (Tropic.Step.cmp_link _ q37 _ _ q380 q283) :);
                                           have q383 := (Tropic.Mag.plus _ _ _ _ q382 _ (@Tropic.Mag.plus q8 q31 q23 _ (@Tropic.Mag.weak q8 q31 q23 q37 q6 _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q20 _
                                           (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) (Classical.byContradiction q282) (Tropic.Step.cmp_z q8 q23 q6 q11 q1) (Tropic.Mag.twoMark q8 q23)) _ (@Tropic.Mag.weak q8 q31 q23 q37 q20 _
                                           (Tropic.spot_intro q8 q31 3 q20 21 rfl rfl) q21 _ (Tropic.spot_intro q8 q31 2 q21 21 rfl rfl) q380 q283 (Tropic.Mag.twoMark q8 q23))) :); have q385 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                           (Tropic.spot_intro q8 q31 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q8 q31 1 q6 21 rfl rfl) q1 q14 _ q383 q384 :); (Tropic.Mag.finish _ _ q385 :)
                                         exact Classical.byContradiction q386)
    have mx : z.G.Mod x := by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               let q2 := z.toSettings
                               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                               let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                               have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                               have q6 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar (Tropic.Step.one q4) (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q5)
                               have q7 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (Params.d z.toParams)) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
                               have q8 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q7)
                               have q9 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 1 q2.bar 7 rfl rfl
                               have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 0 (Tropic.Step.one q4) 7 rfl rfl
                               have q11 := Tropic.Mag.weak _ _ _ _ _ _ q9 _ _ q10 (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q5) (Tropic.Mag.rightMark _ _ _ _ q8)
                               have q12 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d _))) q6 _ q11
                                 (@Tropic.checked q4 _ _ 7 rfl rfl)
                               have q13 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.r) (Scale.v q2.h) (Tropic.Step.one q4)) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                               let q14 := Tropic.Step.two q4
                               have q15 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 2 (Scale.v q2.h) 7 rfl rfl
                               have q16 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 3 (Tropic.Step.cost q4
                                 (Scale.v q2.h)) 7 rfl rfl
                               have q17 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v (Params.d z.toParams)) (Scale.v q2.r)) (Scale.v q2.h)) (Scale.v q2.G))
                               have q18 := Tropic.Mag.weak _ _ _ q14 _ _ q15 _ _ q16 (Tropic.Step.cost_lb q4 (Scale.v q2.h)) (Tropic.Step.cmp_z _ _ _ _ q13) q17
                               have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q7))) _ q18
                               have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q10)) _ q19
                               have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 2 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))) q6 _ q20 (@Tropic.checked q4 _ _ 7 rfl rfl)
                               have q22 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.h) (Scale.v q2.G) (Tropic.Step.one q4)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                               have q23 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 4 (Scale.v q2.G) 7 rfl rfl
                               have q24 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q2.bar) fun h => Scale.v q2.h)) (Tropic.fork q4 4
                                 (Tropic.fork q4 3 (fun h => Tropic.Step.cost q4 (Scale.v q2.h)) fun h => Scale.v q2.G) (Tropic.fork q4 5 (fun h => Tropic.Step.cost q4 (Scale.v q2.G)) fun h => x)) }) 5 (Tropic.Step.cost q4
                                 (Scale.v q2.G)) 7 rfl rfl
                               have q25 := Tropic.Mag.weak _ _ _ q14 _ _ q23 _ _ q24 (Tropic.Step.cost_lb q4 (Scale.v q2.G)) (Tropic.Step.cmp_z _ _ _ _ q22) q17
                               have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q7)) _ q25
                               have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q10)) _ q26
                               have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ (@Tropic.spot_intro q4 _ 4 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))) q6 _ q27 (@Tropic.checked q4 _ _ 7 rfl rfl)
                               have q29 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q12 q21) q28
                               have q31 := fun (q1 : ¬Scale.Mod q2.G x) => have q30 := (Tropic.Mag.joinOut _ _ _ _ q29 (@Tropic.Mag.forceOut q4 _ _ _ _ _ q10 x _ (@Tropic.spot_intro q4 _ 6 x 7 rfl rfl) q1 q6 _ (@Tropic.Mag.weak q4 _ _ _ x _
                                 (@Tropic.spot_intro q4 _ 6 x 7 rfl rfl) _ _ q10 (@And.right _ _ hx) (@Tropic.Step.cmp_z q4 _ x _ q1) (@Tropic.Mag.leftMark q4 _ _ _ q8)) (@Tropic.checked q4 _ _ 7 rfl rfl)) :); (Tropic.Mag.finish _ _ q30 :)
                               exact Classical.byContradiction q31)
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := z.toParams
     let q3 := fare q2 p (hnatCast j)
     let q4 := q3 + Cell.height c (ieval d c) * Cell.pitch c s
     let q5 := ask q2 p s
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.two q8
     let q10 := q2.toSettings
     let q11 := q10.G
     let q12 := Scale.R.val (Scale.res q11 (y + h * Slot.b s))
     let q13 := Scale.R.val (Scale.res q11 x)
     let q14 := Tropic.Op.sub q8 q12 q13
     let q15 := Tropic.Step.one q8
     let q16 := Tropic.Op.sub q8 q13 q12
     let q17 : (Tropic.Basis q8) := { base := 39, env := Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h_1 => Cell.height c (ieval d c) * Slot.b s - h * Slot.b s) fun h => q15) (Tropic.fork q8 2 (fun h => q14)
                                        (Tropic.fork q8 3 (fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q10.n) fun h => Cell.height c (ieval d c) * Cell.pitch c s))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => q4) fun h =>
                                        Tropic.Op.sub q8 q4 q5) (Tropic.fork q8 7 (fun h => q5) (Tropic.fork q8 8 (fun h => Tropic.Op.sub q8 (Cell.height c (ieval d c) * Cell.pitch c s) (Cell.height c (ieval d c) * Slot.b s)) fun h =>
                                        Cell.height c (ieval d c) * Slot.b s)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q13) fun h => q12) (Tropic.fork q8 12 (fun h_1 => h * Slot.b s) (Tropic.fork q8 13 (fun h =>
       q5 - x) fun h => x))) (Tropic.fork q8 17 (Tropic.fork q8 15 (fun h => q3 - y) (Tropic.fork q8 16 (fun h => y) fun h_1 => y + h * Slot.b s)) (Tropic.fork q8 18 (fun h_1 => y + h * Slot.b s - q12) (Tropic.fork q8 19 (fun h => x - q13)
       fun h => q16)))) }
     have q18 := Tropic.spot_intro q8 q17 3 (hintCast (hnatCast j) * HPrime.log p / hnatCast q10.n) 39 rfl rfl
     have q19 := Tropic.spot_intro q8 q17 4 (Cell.height c (ieval d c) * Cell.pitch c s) 39 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ (Tropic.spot_intro q8 q17 5 q4 39 rfl rfl) (@Eq.refl (Hy ℝ) q4)
     have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 6 _ 39 rfl rfl) q5 _ (@Tropic.spot_intro q8 q17 7 q5 39 rfl rfl) q4 _ (Tropic.spot_intro q8 q17 5 q4 39 rfl rfl) (@Tropic.Op.subRow q8 q4 q5))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 8 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 9 _ 39 rfl rfl) _ _ q19 (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.rzPlus q8 q17 _
       (@Tropic.Lin.radd q8 q17 q14 _ (@Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) q13 _ (@Tropic.spot_intro q8 q17 10 q13 39 rfl rfl) q12 _ (@Tropic.spot_intro q8 q17 11 q12 39 rfl rfl) (@Tropic.Op.subRow q8 q12 q13)) _
       (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 0 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 12 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 9 _ 39 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 13 _ 39 rfl rfl) x _ (@Tropic.spot_intro q8 q17 14 x 39 rfl rfl) q5 _ (@Tropic.spot_intro q8 q17 7 q5 39 rfl rfl)
       (@Tropic.Op.subRow q8 q5 x))) _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 15 _ 39 rfl rfl) y _ (@Tropic.spot_intro q8 q17 16 y 39 rfl rfl) _ _ q18 (@Tropic.Op.subRow q8 _ y))
     have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 18 _ 39 rfl rfl) q12 _ (@Tropic.spot_intro q8 q17 11 q12 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 17 _ 39 rfl rfl)
       (@Tropic.Op.subRow q8 _ q12)) _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 _ _ (@Tropic.spot_intro q8 q17 19 _ 39 rfl rfl) q13 _ (@Tropic.spot_intro q8 q17 10 q13 39 rfl rfl) x _ (@Tropic.spot_intro q8 q17 14 x 39 rfl rfl)
       (@Tropic.Op.subRow q8 x q13)))
     have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 y _ (@Tropic.spot_intro q8 q17 16 y 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 12 _ 39 rfl rfl) _ _
       (@Tropic.spot_intro q8 q17 17 _ 39 rfl rfl) rfl)) _ q25
     have q27 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q26)
     have q33 := Tropic.spot_intro q8 q17 8 (Tropic.Op.sub q8 (Cell.height c (ieval d c) * Cell.pitch c s) (Cell.height c (ieval d c) * Slot.b s)) 39 rfl rfl
     have q34 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Cell.height c (ieval d c) * Cell.pitch c s) (Cell.height c (ieval d c) * Slot.b s))) (@Tropic.Op.leSub q8 _ _) le
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q16 _ (Tropic.spot_intro q8 q17 20 q16 39 rfl rfl) q12 _ (@Tropic.spot_intro q8 q17 11 q12 39 rfl rfl) q13 _
       (@Tropic.spot_intro q8 q17 10 q13 39 rfl rfl) (@Tropic.Op.subRow q8 q13 q12))) _ (@Tropic.Lin.rzNeg q8 q17 _ (@Tropic.Lin.radd q8 q17 q14 _ (@Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) q13 _
       (@Tropic.spot_intro q8 q17 10 q13 39 rfl rfl) q12 _ (@Tropic.spot_intro q8 q17 11 q12 39 rfl rfl) (@Tropic.Op.subRow q8 q12 q13)))
     have q44 := fun (q42 : Tropic.Good q8 true true q16) => Iff.mp (Tropic.Op.ltNot q8 q12 q13) (@Iff.mp _ _ (@RTrop.lt q11 _ _) l) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q13 q12) q42)
     have q46 := fun (q38 : ¬Tropic.Promo q8 false q16 q14) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) q38 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q39)
       (Tropic.Pack.spot (Nat.pow 39 2)) q40 :); (Tropic.Lin.finish q8 q17 true q16 true (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.spot_intro q8 q17 20 q16 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))))) (Tropic.Pack.spot (Nat.pow 39 2))) q41 0
                                                    (@Tropic.checked q8 q17 _ 39 rfl rfl) q44 :)
     have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
     have q51 := fun (q48 : Tropic.Good q8 false false q16) => have q49 := (@Iff.mpr _ (Tropic.Good q8 true true q16) (Tropic.Op.leSub q8 q13 q12) (Tropic.Step.of_zero _ _ true q48) :);
       (Iff.mp (Tropic.Op.ltNot q8 q12 q13) (Iff.mp (@RTrop.lt q11 _ _) l) q49 :)
     let q54 := Scale.v q11
     have q57 := fun (q55 : q12 = q13) => Tropic.Step.cmp_link _ q9 _ _ q47 q51 (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q12 q13) q55)
     have q58 := Tropic.Op.impApp _ _ (@Scale.R.gap q11 _ _) (Iff.mpr (@Iff.refl _) q57)
     have q60 := fun (q53 : ¬Tropic.Cmp q8 q54 q15 q14) => @Iff.mp _ (¬¬Grow q54 1 (q12 - q13)) (@Iff.refl _) q58 (@Iff.mpr _ _ (@Iff.refl _) q53)
     have q61 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q10)))
     let q62 := q10.bar
     have q63 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q10.u) q62 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q10)))
     have q64 := Tropic.Step.cmp_link q8 (Scale.v q10.r) q62 q15 (And.left q61) (Tropic.Step.cmp_z _ _ _ _ q63)
     have q65 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q17 1 q15 39 rfl rfl) _ _ (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) (Classical.byContradiction q60) q64 (Tropic.Mag.rootMark q8 q54)
     have q68 := fun (q37 : Tropic.Promo q8 false q14 (q5 - x)) => have q52 := (Tropic.Step.cmp_link _ q9 _ _ (@Tropic.Step.promo_cmp q8 q14 _ _ q37) (Tropic.Step.cmp_link _ q9 _ _ q47 q51) :); have q66 := (Tropic.Mag.plus _ _ _ _ q65 _
       (@Tropic.Mag.weak q8 q17 q54 q9 q14 _ (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 13 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q8 q14 _ _ q37) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)
       (@Tropic.Mag.twoMark q8 q54)) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 13 _ 39 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) ax) q52 _ q66
       (@Tropic.checked q8 q17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
     have q69 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 13 _ 39 rfl rfl) q68
     have q72 := fun (q70 : Tropic.Promo q8 true q14 (q3 - y)) => have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 15 _ 39 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) cost)
       (@Tropic.Step.cmp_link q8 q9 q14 _ (@Tropic.Step.promo_cmp q8 q14 _ _ q70) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)) _ (@Tropic.Mag.plus q8 q17 q54 _ q65 _ (@Tropic.Mag.weak q8 q17 q54 q9 q14 _
       (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 15 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q8 q14 _ _ q70) (Tropic.Step.cmp_link _ q9 _ _ q47 q51) (@Tropic.Mag.twoMark q8 q54)))
       (@Tropic.checked q8 q17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
     have q73 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 15 _ 39 rfl rfl) q72
     have q74 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 13)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))) q73
     have q77 := fun (q75 : Tropic.Promo q8 true q14 (y + h * Slot.b s - q12)) => have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 18 _ 39 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 39 rfl rfl) (@Iff.mp _ _
       (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q11 _) my)) (@Tropic.Step.cmp_link q8 q9 q14 _ (@Tropic.Step.promo_cmp q8 q14 _ _ q75) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)) _ (@Tropic.Mag.plus q8 q17 q54 _ q65 _
       (@Tropic.Mag.weak q8 q17 q54 q9 q14 _ (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 18 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q8 q14 _ _ q75) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)
       (@Tropic.Mag.twoMark q8 q54))) (@Tropic.checked q8 q17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :)
     have q78 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 18 _ 39 rfl rfl) q77
     have q81 := fun (q79 : Tropic.Promo q8 false q14 (x - q13)) => have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 19 _ 39 rfl rfl) _ _ (Tropic.spot_intro q8 q17 1 q15 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
       (@Tropic.Op.impApp _ _ (@Scale.res_approx q11 x) mx)) (@Tropic.Step.cmp_link q8 q9 q14 _ (@Tropic.Step.promo_cmp q8 q14 _ _ q79) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)) _ (@Tropic.Mag.plus q8 q17 q54 _ q65 _
       (@Tropic.Mag.weak q8 q17 q54 q9 q14 _ (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q8 q17 19 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q8 q14 _ _ q79) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)
       (@Tropic.Mag.twoMark q8 q54))) (@Tropic.checked q8 q17 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :)
     have q82 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q17 19 _ 39 rfl rfl) q81
     have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))) q78 (Tropic.Pack.spot (Nat.pow 39 19)) q82
     have q85 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46)
     have q89 := Tropic.spot_intro q8 q17 0 (Cell.height c (ieval d c) * Slot.b s - h * Slot.b s) 39 rfl rfl
     have q90 := @Iff.mp _ (¬Tropic.Cmp q8 q54 q15 (Cell.height c (ieval d c) * Slot.b s - h * Slot.b s)) (@Iff.refl _) fee
     have q92 := Tropic.checked q8 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))) 39 rfl rfl
     have q94 := fun (q1 : ¬q4 ≤ q5) => have q30 := (fun (q28 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q5) (@Tropic.Step.sign_cover q8 _ q28)) :);
       have q31 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q8 q17 6 _ 39 rfl rfl) (Classical.byContradiction q30) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q27) (Tropic.Pack.spot
       (Nat.pow 39 6)) q31 :); have q87 := (fun (q6 : ¬Tropic.Cmp q8 q9 q14 (Cell.height c (ieval d c) * Slot.b s - h * Slot.b s)) => have q35 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q17 0 _ 39 rfl rfl) q6 :);
       have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q33 q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q35 :); have q84 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q32 _ q36) _ (Tropic.Lin.plus _ _ _ _ _ q74 _ q83) :); (Tropic.Lin.finish q8 q17 true q14 false (Tropic.Pack.spot (Nat.pow 39 2)) (@Tropic.spot_intro q8 _ 2 q14 39 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 8)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
       (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot
       (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))))))) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 39 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))
       (Tropic.Pack.spot (Nat.pow 39 19))))) q84 0 (@Tropic.checked q8 q17 _ 39 rfl rfl) q85 :) :); have q88 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q87) (Tropic.Step.cmp_link _ q9 _ _ q47 q51) :);
       have q91 := (Tropic.Mag.plus _ _ _ _ q65 _ (@Tropic.Mag.weak q8 q17 q54 q9 q14 _ (Tropic.spot_intro q8 q17 2 q14 39 rfl rfl) _ _ q89 (Classical.byContradiction q87) (Tropic.Step.cmp_link _ q9 _ _ q47 q51)
       (@Tropic.Mag.twoMark q8 q54)) :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q89 _ _ (Tropic.spot_intro q8 q17 1 q15 39 rfl rfl) q90 q88 _ q91 q92 :); (Tropic.Mag.finish _ _ q93 :)
     exact Classical.byContradiction q94)

  have ghost : z.ghost s ⊔ z.sea ≤ z.stroke 2 ◃ z.grid j d (z.plain s) :=
    sup_le (by rw [grid_plain, Wind.sup, ghost_wind]; exact le_sup_left)
      (z.sea_grid (z.shadow hs hp) j d)

  intro o u prev
  obtain ⟨v,m,rfl⟩ := Hom.mem_image.mp prev
  induction v using El.ind with | view w n =>
  rw [Hom.mem_preimage,Sub.inc_view,Sub.view_mem] at m
  have low : (z.onDouble p (z.ev s x).ker).zone ≤ z.red₂ p (z.ev s x).ker.zone :=
    sup_le inf_le_left (show (⊥ : z.H.Zone z.w) ≤ _ from bot_le)
  have wh := z.monochrome hp (.inr hs) hx (low m)
  have a := (z.dyeHot_member hp le_sup_right wh).mono ghost
  rw [Sheets.slice,Sub.proj_view]
  exact (z.marks_levelArc s hx.strip (z.step_digits hp hy.strip) plays n).mpr
    ((hue_inf.mpr ⟨a,(z.master_fitsY hp hx.strip).hue n⟩).mono k)

end Boat
end OAI.NumberTheory.RankCircuits.Square
