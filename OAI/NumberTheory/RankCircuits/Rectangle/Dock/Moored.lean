-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {s : Slot} (hp : z.Has p) (hs : z.Live s)

lemma beats_one (p) : z.Beats (p := p) (z.rhythm 1) (z.bar/4) := by
  convert z.beats_rhythm (p := p) 1 (by norm_num; (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                   let q5 := Tropic.Step.one q4
                                                   let q6 : (Tropic.Basis q4) := { base := 3, env := fun h => q5 }
                                                   have q7 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                   have q9 := Tropic.Step.cmp_link q4 (Scale.v q2.r) q2.bar q5 (And.left q7) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                   have q11 := fun (q1 : ¬Scale.Mod q2.G 1) => have q10 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) _ _ (Tropic.spot_intro q4 q6 0 q5 3 rfl rfl) q1 q9 _
                                                     (Tropic.Mag.zero q4 q6 (Scale.v q2.G)) (@Tropic.checked q4 q6 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q10 :)
                                                   exact Classical.byContradiction q11))
  simp

include hp hs

/-- One stroke absorbs a light untwist. -/
lemma stroke_one_ballast (a) {x} (m : z.buoy.Mod (z.load x)) :
    z.stroke 1 ◃ z.berth (p := p) s a ≤ z.ballast x ◃ z.berth s a := by
  refine z.gust_vs_ballast (fun c k => ?_)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := ask z p s
   let q3 := q2 * Mode.flag a
   let q4 := q3 + fare z p x
   let q5 := Cell.height c (ieval (rhythm z 1) c)
   let q6 := Cell.pitch c s
   let q7 := q5 * q6
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := z.toSettings
   let q11 := Scale.v q10.G
   let q12 := Tropic.Step.one q9
   let q13 := q10.bar
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q15 := q5 - q13 / 4
   have q16 := @Iff.mp _ (¬Tropic.Cmp q9 q11 q12 q15) (@Iff.refl _) (@beats_one qi1 z p c)
   let q18 := Tropic.Op.inv q9 4
   have q19 := Tropic.Op.flipMul q9 q13 q18 (q13 / 4) (Tropic.Op.divRow q9 q13 4)
   have q20 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 4)
   let q21 := (Slot.a s)⁻¹
   let q22 := slotCap z
   let q23 := HB.a (Slot.I s)
   let q24 := floorWide z
   have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q26 : (Hy ℝ) := hnatCast q10.n
   let q27 : (Tropic.Basis q9) := { base := 37, env := Tropic.fork q9 20 (Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q15) fun h => q12) (Tropic.fork q9 2 (fun h => q13) (Tropic.fork q9 3 (fun h =>
                                      q13 / 4) fun h => q5))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => Tropic.Op.sub q9 (Mode.flag a) q12) fun h => Mode.flag a) (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q21 q22) (Tropic.fork q9 8
                                      (fun h => q22) fun h => q21)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q2) fun h => q3) (Tropic.fork q9 12 (fun h => q6) (Tropic.fork q9 13 (fun h => q7) fun h => Slot.t s)))
                                      (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => HPrime.log p) (Tropic.fork q9 16 (fun h => Slot.t s * HPrime.log p) fun h => q23)) (Tropic.fork q9 18 (fun h => Tropic.Step.cost q9 q22)
                                      (Tropic.fork q9 19 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q9 (Scale.v (d z))))))) (Tropic.fork q9 31 (Tropic.fork q9 25 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => Scale.v (buoy z))
     fun h => Tropic.Step.cost q9 (Scale.v (buoy z))) (Tropic.fork q9 23 (fun h => q24) (Tropic.fork q9 24 (fun h => Tropic.Step.cost q9 q24) fun h => q18))) (Tropic.fork q9 28 (Tropic.fork q9 26 (fun h => Tropic.Op.inv q9 2)
     (Tropic.fork q9 27 (fun h => 1 / 2) fun h => Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.fork q9 29 (fun h => Tropic.Op.sub q9 (Slot.t s) q22) (Tropic.fork q9 30 (fun h => Tropic.Op.sub q9 q6 q23) fun h =>
     q2 - Slot.t s * HPrime.log p)))) (Tropic.fork q9 36 (Tropic.fork q9 33 (Tropic.fork q9 32 (fun h => Scale.v q10.h) fun h => Tropic.Step.cost q9 (Scale.v q10.h)) (Tropic.fork q9 34 (fun h => q11) (Tropic.fork q9 35 (fun h =>
     Tropic.Step.cost q9 q11) fun h => hintCast x * HPrime.log p / q26))) (Tropic.fork q9 39 (Tropic.fork q9 37 (fun h => q4) (Tropic.fork q9 38 (fun h => Tropic.Op.sub q9 q4 q7) fun h => hintCast x)) (Tropic.fork q9 40 (fun h =>
     hintCast x * HPrime.log p) (Tropic.fork q9 41 (fun h => Tropic.Op.inv q9 q26) fun h => hintCast x / q26))))) }
   have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q27 3 (q13 / 4) 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q19 q20)
   have q29 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q27 _ (@Tropic.Lin.radd q9 q27 q15 _ (@Tropic.spot_intro q9 q27 0 q15 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 3 (q13 / 4) 37 rfl rfl) q5 _
     (@Tropic.spot_intro q9 q27 4 q5 37 rfl rfl) (@Tropic.Op.subRow q9 q5 _))) 4
   have q30 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29)
   let q32 := Tropic.Step.two q9
   let q33 := Scale.v q10.u
   have q34 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q13 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q10))
   have q35 := Tropic.Step.cmp_link q9 (Scale.v q10.r) q13 q12 (@And.right _ _ (@Settings.on_r q10)) (Tropic.Step.cmp_z _ _ _ _ q34)
   have q36 := Tropic.spot_intro q9 q27 39 (hintCast x) 37 rfl rfl
   have q37 := Tropic.spot_intro q9 q27 15 (HPrime.log p) 37 rfl rfl
   have q38 := Tropic.spot_intro q9 q27 40 (hintCast x * HPrime.log p) 37 rfl rfl
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q27 q3 _ (@Tropic.spot_intro q9 q27 11 q3 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 36 _ 37 rfl rfl) q4 _ (@Tropic.spot_intro q9 q27 37 q4 37 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q9 q27 _ (@Tropic.Lin.radd q9 q27 _ _ (@Tropic.spot_intro q9 q27 38 _ 37 rfl rfl) q7 _ (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) q4 _ (@Tropic.spot_intro q9 q27 37 q4 37 rfl rfl) (@Tropic.Op.subRow q9 q4 q7)))
   have q44 := Tropic.spot_intro q9 q27 16 (Slot.t s * HPrime.log p) 37 rfl rfl
   have q46 := Tropic.spot_intro q9 q27 6 (Mode.flag a) 37 rfl rfl
   let q49 := Tropic.Step.zero q9
   have q51 := fun (q48 : Tropic.Good q9 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9 q49 q6) (@Cell.pitch_pos qi1 z p c s) (Tropic.Step.of_zero q9 q6 true q48)
   let q54 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v (buoy z)) q33) (Scale.v (d z))) q22) q24
   have q58 := Tropic.spot_intro q9 q27 14 (Slot.t s) 37 rfl rfl
   have q61 := fun (q59 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q49 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q59)
   have q63 := Tropic.spot_intro q9 q27 26 (Tropic.Op.inv q9 2) 37 rfl rfl
   have q64 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q65 := Tropic.Lin.rscale _ _ _ _ q63 _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q64
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q27 _ (@Tropic.Lin.rscale q9 q27 q18 _ (Tropic.spot_intro q9 q27 25 q18 37 rfl rfl) q12 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) 4 1 q20)) _ q65
   have q67 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q12 2) (Tropic.Op.oneRow q9)
   have q68 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q27 27 (1 / 2) 37 rfl rfl) _ _ q63 _ _ q67
   have q69 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q68 2) _ (@Tropic.Lin.rzTimes q9 q27 _ (@Tropic.Lin.radd q9 q27 _ _ (@Tropic.spot_intro q9 q27 28 _ 37 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro q9 q27 27 (1 / 2) 37 rfl rfl)
     (@Tropic.Op.subRow q9 _ _)) 2)
   have q70 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q66 _ q69)
   have q72 := Tropic.spot_intro q9 q27 28 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 37 rfl rfl
   have q73 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q74 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q72 q73) 2
   have q77 := fun (q62 : ¬Tropic.Promo q9 true q18 (HPrime.log p)) => have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q62) 2 :);
     have q75 := (Tropic.Lin.plus _ _ _ _ _ q70 _ (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) :); (Tropic.Lin.finish q9 q27 true q18 true (Tropic.Pack.spot (Nat.pow 37 25)) (Tropic.spot_intro q9 q27 25 q18 37 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 25)) 4)
                                                                                               (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                               (Nat.pow 37 26)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                               (Nat.pow 37 26)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 28)) (Tropic.Pack.spot
                                                                                               (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 27)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 37 15))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 28))) 2))) q75 3
                                                                                               (@Tropic.checked q9 q27 _ 37 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q20) :)
   have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
   have q81 := fun (q79 : Tropic.Good q9 false false q18) => Tropic.Op.scalePos _ _ _ _ q20 (Tropic.Step.of_zero _ _ true q79)
   have q82 := Tropic.Step.prod_nz q9 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl q61 (Tropic.Step.cmp_link _ q32 _ _ q78 q81)
   have q83 := Tropic.Mag.ofMul _ _ _ _ q58 _ _ q37 _ _ q44 rfl q82
   have q88 := fun (q84 : Tropic.Good q9 false false q23) => have q85 := (Iff.mpr (Tropic.Step.inv_good q9 q23 q21 rfl false false) q84 :); have q86 := (Iff.mp (Tropic.Step.inv_good q9 q23 q21 rfl true true)
     (Tropic.Step.of_zero q9 q21 true q85) :); (@Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 q49 q23) (HB.a_pos (Slot.I s)) q86 :)
   have q89 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q27 17 q23 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 9 q21 37 rfl rfl) rfl q88
   have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q83) _ (Tropic.Mag.ofUnit _ _ q54 _ q89)
   have q91 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q54 _ q22 (@Tropic.Mag.leftMark q9 q54 _ q24 (@Tropic.Mag.rootMark q9 q54)))
   have q92 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q10 p) hp) (Tropic.Step.cmp_link _ q32 _ _ q78 q81) (Tropic.Mag.rightMark _ _ _ _ q91)
   have q93 := Tropic.spot_intro q9 q27 18 (Tropic.Step.cost q9 q22) 37 rfl rfl
   have q94 := Tropic.Mag.marked _ _ _ _ _ q93 (@Tropic.Mag.rightMark q9 q54 _ q22 (@Tropic.Mag.leftMark q9 q54 _ q24 (@Tropic.Mag.rootMark q9 q54)))
   have q95 := Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.times _ _ _ _ q94 2)
   have q97 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q22 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q98 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) _ _ q93 (Tropic.Step.cost_lb q9 q22) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q54)
   have q110 := Tropic.spot_intro q9 q27 5 (Tropic.Op.sub q9 (Mode.flag a) q12) 37 rfl rfl
   have q111 := @Iff.mp (Mode.flag a ≤ 1) (Tropic.Good q9 true true (Tropic.Op.sub q9 (Mode.flag a) q12)) (Tropic.Op.leSub q9 (Mode.flag a) q12) (And.right (flag_le a))
   have q112 := Tropic.Lin.ofGood _ _ _ (Mode.flag a) _ _ _ q110 q111
   have q129 := Tropic.spot_intro q9 q27 29 (Tropic.Op.sub q9 (Slot.t s) q22) 37 rfl rfl
   have q130 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q22)) (Tropic.Op.leSub q9 (Slot.t s) q22) (And.right (@And.right _ _ hs))
   have q131 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q129 q130
   have q135 := fun (q127 : ¬Tropic.Cmp q9 q32 (Slot.t s) q22) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) q127 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 8))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q27 _ _ _ (@Tropic.Lin.radd q9 q27 _ _
     (@Tropic.spot_intro q9 q27 29 _ 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) _ _ q58 (@Tropic.Op.subRow q9 _ q22))) _ q132 :);
     (Tropic.Lin.finish q9 q27 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 37 14)) q58 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 29)) (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 29))))) q133 0 (@Tropic.checked q9 q27 _ 37 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q9 q49 (Slot.t s)) (Slot.t_pos s)) :)
   have q136 := Tropic.Mag.weak _ _ _ _ _ _ q58 _ _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) (Classical.byContradiction q135) q61 (Tropic.Mag.twoMark q9 q54)
   have q138 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q9 q27 _ (@Tropic.Lin.radd q9 q27 _ _ (@Tropic.spot_intro q9 q27 30 _ 37 rfl rfl) q23 _ (Tropic.spot_intro q9 q27 17 q23 37 rfl rfl) q6 _
     (Tropic.spot_intro q9 q27 12 q6 37 rfl rfl) (@Tropic.Op.subRow q9 q6 q23)))
   have q142 := fun (q140 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q6 q23)) => Iff.mp (Tropic.Op.ltNot q9 q23 q6) (And.left (@Cell.Lit.pitch qi1 _ _ _ _ k hs)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q6 q23)
     (@Tropic.Step.sign_cover q9 _ q140))
   have q143 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q9 q27 30 _ 37 rfl rfl) (Classical.byContradiction q142)
   have q146 := fun (q137 : ¬Tropic.Cmp q9 q32 q23 q6) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q27 12 q6 37 rfl rfl) q137 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 12))) q139 (Tropic.Pack.spot (Nat.pow 37 30)) q143 :); (Tropic.Lin.finish q9 q27 true q23 true (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.spot_intro q9 q27 17 q23 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 30)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))) (Tropic.Pack.spot (Nat.pow 37 30)))) (Tropic.Lin.plus _ _ _ _ _ q138 _ q144) 0
                                                                           (@Tropic.checked q9 q27 _ 37 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q49 q23) (HB.a_pos (Slot.I s))) :)
   have q147 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q27 17 q23 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 12 q6 37 rfl rfl) (Classical.byContradiction q146) q88 (Tropic.Mag.twoMark q9 q54)
   have q150 := Tropic.spot_intro q9 q27 7 (Tropic.Op.sub q9 q21 q22) 37 rfl rfl
   have q151 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q21 q22)) (Tropic.Op.leSub q9 q21 q22) (And.left (@And.right _ _ hs))
   have q156 := fun (q154 : Tropic.Good q9 true true q21) => @Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 q49 q23) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q9 q23 q21 rfl true true) q154)
   have q158 := fun (q148 : ¬Tropic.Cmp q9 q32 q21 q22) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) q148 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 8))) q149 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q150 q151) :); have q153 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q27 _ q21 _ (@Tropic.Lin.radd q9 q27 _ _
     (@Tropic.spot_intro q9 q27 7 _ 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) q21 _ (Tropic.spot_intro q9 q27 9 q21 37 rfl rfl) (@Tropic.Op.subRow q9 q21 q22))) _ q152 :);
     (Tropic.Lin.finish q9 q27 true q21 true (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q9 q27 9 q21 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot
        (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 7))))) q153 0
        (@Tropic.checked q9 q27 _ 37 rfl rfl) q156 :)
   have q161 := fun (q159 : Tropic.Good q9 false false q21) => @Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 q49 q23) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q9 q23 q21 rfl true true)
     (@Tropic.Step.of_zero q9 q21 _ q159))
   have q162 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q27 9 q21 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) (Classical.byContradiction q158) q161 (Tropic.Mag.twoMark q9 q54)
   have q166 := Tropic.spot_intro q9 q27 19 (Scale.v (d z)) 37 rfl rfl
   have q167 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl)
   have q168 := Tropic.spot_intro q9 q27 20 (Tropic.Step.cost q9 (Scale.v (d z))) 37 rfl rfl
   have q169 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q54 _ q22 (@Tropic.Mag.leftMark q9 q54 _ q24 (@Tropic.Mag.rootMark q9 q54)))
   have q170 := @Iff.mp _ (¬Tropic.Cmp q9 q24 (Scale.v (d z)) q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q171 := Tropic.Mag.weak _ _ _ q32 _ _ q166 _ _ q168 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q170) (Tropic.Mag.twoMark q9 q54)
   have q172 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q168 q169) _ q171
   have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q167) _ q172
   have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q166 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d z))) q35 _ q173 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q175 := Tropic.spot_intro q9 q27 21 (Scale.v (buoy z)) 37 rfl rfl
   have q176 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q27 22 _ 37 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q91)
   have q177 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (d z)) (Scale.v (buoy z)) q12) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
   have q178 := Tropic.Mag.weak _ _ _ q32 _ _ q175 _ _ (@Tropic.spot_intro q9 q27 22 _ 37 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v (buoy z))) (Tropic.Step.cmp_z _ _ _ _ q177) (Tropic.Mag.twoMark q9 q54)
   have q179 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q167) _ (Tropic.Mag.plus _ _ _ _ q176 _ q178)
   have q180 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q175 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))) q35 _ q179 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q182 := @Iff.mp _ (¬Tropic.Cmp q9 q22 q24 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q183 := Tropic.spot_intro q9 q27 24 (Tropic.Step.cost q9 q24) 37 rfl rfl
   have q184 := Tropic.Mag.marked _ _ _ _ _ q183 (@Tropic.Mag.rightMark q9 q54 _ q24 (@Tropic.Mag.rootMark q9 q54))
   have q185 := @Iff.mp _ (¬Tropic.Cmp q9 q33 q24 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q186 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q27 23 q24 37 rfl rfl) _ _ q183 (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q185) (Tropic.Mag.twoMark q9 q54)
   have q187 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q167) _ (Tropic.Mag.plus _ _ _ _ q184 _ q186)
   have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 23 q24 37 rfl rfl) q182 q35 _ q187 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   let q201 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q11 q22) q24) (Scale.v (d z))) (Scale.v (buoy z))) (Scale.v q10.r)) (Scale.v q10.h)
   have q205 := Tropic.Mag.strong _ _ q201 _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q35
   have q206 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q201 _ _ (@Tropic.Mag.leftMark q9 q201 _ _ (@Tropic.Mag.rootMark q9 q201)))
   have q207 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q206)
   have q208 := Tropic.Mag.marked _ _ _ _ _ q93 (Tropic.Mag.rightMark _ _ _ _ q207)
   have q209 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q201 _ q89) _ q208
   have q211 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) _ _ q93 (Tropic.Step.cost_lb q9 q22) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q201)
   have q216 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q201 _ q167) _ (@Tropic.Mag.plus q9 q27 q201 _ (@Tropic.Mag.marked q9 q27 q201 q24 _ q183 (@Tropic.Mag.rightMark q9 q201 _ q24 (Tropic.Mag.leftMark _ _ _ _ q206))) _
     (@Tropic.Mag.weak q9 q27 q201 q32 q24 _ (Tropic.spot_intro q9 q27 23 q24 37 rfl rfl) _ _ q183 (Tropic.Step.cost_lb q9 q24) (Tropic.Step.cmp_z _ _ _ _ q185) (Tropic.Mag.twoMark q9 q201)))
   have q217 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 23 q24 37 rfl rfl) q182 q35 _ q216 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q218 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q201 _ q167) _ (@Tropic.Mag.plus q9 q27 q201 _ (@Tropic.Mag.marked q9 q27 q201 _ _ q168 (@Tropic.Mag.rightMark q9 q201 _ _ q206)) _
     (@Tropic.Mag.weak q9 q27 q201 q32 _ _ q166 _ _ q168 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q170) (Tropic.Mag.twoMark q9 q201)))
   have q219 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q166 q170 q35 _ q218 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q221 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q201 _ _ (@Tropic.Mag.leftMark q9 q201 _ _ (@Tropic.Mag.rootMark q9 q201)))
   have q222 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q27 22 _ 37 rfl rfl) q221
   have q223 := Tropic.Mag.plus _ _ _ _ q222 _ (@Tropic.Mag.weak q9 q27 q201 q32 _ _ q175 _ _ (@Tropic.spot_intro q9 q27 22 _ 37 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v (buoy z))) (Tropic.Step.cmp_z _ _ _ _ q177)
     (Tropic.Mag.twoMark q9 q201))
   have q224 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q201 _ q167) _ q223
   have q225 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q175 q177 q35 _ q224 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q226 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) (@And.right _ _ (@Settings.on_r q10)) (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.rightMark q9 q201 _ _
     (@Tropic.Mag.leftMark q9 q201 _ _ (@Tropic.Mag.rootMark q9 q201)))
   have q227 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q35 _ q226
     (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q229 := Tropic.spot_intro q9 q27 32 (Scale.v q10.h) 37 rfl rfl
   have q230 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q27 33 _ 37 rfl rfl) (@Tropic.Mag.rightMark q9 q201 _ _ (@Tropic.Mag.rootMark q9 q201))
   have q231 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q10.r) (Scale.v q10.h) q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q10))
   have q232 := Tropic.Mag.weak _ _ _ q32 _ _ q229 _ _ (@Tropic.spot_intro q9 q27 33 _ 37 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v q10.h)) (Tropic.Step.cmp_z _ _ _ _ q231) (Tropic.Mag.twoMark q9 q201)
   have q233 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q201 _ q167) _ (Tropic.Mag.plus _ _ _ _ q230 _ q232)
   have q234 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q229 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q10))) q35 _ q233 (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q235 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q27 35 _ 37 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q207)
   have q236 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q10.h) q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q10))
   have q237 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q27 34 q11 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 35 _ 37 rfl rfl) (Tropic.Step.cost_lb q9 q11) (Tropic.Step.cmp_z _ _ _ _ q236) (Tropic.Mag.twoMark q9 q201)
   have q238 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q201 _ q167) _ (Tropic.Mag.plus _ _ _ _ q235 _ q237)
   have q239 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 34 q11 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q10))) q35 _ q238
     (@Tropic.checked q9 q27 _ 37 rfl rfl)
   have q250 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 1) c)
   have q253 := fun (q251 : ¬Tropic.Good q9 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q9 true true q6) (Tropic.Op.ltNot q9 q49 q6) (@Cell.pitch_pos qi1 z p c s) (Tropic.Step.sign_cover _ _ q251)
   have q254 := Tropic.Step.prod_sign q9 q5 q6 q7 rfl false false q250 (Classical.byContradiction q253)
   have q269 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q10.sharp) q26 (hnatCast q10.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q10))
   have q271 := fun (q268 : Tropic.Good q9 false false (Tropic.Op.inv q9 q26)) => have q270 := (Iff.mp (@Tropic.Step.inv_good q9 q26 _ rfl _ _) q268 :); (Tropic.Step.cmp_z _ _ _ _ q269 q270 :)
   have q289 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q10)))
   have q290 := @Iff.mp (0 < q13) (¬Tropic.Good q9 true true q13) (Tropic.Op.ltNot q9 q49 q13) q289
   have q295 := Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q35
   have q298 := fun (q1 : ¬q4 ≤ q7) => have q246 := (fun (q244 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q4 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q4 q7) (@Tropic.Step.sign_cover q9 _ q244)) :);
     have q247 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q9 q27 38 _ 37 rfl rfl) (Classical.byContradiction q246) :); have q283 := (fun (q31 : Tropic.Cmp q9 q32 q13 q5) => have q47 := (Tropic.Step.cmp_link _ _ _ _ q31
     (Tropic.Step.cmp_z _ _ _ _ q34) :); have q55 := (Tropic.Mag.ofUnit _ _ q54 _ (@Tropic.Mag.negUnit q9 q27 _ (@Tropic.Mag.ofMul q9 q27 q5 _ (Tropic.spot_intro q9 q27 4 q5 37 rfl rfl) q6 _ (@Tropic.spot_intro q9 q27 12 q6 37 rfl rfl) q7 _
     (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) rfl (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51))) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 4 q5 37 rfl rfl) q31
     (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q9 q54) :); have q100 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q98 2) _ q99 :); have q202 := (Tropic.Mag.ofUnit _ _ q201 _ (@Tropic.Mag.negUnit q9 q27 _
     (@Tropic.Mag.ofMul q9 q27 q5 _ (Tropic.spot_intro q9 q27 4 q5 37 rfl rfl) q6 _ (Tropic.spot_intro q9 q27 12 q6 37 rfl rfl) q7 _ (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) rfl (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51))) :);
     have q241 := (fun (q42 : Tropic.Cmp q9 q32 q7 q3) => have q52 := (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) :); have q53 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q9 q27 10 q2 37 rfl rfl) _ _ q46 _ _ (Tropic.spot_intro q9 q27 11 q3 37 rfl rfl) rfl q52 :); have q56 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q53) _ q55 :); have q57 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 q27 _ _ (@Tropic.Mag.negUnit q9 q27 _ (@Tropic.Mag.ofOne q9 q27 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl)))) _ q56 :); have q96 := (Tropic.Mag.plus _ _ _ _ q57 _ (Tropic.Mag.plus _ _ _ _ q90 _ q95) :);
     have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 11 q3 37 rfl rfl) q42 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) (Tropic.Mag.twoMark q9 q54) :); have q105 := (fun
     (q102 : Tropic.Good q9 false false q2) => have q103 := (Tropic.Step.prod_left q9 q2 (Mode.flag a) q3 rfl q102 :); (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) q103 :) :); have q119 := (fun
     (q115 : Tropic.Good q9 true true (Mode.flag a)) => have q116 := (Tropic.Step.sign_zero q9 (Mode.flag a) (And.left (flag_le a)) q115 :); have q117 := (Tropic.Step.prod_right q9 q2 (Mode.flag a) q3 rfl q116 :);
     (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) q117 :) :); have q121 := (fun (q108 : ¬Tropic.Cmp q9 q32 (Mode.flag a) q12) => have q109 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) q108 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))) q112 :);
     have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q27 _ _ _ (@Tropic.Lin.radd q9 q27 _ _ (@Tropic.spot_intro q9 q27 5 _ 37 rfl rfl) q12 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q46
     (@Tropic.Op.subRow q9 _ q12))) _ q113 :); (Tropic.Lin.finish q9 q27 true (Mode.flag a) true (Tropic.Pack.spot (Nat.pow 37 6)) q46 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot
     (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) q114 0
     (@Tropic.checked q9 q27 _ 37 rfl rfl) q119 :) :); have q125 := (fun (q122 : Tropic.Good q9 false false (Mode.flag a)) => have q123 := (Tropic.Step.prod_right q9 q2 (Mode.flag a) q3 rfl q122 :); (Tropic.Step.cmp_link _ _ _ _ q42
     (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) q123 :) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ q46 _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) (Classical.byContradiction q121) q125 (Tropic.Mag.twoMark q9 q54) :);
     have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q126 _ q136) _ (Tropic.Mag.plus _ _ _ _ q147 _ q162) :); have q190 := (fun (q45 : Tropic.Cmp q9 q32 q2 (Slot.t s * HPrime.log p)) =>
     have q106 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q27 10 q2 37 rfl rfl) _ _ q44 q45 q105 (Tropic.Mag.twoMark q9 q54) :); have q107 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q101 _ q106) :);
     have q164 := (Tropic.Mag.plus _ _ _ _ q96 _ (Tropic.Mag.plus _ _ _ _ q107 _ q163) :); have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q35 _ q164 (@Tropic.checked q9 q27 _ 37 rfl rfl) :); have q181 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q174) q180 :);
     have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q181 q188) (@Tropic.Mag.forceOut q9 q27 q54 q24 q12 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q166 q170 q35 _ q173 (@Tropic.checked q9 q27 _ 37 rfl rfl)) :);
     (Tropic.Mag.finish _ _ q189 :) :); have q197 := (fun (q193 : Tropic.Good q9 true true q2) => have q194 := (Tropic.Step.sign_zero q9 q2 (ask_nonneg z s p) q193 :); have q195 := (Tropic.Step.prod_left q9 q2 (Mode.flag a) q3 rfl q194 :);
     (Tropic.Step.cmp_link _ _ _ _ q42 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) q195 :) :); have q199 := (fun (q43 : ¬Tropic.Promo q9 true q2 (q2 - Slot.t s * HPrime.log p)) => have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q44 q190) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))) (@Tropic.Lin.ofNotPromo q9 q27 q2 _ _ _ (@Tropic.spot_intro q9 q27 31 _ 37 rfl rfl) q43) :);
     have q192 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q27 _ q2 _ (@Tropic.Lin.radd q9 q27 _ _ (@Tropic.spot_intro q9 q27 31 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 16 _ 37 rfl rfl) q2 _
     (Tropic.spot_intro q9 q27 10 q2 37 rfl rfl) (@Tropic.Op.subRow q9 q2 _))) _ q191 :); (Tropic.Lin.finish q9 q27 true q2 true (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.spot_intro q9 q27 10 q2 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 31)) (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 31))))) q192 0 (@Tropic.checked q9 q27 _ 37 rfl rfl) q197 :) :); have q200 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q199) :); have q203 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q201 _ q53) _ q202 :); have q204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q27 _ _ (@Tropic.Mag.negUnit q9 q27 _ q167)) _ q203 :); have q210 := (Tropic.Mag.plus _ _ _ _ q204 _
     (Tropic.Mag.plus _ _ _ _ q205 _ q209) :); have q212 := (Tropic.Mag.plus _ _ _ _ q211 _ (@Tropic.Mag.plus q9 q27 q201 _ (@Tropic.Mag.weak q9 q27 q201 q32 q13 _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) q5 _
     (Tropic.spot_intro q9 q27 4 q5 37 rfl rfl) q31 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q9 q201)) _ (@Tropic.Mag.weak q9 q27 q201 q32 q7 _ (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) q3 _
     (Tropic.spot_intro q9 q27 11 q3 37 rfl rfl) q42 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) (Tropic.Mag.twoMark q9 q201))) :); have q213 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q27 q201 _
     (@Tropic.Mag.weak q9 q27 q201 q32 q2 _ (Tropic.spot_intro q9 q27 10 q2 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 31 _ 37 rfl rfl) q200 q105 (Tropic.Mag.twoMark q9 q201)) _ (@Tropic.Mag.weak q9 q27 q201 q32 _ _ q46 q12 _
     (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) (Classical.byContradiction q121) q125 (Tropic.Mag.twoMark q9 q201))) _ (@Tropic.Mag.plus q9 q27 q201 _ (@Tropic.Mag.weak q9 q27 q201 q32 q23 _
     (Tropic.spot_intro q9 q27 17 q23 37 rfl rfl) q6 _ (Tropic.spot_intro q9 q27 12 q6 37 rfl rfl) (Classical.byContradiction q146) q88 (Tropic.Mag.twoMark q9 q201)) _ (@Tropic.Mag.weak q9 q27 q201 q32 q21 _
     (Tropic.spot_intro q9 q27 9 q21 37 rfl rfl) q22 _ (Tropic.spot_intro q9 q27 8 q22 37 rfl rfl) (Classical.byContradiction q158) q161 (Tropic.Mag.twoMark q9 q201))) :); have q214 := (Tropic.Mag.plus _ _ _ _ q210 _
     (Tropic.Mag.plus _ _ _ _ q212 _ q213) :); have q215 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q27 31 _ 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx z p hp s))
     (Tropic.Step.cmp_link _ q32 _ _ q200 q105) _ q214 (@Tropic.checked q9 q27 _ 37 rfl rfl) :); have q220 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q215 q217) q219 :); have q228 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q220 q225) q227 :); have q240 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q228 q234) q239 :); (Tropic.Mag.finish _ _ q240 :) :); have q242 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q9 q27 11 q3 37 rfl rfl) q241 :); have q243 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) q242 :); have q256 := (fun
     (q249 : Tropic.Good q9 true true q7) => Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51 (Tropic.Step.sign_zero _ _ q254 q249) :); have q258 := (fun (q40 : ¬Tropic.Promo q9 true q7 (hintCast x * HPrime.log p / q26)) =>
     have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36))) (@Tropic.Lin.ofNotPromo q9 q27 q7 _ _ _ (@Tropic.spot_intro q9 q27 36 _ 37 rfl rfl) q40) (Tropic.Pack.spot (Nat.pow 37 38)) q247 :);
     (Tropic.Lin.finish q9 q27 true q7 true (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 38)) (Tropic.Pack.spot (Nat.pow 37 13)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 37)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 36))) (Tropic.Pack.spot (Nat.pow 37 38))))
     (Tropic.Lin.plus _ _ _ _ _ q243 _ q248) 0 (@Tropic.checked q9 q27 _ 37 rfl rfl) q256 :) :); have q259 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q258) :); have q261 := (fun (q39 : Tropic.Good q9 false false
     (hintCast x * HPrime.log p)) => Tropic.Step.cmp_link _ q32 _ _ q259 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) (@Tropic.Step.prod_left q9 _ _ _ (@Tropic.Op.divRow q9 _ q26) q39) :);
     have q262 := (Tropic.Mag.ofMul _ _ _ _ q36 _ _ q37 _ _ q38 rfl q261 :); have q263 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q54 _ q262) _ (@Tropic.Mag.ofUnit q9 q27 q54 _ (@Tropic.Mag.ofMul q9 q27 _ _ q38 _ _
     (@Tropic.spot_intro q9 q27 41 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 36 _ 37 rfl rfl) (@Tropic.Op.divRow q9 _ q26) (@Tropic.Step.cmp_link q9 q32 q7 _ q259 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51)))) :);
     have q264 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q27 _ _ (@Tropic.Mag.negUnit q9 q27 _ (@Tropic.Mag.ofOne q9 q27 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl)))) _ q263 :); have q267 := (fun
     (q265 : Tropic.Good q9 false false (hintCast x)) => Tropic.Step.cmp_link _ q32 _ _ q259 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) (@Tropic.Step.prod_left q9 _ _ _ (@Tropic.Op.divRow q9 _ q26)
     (@Tropic.Step.prod_left q9 _ _ _ rfl q265)) :); have q272 := (Tropic.Step.prod_nz q9 (hintCast x) (Tropic.Op.inv q9 q26) (hintCast x / q26) (Tropic.Op.divRow q9 (hintCast x) q26) q267 q271 :);
     have q273 := (Tropic.Mag.ofMul _ _ _ _ q36 _ _ (@Tropic.spot_intro q9 q27 41 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 42 _ 37 rfl rfl) (Tropic.Op.divRow q9 (hintCast x) q26) q272 :); have q274 := (Tropic.Mag.ofUnit _ _ q54 _
     (Tropic.Mag.negUnit _ _ _ q273) :); have q275 := (Tropic.Mag.plus _ _ _ _ q274 _ (@Tropic.Mag.weak q9 q27 q54 _ _ _ (@Tropic.spot_intro q9 q27 42 _ 37 rfl rfl) q12 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) m q272
     (Tropic.Mag.leftMark _ _ _ _ q91)) :); have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q27 q54 _ q55 _ (Tropic.Mag.ofUnit _ _ q54 _ q89)) _ q275 :); have q277 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q27 q54 _ q99 _
     (@Tropic.Mag.weak q9 q27 q54 q32 q7 _ (Tropic.spot_intro q9 q27 13 q7 37 rfl rfl) _ _ (@Tropic.spot_intro q9 q27 36 _ 37 rfl rfl) q259 (Tropic.Step.prod_nz q9 q5 q6 q7 rfl q47 q51) (Tropic.Mag.twoMark q9 q54))) _
     (Tropic.Mag.plus _ _ _ _ q147 _ q162) :); have q278 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q27 q54 _ q92 _ (@Tropic.Mag.plus q9 q27 q54 _ q94 _ q98)) _ q277 :); have q279 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q264 _ q276) _ q278 :); have q280 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@gaps_buoy z))) q35 _ q279 (@Tropic.checked q9 q27 _ 37 rfl rfl) :); have q281 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q280 q174) q180 :); have q282 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q281 q188) (@Tropic.Mag.forceOut q9 q27 q54 q24 q12 _ (Tropic.spot_intro q9 q27 1 q12 37 rfl rfl) _ _ q166 q170 q35 _ q173 (@Tropic.checked q9 q27 _ 37 rfl rfl)) :); (Tropic.Mag.finish _ _ q282 :) :);
     have q284 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q27 4 q5 37 rfl rfl) q283 :); have q285 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))) q284 4 :); have q292 := (fun
     (q17 : ¬Tropic.Promo q9 false q13 q15) => have q286 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q27 0 q15 37 rfl rfl) q17 :); have q287 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) q286 4 :);
     have q288 := (Tropic.Lin.plus _ _ _ _ _ q30 _ (Tropic.Lin.plus _ _ _ _ _ q285 _ q287) :); (Tropic.Lin.finish q9 q27 true q13 true (Tropic.Pack.spot (Nat.pow 37 2)) (@Tropic.spot_intro q9 _ 2 q13 37 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 3)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 2)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 4))) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 4))) q288 0 (@Tropic.checked q9 q27 _ 37 rfl rfl) q290 :) :); have q293 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q292) :);
     have q294 := (Tropic.Step.cmp_link _ q32 _ _ q293 (Tropic.Step.cmp_z _ _ _ _ q34) :); have q296 := (Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q9 q27 2 q13 37 rfl rfl) _ _ (Tropic.spot_intro q9 q27 0 q15 37 rfl rfl) q293
     (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q9 q11) :); have q297 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 37 rfl rfl) q16 q294 _
     (Tropic.Mag.plus _ _ _ _ q295 _ q296) (@Tropic.checked q9 q27 _ 37 rfl rfl) :); (Tropic.Mag.finish _ _ q297 :)
   exact Classical.byContradiction q298)

lemma one_inward {a b} (ha : z.Light a) (hb : z.Light b) :
    z.stroke 1 ◃ z.berth (p := p) s a ≤ z.berth s b := by
  refine ((z.stroke 1).mono (z.berth_high s a)).trans (le_trans ?_ (z.berth_low s b))
  rw [Wind.swap,Wind.le_left,←Wind.mul,←z.ballast_neg,←z.ballast_add]
  exact z.stroke_one_ballast hp hs _ (by
    rw [z.load_add]
    unfold load
    rw [neg_sub,load_sub_cast,cast_fullBill]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hintCast (hnatCast (sepBill z s p))
     let q3 : (Hy ℝ) := hintCast (hnatCast (ratioBill z s))
     let q4 : (Hy ℝ) := hintCast (Mode.shift a)
     let q5 := q2 + q3 - q4
     let q6 := z.toSettings
     let q7 : (Hy ℝ) := hnatCast q6.n
     let q8 := q5 / q7
     let q9 := hintCast (Mode.shift b) / q7
     let q10 := q8 + q9
     have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q12 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
     let q13 := Tropic.Step.two q12
     let q14 := Tropic.Step.one q12
     have q15 := @Iff.mp _ (¬Tropic.Cmp q12 q13 (Scale.v q6.G) q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q6))
     let q16 := Scale.v q6.sharp
     have q17 := Tropic.Step.cmp_link q12 q16 (Scale.v q6.G) q14 (@And.right _ _ (@And.right _ _ (@Settings.on_G q6))) (Tropic.Step.cmp_z _ _ _ _ q15)
     have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q20 := Tropic.Op.inv q12 2
     let q21 := HPrime.log p
     let q22 := q2 * q21
     let q23 := q22 / q7
     let q24 := Slot.t s + 1 / q7
     let q25 := 2 * q24
     let q26 := NF.diff z.k p + q21
     let q27 := Tropic.Op.inv q12 q7
     let q28 := NF.rd z.k
     let q29 := Scale.v (buoy z)
     let q30 := Scale.v q6.h
     let q31 := Tropic.Op.sub q12 (NF.diff z.k p) q28
     let q32 := slotCap z
     let q33 := Tropic.Op.sub q12 (Slot.t s) q32
     let q34 := floorWide z
     let q35 := Tropic.Op.sub q12 q32 q14
     let q36 := Tropic.Op.sub q12 (HB.b (Slot.I s)) q32
     let q37 := HB.a (Slot.I s)
     let q38 := Tropic.Op.sub q12 (HB.b (Slot.I s)) q37
     let q39 := Tropic.Op.sub q12 (HB.b (Slot.I s)) (2 * Slot.a s)
     let q40 := q3 / q7
     let q41 := Tropic.Op.sub q12 q40 q24
     let q42 : (Tropic.Basis q12) := { base := 63, env := Tropic.fork q12 25 (Tropic.fork q12 12 (Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q14) (Tropic.fork q12 1 (fun h => q10) fun h => q9)) (Tropic.fork q12 3
                                         (fun h => q8) (Tropic.fork q12 4 (fun h => 1 / 2) fun h => q20))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => Tropic.Op.sub q12 (1 / 2) q21) (Tropic.fork q12 7 (fun h => q21) fun h =>
                                         Tropic.Op.sub q12 q23 (q25 * q26))) (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q25 * q26) fun h => q23) (Tropic.fork q12 11 (fun h => hnatCast q6.T ^ 4) fun h => q7)))) (Tropic.fork q12 18
                                         (Tropic.fork q12 15 (Tropic.fork q12 13 (fun h => q27) (Tropic.fork q12 14 (fun h => q5) fun h => q2)) (Tropic.fork q12 16 (fun h => q22) (Tropic.fork q12 17 (fun h => q25) fun h => q26)))
                                         (Tropic.fork q12 21 (Tropic.fork q12 19 (fun h => hnatCast q6.T) (Tropic.fork q12 20 (fun h => q28) fun h => Scale.v (d z))) (Tropic.fork q12 23 (Tropic.fork q12 22 (fun h => Tropic.Step.cost q12
                                         (Scale.v (d z))) fun h => q29) (Tropic.fork q12 24 (fun h => Tropic.Step.cost q12 q29) fun h => q6.bar))))) (Tropic.fork q12 38 (Tropic.fork q12 31 (Tropic.fork q12 28 (Tropic.fork q12 26 (fun h =>
       q30) (Tropic.fork q12 27 (fun h => Tropic.Step.cost q12 q30) fun h => Scale.v q6.G)) (Tropic.fork q12 29 (fun h => NF.diff z.k p) (Tropic.fork q12 30 (fun h => q31) fun h => q33))) (Tropic.fork q12 34 (Tropic.fork q12 32 (fun h =>
       q32) (Tropic.fork q12 33 (fun h => Slot.t s) fun h => Tropic.Step.cost q12 q32)) (Tropic.fork q12 36 (Tropic.fork q12 35 (fun h => q34) fun h => Tropic.Step.cost q12 q34) (Tropic.fork q12 37 (fun h => 1 / q7) fun h => q24))))
       (Tropic.fork q12 45 (Tropic.fork q12 41 (Tropic.fork q12 39 (fun h => q35) (Tropic.fork q12 40 (fun h => q36) fun h => HB.b (Slot.I s))) (Tropic.fork q12 43 (Tropic.fork q12 42 (fun h => q38) fun h => q37) (Tropic.fork q12 44
       (fun h => 2 * Slot.a s) fun h => q39))) (Tropic.fork q12 48 (Tropic.fork q12 46 (fun h => q3) (Tropic.fork q12 47 (fun h => q40) fun h => Tropic.Op.sub q12 (Slot.t s) q40)) (Tropic.fork q12 50 (Tropic.fork q12 49 (fun h => q41)
       fun h => q2 + q3) (Tropic.fork q12 51 (fun h => q4) fun h => q4 / q7))))) }
     have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 2 q9 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q10)
     have q44 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzNeg _ _ _ q43)
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q2 _ (@Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q3 _ (@Tropic.spot_intro q12 q42 46 q3 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 50 _ 63 rfl rfl) rfl)) _ (@Tropic.Lin.radd q12 q42 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q4 _ (Tropic.spot_intro q12 q42 51 q4 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 50 _ 63 rfl rfl)
       (@Tropic.Op.subRow q12 _ q4))
     have q57 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q14 2) (Tropic.Op.oneRow q12)
     have q58 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q42 4 (1 / 2) 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 5 q20 63 rfl rfl) _ _ q57
     have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.radd q12 q42 _ _ (@Tropic.spot_intro q12 q42 6 _ 63 rfl rfl) q21 _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 4 (1 / 2) 63 rfl rfl)
       (@Tropic.Op.subRow q12 _ q21))
     have q61 := Tropic.spot_intro q12 q42 6 (Tropic.Op.sub q12 (1 / 2) q21) 63 rfl rfl
     have q62 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (1 / 2) q21)) (Tropic.Op.leSub q12 (1 / 2) q21) (And.left (HPrime.log_bounds p))
     have q65 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
     have q67 := fun (q56 : ¬Tropic.Promo q12 true q20 q21) => have q60 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q56 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 7))) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q61 q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q59) _ q63 :);
       (Tropic.Lin.finish q12 q42 true q20 true (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.spot_intro q12 q42 5 q20 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 4)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 5)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 63 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))))) q64 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q65) :)
     have q68 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67)
     have q71 := fun (q69 : Tropic.Good q12 false false q20) => Tropic.Op.scalePos _ _ _ _ q65 (Tropic.Step.of_zero _ _ true q69)
     let q74 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q29 q32) q34) (Scale.v (d z))
     let q75 := Scale.v q6.u
     let q76 := Tropic.Mag.join q12 q74 q75
     have q81 := @Iff.mp _ (¬Tropic.Cmp q12 q16 q7 (hnatCast q6.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q6))
     have q83 := fun (q80 : Tropic.Good q12 false false q27) => have q82 := (Iff.mp (Tropic.Step.inv_good q12 q7 q27 rfl false false) q80 :); (Tropic.Step.cmp_z _ _ _ _ q81 q82 :)
     have q88 := Tropic.spot_intro q12 q42 8 (Tropic.Op.sub q12 q23 (q25 * q26)) 63 rfl rfl
     have q89 := @Iff.mp (fare z p (hnatCast (sepBill z s p)) ≤ q25 * q26) (Tropic.Good q12 true true (Tropic.Op.sub q12 q23 (q25 * q26))) (@Tropic.Op.leSub q12 q23 _) (@And.right _ _ (@sepBill_le z s p))
     have q95 := fun (q93 : ¬Tropic.Good q12 true false q21) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q67) (Tropic.Step.sign_cover _ _ q93)
     have q96 := Tropic.Step.prod_sign q12 q2 q21 q22 rfl false false (@And.left _ _ (@sepBill_le z s p)) (Classical.byContradiction q95)
     let q98 := Tropic.Step.zero q12
     have q100 := fun (q97 : ¬Tropic.Good q12 true false q27) => @Iff.mp (q7 > 0) (¬Tropic.Good q12 true true q7) (Tropic.Op.ltNot q12 q98 q7) (@And.left _ _ (@Settings.on_n q6)) (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q7 q27 rfl _ _)
       (@Tropic.Step.sign_cover q12 q27 q97))
     have q101 := Tropic.Step.prod_sign q12 q22 q27 q23 (Tropic.Op.divRow q12 q22 q7) false false q96 (Classical.byContradiction q100)
     have q109 := Tropic.spot_intro q12 q42 34 (Tropic.Step.cost q12 q32) 63 rfl rfl
     have q110 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q76 _ _ (@Tropic.Mag.leftMark q12 q76 q74 q75 (@Tropic.Mag.rootMark q12 q76)))
     have q111 := Tropic.Mag.marked _ _ _ _ _ q109 (Tropic.Mag.rightMark _ _ _ _ q110)
     have q112 := @Iff.mp _ (¬Tropic.Cmp q12 q75 q32 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
     have q113 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q109 (Tropic.Step.cost_lb q12 q32) (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q12 q76)
     have q118 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q76)
     have q121 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q42 5 q20 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ q65
     have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q42 _ q58 2) _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 _ _ q61 q21 _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 4
       (1 / 2) 63 rfl rfl) (@Tropic.Op.subRow q12 _ q21)) 2)
     have q123 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122)
     have q126 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) (@Tropic.Lin.ofGood q12 q42 _ q14 _ _ _ q61 q62) 2
     have q129 := fun (q120 : ¬Tropic.Cmp q12 q13 q14 q21) => have q124 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q120 :); have q125 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 7))) q124 2 :); have q127 := (Tropic.Lin.plus _ _ _ _ _ q123 _ (Tropic.Lin.plus _ _ _ _ _ q125 _ q126) :);
       (Tropic.Lin.finish q12 q42 true q14 true (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 5)) 2)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 63 5)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 6)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 4)))) 2)))
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 7))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 6))) 2))) q127 0 (@Tropic.checked q12 q42 _ 63 rfl rfl)
          (Tropic.Step.pos_one q12) :)
     have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) (Classical.byContradiction q129) q17 (Tropic.Mag.twoMark q12 q76)
     have q133 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q42 _ _ (@Tropic.spot_intro q12 q42 37 _ 63 rfl rfl) q27 _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) 1 1 (@Tropic.Op.scaleMul q12 q14 q27 _ 1 1
       (@Tropic.Op.divRow q12 q14 q7) (Tropic.Op.oneRow q12)))
     have q134 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q133 2) _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 _ _ (@Tropic.spot_intro q12 q42 33 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 37 _ 63 rfl rfl) q24 _
       (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) rfl) 2)
     have q135 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q36 _ (@Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 41 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ q32))) 2
     have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.rscale q12 q42 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q24 _ (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q12 _ q24 q25 1 2 rfl (Tropic.Op.castRow q12 2)))) _ q135
     have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 q33 _ (@Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 33 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ q32)) 2) _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 q38 _ (@Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) q37 _
       (@Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 41 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ q37)) 4)
     have q138 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q39 _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 44 _ 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 41 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ _))) 2
     have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.rscale q12 q42 _ _ (@Tropic.spot_intro q12 q42 44 _ 63 rfl rfl) q37 _ (@Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q12 _ q37 _ 1 2 rfl (Tropic.Op.castRow q12 2))) 2) _ q138
     have q140 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q134 _ q136) _ (Tropic.Lin.rzPlus _ _ _ q137 _ q139)
     have q143 := @Iff.mp _ (¬Tropic.Cmp q12 q16 (hnatCast q6.T) q14) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q6))
     have q145 := fun (q142 : (Tropic.Good q12 false false (hnatCast q6.T ^ 4) :)) => have q144 := (@Iff.mp (Tropic.Good q12 false false (hnatCast q6.T ^ 4) :) (Tropic.Good q12 false false (hnatCast q6.T))
       (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q142 :); (Tropic.Step.cmp_z _ _ _ _ q143 q144 :)
     have q146 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q42 12 q7 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) rfl (@Tropic.Step.cmp_z q12 q16 q7 _ q81)
     let q147 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q16 q75) (Scale.v (d z))) q29) (Scale.v q6.r)) q30
     have q148 := Tropic.Mag.ofUnit _ _ q147 _ (Tropic.Mag.negUnit _ _ _ q146)
     have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q42 _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ (@Tropic.Mag.ofOne q12 q42 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl))) 5) _ q148
     have q151 := Tropic.Mag.ofUnit _ _ q147 _ (@Tropic.Mag.negUnit q12 q42 _ (@Tropic.Mag.ofPow q12 q42 _ _ (@Tropic.spot_intro q12 q42 19 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q12 q16 _ q14 q143)))
     have q155 := Tropic.spot_intro q12 q42 29 (NF.diff z.k p) 63 rfl rfl
     have q156 := Tropic.Lin.ofGood _ _ true q31 false _ _ q155 (NF.diff_nonneg z.k p)
     have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 _ _ q155 q21 _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q26 _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) rfl)) _
       (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ q155 (@Tropic.Op.subRow q12 _ q28)))
     have q164 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl)
     have q165 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q164) 5
     have q168 := Tropic.Mag.ofUnit _ _ q16 _ (@Tropic.Mag.negUnit q12 q42 _ (@Tropic.Mag.ofPow q12 q42 _ _ (@Tropic.spot_intro q12 q42 19 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q12 q16 _ q14 q143)))
     have q183 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q147 _ _ (@Tropic.Mag.leftMark q12 q147 _ q30 (@Tropic.Mag.rootMark q12 q147)))
     have q184 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q183)
     have q191 := Tropic.spot_intro q12 q42 21 (Scale.v (d z)) 63 rfl rfl
     have q192 := Tropic.spot_intro q12 q42 22 (Tropic.Step.cost q12 (Scale.v (d z))) 63 rfl rfl
     have q193 := Tropic.Mag.marked _ _ _ _ _ q192 (@Tropic.Mag.rightMark q12 q147 _ _ q183)
     have q194 := @Iff.mp _ (¬Tropic.Cmp q12 q34 (Scale.v (d z)) q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q195 := Tropic.Mag.weak _ _ _ q13 _ _ q191 _ _ q192 (Tropic.Step.cost_lb q12 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q194) (Tropic.Mag.twoMark q12 q147)
     have q196 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q147 _ q164) _ (Tropic.Mag.plus _ _ _ _ q193 _ q195)
     have q197 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ q191 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d z))) q17 _ q196 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q198 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q147 _ _ (@Tropic.Mag.leftMark q12 q147 _ q30 (@Tropic.Mag.rootMark q12 q147)))
     have q199 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) q198
     have q200 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v (d z)) q29 q14) (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))
     have q201 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) (Tropic.Step.cost_lb q12 q29) (Tropic.Step.cmp_z _ _ _ _ q200) (Tropic.Mag.twoMark q12 q147)
     have q202 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q147 _ q164) _ (Tropic.Mag.plus _ _ _ _ q199 _ q201)
     have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_buoy z))) q17 _ q202
       (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q205 := @Iff.mp _ (¬Tropic.Cmp q12 q75 q6.bar q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q6))
     have q206 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 25 q6.bar 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (@And.right _ _ (@Settings.on_r q6)) (Tropic.Step.cmp_z _ _ _ _ q205)
       (@Tropic.Mag.rightMark q12 q147 _ _ (@Tropic.Mag.leftMark q12 q147 _ q30 (@Tropic.Mag.rootMark q12 q147)))
     have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 25 q6.bar 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_buoy z))) q17 _ q206
       (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q208 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q42 27 _ 63 rfl rfl) (@Tropic.Mag.rightMark q12 q147 _ q30 (@Tropic.Mag.rootMark q12 q147))
     have q209 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q6.r) q30 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q6))
     have q210 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 26 q30 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 27 _ 63 rfl rfl) (Tropic.Step.cost_lb q12 q30) (Tropic.Step.cmp_z _ _ _ _ q209) (Tropic.Mag.twoMark q12 q147)
     have q211 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q147 _ q164) _ (Tropic.Mag.plus _ _ _ _ q208 _ q210)
     have q212 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 26 q30 63 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q6))) q17 _ q211
       (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q214 := Tropic.spot_intro q12 q42 28 (Scale.v q6.G) 63 rfl rfl
     have q215 := @Iff.mp _ (¬Tropic.Cmp q12 q30 (Scale.v q6.G) q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q6)))
     have q216 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q183)
     have q217 := Tropic.Mag.weak _ _ _ _ _ _ q214 _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q6))) (Tropic.Step.cmp_z _ _ _ _ q15) q216
     have q218 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ q214 q215 q17 _ q217 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q253 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q74 _ q34 (@Tropic.Mag.leftMark q12 q74 _ _ (@Tropic.Mag.rootMark q12 q74)))
     have q257 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q109 (Tropic.Step.cost_lb q12 q32) (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q12 q74)
     have q260 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 _ _ (@Tropic.spot_intro q12 q42 33 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 37 _ 63 rfl rfl) q24 _
       (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) rfl) 2) _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.rscale q12 q42 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q24 _ (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q12 _ q24 q25 1 2 rfl (Tropic.Op.castRow q12 2))))
     have q261 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q133 2) _ q260
     have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q42 _ q121 2) _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 q35 _ (Tropic.spot_intro q12 q42 39 q35 63 rfl rfl) q14 _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (@Tropic.Op.subRow q12 q32 q14)) 2)
     have q263 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q42 _ (@Tropic.Lin.radd q12 q42 q33 _ (@Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 33 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ q32)) 2) _ q262
     have q264 := Tropic.Lin.ofZero _ _ false q25 _ (Tropic.Lin.rzPlus _ _ _ q261 _ q263)
     have q268 := Tropic.spot_intro q12 q42 33 (Slot.t s) 63 rfl rfl
     have q271 := fun (q269 : ¬Tropic.Good q12 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s)) (Tropic.Op.ltNot q12 q98 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q269)
     have q272 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ q268 (Classical.byContradiction q271)
     have q286 := @Iff.mp _ (¬Tropic.Cmp q12 q32 q34 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
     have q287 := Tropic.spot_intro q12 q42 36 (Tropic.Step.cost q12 q34) 63 rfl rfl
     have q288 := Tropic.Mag.marked _ _ _ _ _ q287 (@Tropic.Mag.rightMark q12 q74 _ q34 (@Tropic.Mag.leftMark q12 q74 _ _ (@Tropic.Mag.rootMark q12 q74)))
     have q289 := @Iff.mp _ (¬Tropic.Cmp q12 q75 q34 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
     have q290 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 35 q34 63 rfl rfl) _ _ q287 (Tropic.Step.cost_lb q12 q34) (Tropic.Step.cmp_z _ _ _ _ q289) (Tropic.Mag.twoMark q12 q74)
     have q291 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q74 _ q164) _ (Tropic.Mag.plus _ _ _ _ q288 _ q290)
     have q292 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 35 q34 63 rfl rfl) q286 q17 _ q291 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q293 := Tropic.Mag.marked _ _ _ _ _ q192 (@Tropic.Mag.rightMark q12 q74 _ _ (@Tropic.Mag.rootMark q12 q74))
     have q294 := Tropic.Mag.weak _ _ _ q13 _ _ q191 _ _ q192 (Tropic.Step.cost_lb q12 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q194) (Tropic.Mag.twoMark q12 q74)
     have q295 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q74 _ q164) _ (Tropic.Mag.plus _ _ _ _ q293 _ q294)
     have q296 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ q191 q194 q17 _ q295 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q298 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q74 _ q34 (@Tropic.Mag.leftMark q12 q74 _ _ (@Tropic.Mag.rootMark q12 q74)))
     have q299 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) q298
     have q300 := Tropic.Mag.plus _ _ _ _ q299 _ (@Tropic.Mag.weak q12 q42 q74 q13 q29 _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) (Tropic.Step.cost_lb q12 q29)
       (Tropic.Step.cmp_z _ _ _ _ q200) (Tropic.Mag.twoMark q12 q74))
     have q301 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q74 _ q164) _ q300
     have q302 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) q200 q17 _ q301 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q308 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q29 q75) q32) q34) (Scale.v (d z)))
     have q309 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q308)
     have q310 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q309)
     have q311 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q6 p) hp) (Tropic.Step.cmp_link _ q13 _ _ q68 q71) q310
     have q315 := Tropic.Mag.twoMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q29 q75) q32) q34) (Scale.v (d z)))
     have q316 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 5 q20 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q68 q71 q315
     have q320 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ q164) _ (@Tropic.Mag.plus q12 q42 _ _ (@Tropic.Mag.marked q12 q42 _ q32 _ q109 (@Tropic.Mag.rightMark q12 _ _ q32 q309)) _ (@Tropic.Mag.weak q12 q42 _ q13 q32 _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q109 (Tropic.Step.cost_lb q12 q32) (Tropic.Step.cmp_z _ _ _ _ q112) q315))
     have q321 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q112 q17 _ q320 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q322 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ q164) _ (@Tropic.Mag.plus q12 q42 _ _ (@Tropic.Mag.marked q12 q42 _ q34 _ q287 (@Tropic.Mag.rightMark q12 _ _ q34 (Tropic.Mag.leftMark _ _ _ _ q308))) _
       (@Tropic.Mag.weak q12 q42 _ q13 q34 _ (Tropic.spot_intro q12 q42 35 q34 63 rfl rfl) _ _ q287 (Tropic.Step.cost_lb q12 q34) (Tropic.Step.cmp_z _ _ _ _ q289) q315))
     have q323 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 35 q34 63 rfl rfl) q286 q17 _ q322 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q325 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ q164) _ (@Tropic.Mag.plus q12 q42 _ _ (@Tropic.Mag.marked q12 q42 _ _ _ q192 (@Tropic.Mag.rightMark q12 _ _ _ q308)) _
       (@Tropic.Mag.weak q12 q42 _ q13 _ _ q191 _ _ q192 (Tropic.Step.cost_lb q12 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q194) q315))
     have q326 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ q191 q194 q17 _ q325 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q327 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ q164) _ (@Tropic.Mag.plus q12 q42 _ _ (@Tropic.Mag.marked q12 q42 _ q29 _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) (@Tropic.Mag.leftMark q12 _ q29 q75
       (Tropic.Mag.leftMark _ _ _ _ q309))) _ (@Tropic.Mag.weak q12 q42 _ q13 q29 _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) (Tropic.Step.cost_lb q12 q29)
       (Tropic.Step.cmp_z _ _ _ _ q200) q315))
     have q328 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) q200 q17 _ q327 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q342 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q35 _ (Tropic.spot_intro q12 q42 39 q35 63 rfl rfl) q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (@Tropic.Op.subRow q12 q32 q14)))
     have q345 := fun (q343 : ¬Tropic.Good q12 true false q14) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q343)
     have q346 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (Classical.byContradiction q345)
     have q351 := fun (q349 : Tropic.Good q12 true true q35) => @Iff.mp (1 < q32) _ (Tropic.Op.ltNot q12 q14 q32) (@And.left _ _ (@gaps_slotCap z)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q32 q14) q349)
     have q353 := fun (q341 : ¬Tropic.Promo q12 true q35 q32) => have q347 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q341 :); have q348 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 63 0)) q346 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q347 :); (Tropic.Lin.finish q12 q42 true q35 true (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.spot_intro q12 q42 39 q35 63 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 63 32))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))))
                                                                                              (Tropic.Lin.plus _ _ _ _ _ q342 _ q348) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q351 :)
     have q354 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q353)
     have q358 := fun (q355 : Tropic.Good q12 false false q35) => have q356 := (@Iff.mpr _ (Tropic.Good q12 true true q35) (Tropic.Op.leSub q12 q32 q14) (Tropic.Step.of_zero _ _ true q355) :);
       (@Iff.mp (1 < q32) _ (Tropic.Op.ltNot q12 q14 q32) (And.left (gaps_slotCap z)) q356 :)
     have q359 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 39 q35 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q354 q358 (Tropic.Mag.twoMark q12 q74)
     have q372 := Tropic.spot_intro q12 q42 41 (HB.b (Slot.I s)) 63 rfl rfl
     have q373 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q372 (Tropic.Op.subRow q12 (HB.b (Slot.I s)) q32)
     have q374 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q38 _ (@Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) q37 _ (@Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) _ _ q372
       (@Tropic.Op.subRow q12 _ q37))) 2
     have q375 := Tropic.spot_intro q12 q42 44 (2 * Slot.a s) 63 rfl rfl
     have q376 := Tropic.Op.subRow q12 (HB.b (Slot.I s)) (2 * Slot.a s)
     have q377 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) _ _ q375 _ _ q372 q376
     have q378 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.rscale q12 q42 _ _ (@Tropic.spot_intro q12 q42 44 _ 63 rfl rfl) q37 _ (@Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) 1 2
       (@Tropic.Op.scaleMul q12 _ q37 _ 1 2 rfl (Tropic.Op.castRow q12 2)))) _ q377
     have q379 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q373 _ q374) _ q378
     have q384 := fun (q382 : ¬Tropic.Good q12 true false q38) => Iff.mp (Tropic.Op.ltNot q12 q37 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 _ q37) (@Tropic.Step.sign_cover q12 q38 q382))
     have q385 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) (Classical.byContradiction q384)
     have q386 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 42)) q385 2
     have q387 := Tropic.Op.leSub q12 (HB.b (Slot.I s)) (2 * Slot.a s)
     have q388 := @Iff.mp _ (Tropic.Good q12 true true q39) q387 (b_le s)
     have q389 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) q388
     have q390 := Tropic.Lin.plus _ _ _ _ _ q386 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45))) q389
     have q400 := Tropic.Mag.marked _ _ _ _ _ q287 (@Tropic.Mag.rightMark q12 q76 _ q34 (@Tropic.Mag.leftMark q12 q76 _ _ (@Tropic.Mag.leftMark q12 q76 q74 q75 (Tropic.Mag.rootMark q12 q76))))
     have q401 := Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 35 q34 63 rfl rfl) _ _ q287 (Tropic.Step.cost_lb q12 q34) (Tropic.Step.cmp_z _ _ _ _ q289) (Tropic.Mag.twoMark q12 q76)
     have q402 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (Tropic.Mag.plus _ _ _ _ q400 _ q401)
     have q403 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 35 q34 63 rfl rfl) q286 q17 _ q402 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q404 := Tropic.Mag.marked _ _ _ _ _ q192 (@Tropic.Mag.rightMark q12 q76 _ _ (@Tropic.Mag.leftMark q12 q76 q74 q75 (Tropic.Mag.rootMark q12 q76)))
     have q405 := Tropic.Mag.weak _ _ _ q13 _ _ q191 _ _ q192 (Tropic.Step.cost_lb q12 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q194) (Tropic.Mag.twoMark q12 q76)
     have q406 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (Tropic.Mag.plus _ _ _ _ q404 _ q405)
     have q407 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ q191 q194 q17 _ q406 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q409 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.marked q12 q42 q76 q29 _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) (@Tropic.Mag.leftMark q12 q76 q29 q32 q110)) _
       (@Tropic.Mag.weak q12 q42 q76 q13 q29 _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 24 _ 63 rfl rfl) (Tropic.Step.cost_lb q12 q29) (Tropic.Step.cmp_z _ _ _ _ q200) (Tropic.Mag.twoMark q12 q76)))
     have q410 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 23 q29 63 rfl rfl) q200 q17 _ q409 (@Tropic.checked q12 q42 _ 63 rfl rfl)
     have q461 := @Iff.mp _ (Tropic.Good q12 true true q36) (Tropic.Op.leSub q12 (HB.b (Slot.I s)) q32) (@And.left _ _ hs)
     have q462 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q461
     have q463 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) q388
     have q464 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) q462 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45))) q463
     have q469 := fun (q467 : Tropic.Good q12 true true q38) => Iff.mp (Tropic.Op.ltNot q12 q37 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 _ q37) q467)
     have q471 := fun (q460 : ¬Tropic.Cmp q12 q13 q38 q32) => have q465 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q460 :); have q466 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q12 q42 _ q38 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q465 :);
       (Tropic.Lin.finish q12 q42 true q38 true (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 63 41)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))))
          (Tropic.Lin.plus _ _ _ _ _ q466 _ q464) 1 (@Tropic.checked q12 q42 _ 63 rfl rfl) q469 :)
     have q475 := fun (q472 : Tropic.Good q12 false false q38) => have q473 := (@Iff.mpr _ (Tropic.Good q12 true true q38) (Tropic.Op.leSub q12 (HB.b (Slot.I s)) q37) (Tropic.Step.of_zero _ _ true q472) :);
       (Iff.mp (Tropic.Op.ltNot q12 q37 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) q473 :)
     have q476 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (Classical.byContradiction q471) q475 (Tropic.Mag.twoMark q12 q76)
     have q492 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q461
     have q493 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) (Classical.byContradiction q384)
     have q494 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 42)) q493 2
     have q495 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) q492 _ q494
     have q520 := Tropic.checked q12 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 29)))))) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 30)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 18)) 1))) 63 rfl rfl
     have q544 := Tropic.Lin.rzPlus _ _ _ q133 _ (@Tropic.Lin.rzPlus q12 q42 _ (@Tropic.Lin.radd q12 q42 _ _ q268 _ _ (@Tropic.spot_intro q12 q42 37 _ 63 rfl rfl) q24 _ (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) rfl) _
       (@Tropic.Lin.radd q12 q42 q41 _ (@Tropic.spot_intro q12 q42 49 q41 63 rfl rfl) q24 _ (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) q40 _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) (@Tropic.Op.subRow q12 q40 q24)))
     have q545 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q42 _ (@Tropic.Lin.rzNeg q12 q42 _ q373) _ (@Tropic.Lin.radd q12 q42 q33 _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q32 _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q268 (@Tropic.Op.subRow q12 _ q32))) _ q378
     have q546 := Tropic.Lin.ofZero _ _ false q40 _ (Tropic.Lin.rzPlus _ _ _ q544 _ q545)
     have q549 := Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.times q12 q42 q16 _ (@Tropic.Mag.strong q12 q42 q16 q16 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 19 _ 63 rfl rfl) q143 q17) 4)
     have q558 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q42 _ q133 _ (@Tropic.Lin.radd q12 q42 _ _ q268 _ _ (@Tropic.spot_intro q12 q42 37 _ 63 rfl rfl) q24 _ (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) rfl)) _
       (@Tropic.Lin.rzPlus q12 q42 _ (@Tropic.Lin.radd q12 q42 _ _ (@Tropic.spot_intro q12 q42 48 _ 63 rfl rfl) q40 _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) _ _ q268 (@Tropic.Op.subRow q12 _ q40)) _ (@Tropic.Lin.radd q12 q42 q41 _
       (Tropic.spot_intro q12 q42 49 q41 63 rfl rfl) q24 _ (@Tropic.spot_intro q12 q42 38 q24 63 rfl rfl) q40 _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) (@Tropic.Op.subRow q12 q40 q24)))
     have q560 := Tropic.spot_intro q12 q42 48 (Tropic.Op.sub q12 (Slot.t s) q40) 63 rfl rfl
     have q561 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (Slot.t s) q40)) (Tropic.Op.leSub q12 (Slot.t s) q40) (@And.left _ _ (@ratioBill_load z s))
     have q583 := Tropic.checked q12 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 42)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 40)) 1))) 63 rfl rfl
     have q598 := Tropic.Lin.rzPlus _ _ _ q373 _ (@Tropic.Lin.rzNeg q12 q42 _ (@Tropic.Lin.radd q12 q42 q38 _ (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) q37 _ (Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) _ _ q372
       (@Tropic.Op.subRow q12 _ q37)))
     have q601 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q461
     have q602 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) (Classical.byContradiction q384)
     have q603 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) q601 (Tropic.Pack.spot (Nat.pow 63 42)) q602
     have q605 := fun (q597 : ¬Tropic.Cmp q12 q13 q37 q32) => have q599 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q597 :); have q600 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q37 _ q598) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q599 :);
       (Tropic.Lin.finish q12 q42 true q37 true (Tropic.Pack.spot (Nat.pow 63 43)) (Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot
          (Nat.pow 63 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) (Tropic.Pack.spot
          (Nat.pow 63 42)))) (Tropic.Lin.plus _ _ _ _ _ q600 _ q603) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q12 q98 q37) (@HB.a_pos _)) :)
     have q607 := Tropic.Step.inv_good q12 q37 ((Slot.a s)⁻¹) rfl true true
     have q608 := Tropic.Step.inv_good q12 q37 ((Slot.a s)⁻¹) rfl false false
     have q611 := fun (q606 : Tropic.Good q12 false false q37) => have q609 := (Tropic.Step.of_zero q12 ((Slot.a s)⁻¹) true (Iff.mpr q608 q606) :);
       (@Iff.mp (0 < q37) (¬Tropic.Good q12 true true q37) (Tropic.Op.ltNot q12 q98 q37) (HB.a_pos (Slot.I s)) (Iff.mp q607 q609) :)
     have q612 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (Classical.byContradiction q605) q611 (Tropic.Mag.twoMark q12 q74)
     have q651 := Tropic.checked q12 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 42)) 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 45)) 1))) 63 rfl rfl
     have q685 := Tropic.checked q12 q42 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1)))))) 63 rfl rfl
     have q687 := fun (q1 : ¬Scale.Mod (buoy z) q10) => have q676 := (fun (q45 : Tropic.Cmp q12 q13 q10 q8) => have q46 := (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) :); have q47 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) (Tropic.Op.divRow q12 q5 q7) q46 :); have q55 := (fun
       (q52 : Tropic.Good q12 false false q5) => have q53 := (Tropic.Step.prod_left q12 q5 q27 q8 (Tropic.Op.divRow q12 q5 q7) q52 :); (Tropic.Step.cmp_link _ _ _ _ q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) q53 :) :);
       have q150 := (Tropic.Mag.plus _ _ _ _ q149 _ (@Tropic.Mag.plus q12 q42 q147 _ (@Tropic.Mag.ofUnit q12 q42 q147 _ q47) _ (@Tropic.Mag.strong q12 q42 q147 q29 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q10 _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17)) :); have q166 := (Tropic.Mag.plus _ _ _ _ q165 _ (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.ofUnit q12 q42 q16 _ (Tropic.Mag.negUnit _ _ _ q146)) _
       (@Tropic.Mag.ofUnit q12 q42 q16 _ q47)) :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1)
       (Tropic.Mag.twoMark q12 q16) :); have q170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q42 q16 _ (@Tropic.Mag.strong q12 q42 q16 q16 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 19 _ 63 rfl rfl) q143 q17) 4) _ q169 :); have q531 := (fun (q50 : Tropic.Cmp q12 q13 q5 q2) => have q72 := (Tropic.Step.prod_nz q12 q2 q21 q22 rfl (Tropic.Step.cmp_link _ _ _ _ q50 q55)
       (Tropic.Step.cmp_link _ q13 _ _ q68 q71) :); have q73 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 16 q22 63 rfl rfl) rfl q72 :); have q77 := (Tropic.Mag.ofUnit _ _ q76 _ (Tropic.Mag.negUnit _ _ _ q73) :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ q47) _ q77 :);
       have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ (@Tropic.Mag.ofOne q12 q42 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl))) _ q78 :); have q84 := (Tropic.Step.prod_nz _ q22 _ q23
       (Tropic.Op.divRow q12 q22 q7) q72 q83 :); have q85 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q42 16 q22 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl)
       (Tropic.Op.divRow q12 q22 q7) q84 :); have q86 := (Tropic.Mag.ofUnit _ _ q76 _ (Tropic.Mag.negUnit _ _ _ q85) :); have q103 := (fun (q92 : Tropic.Good q12 true true q23) => Tropic.Step.prod_nz _ q22 _ _
       (Tropic.Op.divRow q12 q22 q7) q72 q83 (Tropic.Step.sign_zero _ _ q101 q92) :); have q105 := (fun (q87 : ¬Tropic.Promo q12 true q23 (q25 * q26)) => have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 9))) (@Tropic.Lin.ofNotPromo q12 q42 q23 _ _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q88 q89) :);
       have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q23 _ (@Tropic.Lin.radd q12 q42 _ _ (@Tropic.spot_intro q12 q42 8 _ 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q23 _
       (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) (@Tropic.Op.subRow q12 q23 _))) _ q90 :); (Tropic.Lin.finish q12 q42 true q23 true (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 8)) (Tropic.Pack.spot (Nat.pow 63 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 8))))) q91 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q103 :) :); have q106 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105) :); have q107 := (Tropic.Mag.ofMul _ _ _ _
       (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) rfl (Tropic.Step.cmp_link _ q13 _ _ q106 q84) :);
       have q108 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.ofUnit _ _ q76 _ q107) :); have q114 := (Tropic.Mag.plus _ _ _ _ q108 _ (Tropic.Mag.plus _ _ _ _ q111 _ q113) :); have q117 := (fun (q115 : Tropic.Good q12 false false q26) =>
       Tropic.Step.cmp_link _ q13 _ _ q106 q84 (@Tropic.Step.prod_right q12 q25 q26 _ rfl q115) :); have q152 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 q147 _ q107) _ q151 :); have q153 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q12 q42 q147 _ (@Tropic.Mag.ofUnit q12 q42 q147 _ (Tropic.Mag.negUnit _ _ _ q73)) _ (@Tropic.Mag.ofUnit q12 q42 q147 _ (Tropic.Mag.negUnit _ _ _ q85))) _ q152 :); have q167 := (Tropic.Mag.plus _ _ _ _ q166 _
       (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.strong q12 q42 q16 q29 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17) _
       (@Tropic.Mag.ofUnit q12 q42 q16 _ (Tropic.Mag.negUnit _ _ _ q73))) _ (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.ofUnit q12 q42 q16 _ (Tropic.Mag.negUnit _ _ _ q85)) _ (@Tropic.Mag.ofUnit q12 q42 q16 _ q107))) :); have q173 := (fun
       (q171 : Tropic.Good q12 false false q25) => Tropic.Step.cmp_link _ q13 _ _ q106 q84 (@Tropic.Step.prod_left q12 q25 q26 _ rfl q171) :); have q242 := (fun (q141 : Tropic.Cmp q12 q13 q25 q27) =>
       have q174 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q141 q173 (Tropic.Mag.twoMark q12 q16) :); have q179 := (fun
       (q163 : Tropic.Cmp q12 q13 q26 q21) => have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q163 q117 (Tropic.Mag.twoMark q12 q16) :);
       have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.weak q12 q42 q16 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55
       (Tropic.Mag.twoMark q12 q16)) _ (@Tropic.Mag.weak q12 q42 q16 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q16))) _
       (Tropic.Mag.plus _ _ _ _ q174 _ q175) :); have q177 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q168 _ q170) _ q176 :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 12 q7 63 rfl rfl) q81 q145 _ (Tropic.Mag.plus _ _ _ _ q167 _ q177) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q178 :) :); have q180 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q26 _ q162) (Tropic.Pack.spot (Nat.pow 63 7)) q180 :); have q220 := (fun
       (q182 : Tropic.Cmp q12 q13 q26 q28) => have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (mod_rd z)
       (Tropic.Step.cmp_link _ _ _ _ q182 q117) q184 :); have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q42 q147 _ (@Tropic.Mag.strong q12 q42 q147 q16 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 19 _ 63 rfl rfl) q143 q17) 4) _ q185 :); have q187 := (Tropic.Mag.plus _ _ _ _ q186 _ (@Tropic.Mag.plus q12 q42 q147 _ (@Tropic.Mag.weak q12 q42 q147 q13 q14 _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q21 _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) (Classical.byContradiction q129) q17 (@Tropic.Mag.twoMark q12 q147)) _ (@Tropic.Mag.weak q12 q42 q147 q13 q10 _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (@Tropic.Mag.twoMark q12 q147))) :); have q188 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q12 q42 q147 _ (@Tropic.Mag.weak q12 q42 q147 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 (@Tropic.Mag.twoMark q12 q147)) _
       (@Tropic.Mag.weak q12 q42 q147 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (@Tropic.Mag.twoMark q12 q147))) _ (@Tropic.Mag.plus q12 q42 q147 _
       (@Tropic.Mag.weak q12 q42 q147 q13 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q27 _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q141 q173 (@Tropic.Mag.twoMark q12 q147)) _ (@Tropic.Mag.weak q12 q42 q147 q13 q26 _
       (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q28 _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q182 q117 (@Tropic.Mag.twoMark q12 q147))) :); have q189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q150 _ q153) _
       (Tropic.Mag.plus _ _ _ _ q187 _ q188) :); have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 12 q7 63 rfl rfl) q81 q145 _ q189
       (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q204 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q190 q197) q203 :); have q213 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q204 q207) q212 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q213 q218) :) :); have q221 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q220 :); have q225 := (fun
       (q161 : ¬Tropic.Cmp q12 q13 q26 q31) => have q222 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q161 :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 20)) q221
       (Tropic.Pack.spot (Nat.pow 63 30)) q222 :); (Tropic.Lin.finish q12 q42 false q26 false (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))))) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot
       (Nat.pow 63 30)))) (Tropic.Lin.plus _ _ _ _ _ q181 _ q223) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q117 :) :); have q228 := (fun (q160 : Tropic.Good q12 true false q31) => have q226 := (Tropic.Step.sign_zero _ _ q160 (@Iff.mp _ _
       (@Tropic.Op.leSub q12 _ q28) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q225) q117 q226 :) :); have q230 := (fun (q154 : ¬Tropic.Cmp q12 q13 q31 q28) =>
       have q157 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q154 :); have q158 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 29)) q156 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 20))) q157 :); have q159 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q31 _ (@Tropic.Lin.radd q12 q42 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _
       (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 29 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ q28))) _ q158 :); (Tropic.Lin.finish q12 q42 true q31 false (Tropic.Pack.spot (Nat.pow 63 30))
       (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))))) q159 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q228 :) :); have q231 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q225) q117 :); have q232 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q230) q231 :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (mod_rd z) q232 q184 :); have q234 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q42 q147 _ (@Tropic.Mag.strong q12 q42 q147 q16 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 19 _ 63 rfl rfl) q143 q17) 4) _ q233 :); have q235 := (Tropic.Mag.plus _ _ _ _ q234 _ (@Tropic.Mag.plus q12 q42 q147 _ (@Tropic.Mag.weak q12 q42 q147 q13 q14 _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q21 _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) (Classical.byContradiction q129) q17 (Tropic.Mag.twoMark q12 q147)) _ (@Tropic.Mag.weak q12 q42 q147 q13 q10 _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q147))) :); have q236 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q12 q42 q147 _ (@Tropic.Mag.weak q12 q42 q147 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 (Tropic.Mag.twoMark q12 q147)) _
       (@Tropic.Mag.weak q12 q42 q147 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q147))) _ (@Tropic.Mag.plus q12 q42 q147 _
       (@Tropic.Mag.weak q12 q42 q147 q13 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q27 _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q141 q173 (Tropic.Mag.twoMark q12 q147)) _ (@Tropic.Mag.plus q12 q42 q147 _
       (@Tropic.Mag.weak q12 q42 q147 q13 q26 _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) (Classical.byContradiction q225) q117 (Tropic.Mag.twoMark q12 q147)) _
       (@Tropic.Mag.weak q12 q42 q147 q13 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) (Classical.byContradiction q230) q231 (Tropic.Mag.twoMark q12 q147)))) :);
       have q237 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q150 _ q153) _ (Tropic.Mag.plus _ _ _ _ q235 _ q236) :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 12 q7 63 rfl rfl) q81 q145 _ q237 (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q239 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q238 q197) q203 :); have q240 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q239 q207) q212 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q240 q218) :) :); have q243 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q242 :);
       have q244 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) q243 2 :); have q254 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 q74 _ q107) _ (Tropic.Mag.marked _ _ _ _ _ q109 q253) :);
       have q255 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 q74 _ (Tropic.Mag.negUnit _ _ _ q85)) _ q254 :); have q256 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ (@Tropic.Mag.ofUnit q12 q42 q74 _ q164) _
       (@Tropic.Mag.plus q12 q42 q74 _ (@Tropic.Mag.ofUnit q12 q42 q74 _ q47) _ (@Tropic.Mag.ofUnit q12 q42 q74 _ (Tropic.Mag.negUnit _ _ _ q73)))) _ q255 :); have q258 := (Tropic.Mag.plus _ _ _ _ q257 _ (@Tropic.Mag.plus q12 q42 q74 _
       (@Tropic.Mag.weak q12 q42 q74 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q74)) _
       (@Tropic.Mag.weak q12 q42 q74 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 (Tropic.Mag.twoMark q12 q74))) :); have q312 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q12 q42 _ _ q107) _ q311 :); have q313 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q42 _ _ (Tropic.Mag.negUnit _ _ _ q85)) _ q312 :); have q314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 _ _
       (@Tropic.Mag.ofUnit q12 q42 _ _ q47) _ (@Tropic.Mag.ofUnit q12 q42 _ _ (Tropic.Mag.negUnit _ _ _ q73))) _ q313 :); have q317 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q42 _ q13 q10 _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) q315) _ (@Tropic.Mag.weak q12 q42 _ q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _
       (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 q315) :); have q365 := (fun (q252 : Tropic.Cmp q12 q13 q26 q21) => have q266 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q252 q117 (Tropic.Mag.twoMark q12 q74) :); have q304 := (fun (q265 : Tropic.Cmp q12 q13 q25 q33) => have q278 := (fun (q276 : Tropic.Good q12 true false q33) =>
       have q277 := (Tropic.Step.sign_zero _ _ q276 (@Iff.mp _ _ (@Tropic.Op.leSub q12 _ q32) (@And.right _ _ (@And.right _ _ hs))) :); (Tropic.Step.cmp_link _ _ _ _ q265 q173 q277 :) :); have q280 := (fun
       (q267 : ¬Tropic.Promo q12 true q33 q32) => have q273 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q267 :); have q274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 33)) q272
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q273 :); have q275 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q33 _ (@Tropic.Lin.radd q12 q42 q33 _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q32 _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 33 _ 63 rfl rfl) (@Tropic.Op.subRow q12 _ q32))) _ q274 :); (Tropic.Lin.finish q12 q42 true q33 false (Tropic.Pack.spot (Nat.pow 63 31))
       (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 33))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))) q275 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q278 :) :); have q281 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q280) :); have q282 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q281 (Tropic.Step.cmp_link _ _ _ _ q265 q173)
       (Tropic.Mag.twoMark q12 q74) :); have q283 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ (@Tropic.Mag.weak q12 q42 q74 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q74)) _ (@Tropic.Mag.weak q12 q42 q74 q13 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q33 _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q265 q173
       (Tropic.Mag.twoMark q12 q74))) _ (Tropic.Mag.plus _ _ _ _ q266 _ q282) :); have q284 := (Tropic.Mag.plus _ _ _ _ q256 _ (Tropic.Mag.plus _ _ _ _ q258 _ q283) :); have q285 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q284 (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q297 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q285 q292) q296 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q297 q302) :) :); have q305 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q304 :);
       have q306 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) q305 2 :); have q330 := (fun (q307 : Tropic.Cmp q12 q13 q25 q20) => have q318 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q316 _ q317) _ (@Tropic.Mag.plus q12 q42 _ _ (@Tropic.Mag.weak q12 q42 _ q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 q315) _
       (@Tropic.Mag.plus q12 q42 _ _ (@Tropic.Mag.weak q12 q42 _ q13 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q20 _ (Tropic.spot_intro q12 q42 5 q20 63 rfl rfl) q307 q173 q315) _ (@Tropic.Mag.weak q12 q42 _ q13 q26 _
       (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q21 _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q252 q117 q315))) :); have q319 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q314 _ q318) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q324 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q319 q321) q323 :);
       have q329 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q324 q326) q328 :); (Tropic.Mag.finish _ _ q329 :) :); have q331 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 5 q20 63 rfl rfl) q330 :);
       have q332 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) q331 4 :); have q338 := (fun (q259 : ¬Tropic.Cmp q12 q13 q25 q35) => have q333 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q12 q42 39 q35 63 rfl rfl) q259 :); have q334 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 39))) q333 2 :); have q335 := (Tropic.Lin.plus _ _ _ _ _ q306 _
       (Tropic.Lin.plus _ _ _ _ _ q332 _ q334) :); have q336 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q264 _ q244) _ q335 :); (Tropic.Lin.finish q12 q42 false q25 true (Tropic.Pack.spot (Nat.pow 63 17))
       (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 37)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 13)) 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.spot (Nat.pow 63 37)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 38)) 2))))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 33)))) 2) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 5)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 0)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 39)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) 2)) (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 5))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 39))) 2)))) q336 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q173 :) :); have q339 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 39 q35 63 rfl rfl)
       (Classical.byContradiction q338) q173 (Tropic.Mag.twoMark q12 q74) :); have q340 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q42 q74 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q74)) _ q339 :); have q360 := (Tropic.Mag.plus _ _ _ _ q340 _ (Tropic.Mag.plus _ _ _ _ q266 _ q359) :); have q361 := (Tropic.Mag.plus _ _ _ _ q256 _
       (Tropic.Mag.plus _ _ _ _ q258 _ q360) :); have q362 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q361
       (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q363 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q362 q292) q296 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q363 q302) :) :);
       have q366 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 7 q21 63 rfl rfl) q365 :); have q367 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q26 _ q162) (Tropic.Pack.spot (Nat.pow 63 7)) q366 :);
       have q428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _ q130 _ (@Tropic.Mag.weak q12 q42 q76 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45
       (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q76))) _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _
       (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84
       (Tropic.Mag.twoMark q12 q76))) :); have q433 := (fun (q245 : Tropic.Cmp q12 q13 q25 q36) => have q370 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q245 q173 (Tropic.Mag.twoMark q12 q76) :); have q393 := (fun (q391 : Tropic.Good q12 true false q36) => have q392 := (Tropic.Step.sign_zero _ _ q391 (@Iff.mp _ _
       (@Tropic.Op.leSub q12 _ q32) (@And.left _ _ hs)) :); (Tropic.Step.cmp_link _ _ _ _ q245 q173 q392 :) :); have q395 := (fun (q371 : ¬Tropic.Cmp q12 q13 q36 q32) => have q380 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q371 :); have q381 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q380 :);
       (Tropic.Lin.finish q12 q42 true q36 false (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42))
       (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 42)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45))))) (Tropic.Lin.plus _ _ _ _ _ q381 _ q390) 0
       (@Tropic.checked q12 q42 _ 63 rfl rfl) q393 :) :); have q396 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (Classical.byContradiction q395)
       (Tropic.Step.cmp_link _ _ _ _ q245 q173) (Tropic.Mag.twoMark q12 q76) :); have q412 := (fun (q368 : Tropic.Cmp q12 q13 q26 q28) => have q369 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _
       (@Tropic.Mag.weak q12 q42 q76 q75 q28 _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (mod_rd z) (@Tropic.Step.cmp_link q12 q13 q26 q28 q368 q117) q118) _ q130) _
       (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1)
       (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 (Tropic.Mag.twoMark q12 q76))) :);
       have q397 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84
       (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q26 _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q28 _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q368 q117 (Tropic.Mag.twoMark q12 q76))) _
       (Tropic.Mag.plus _ _ _ _ q370 _ q396) :); have q398 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q114) _ (Tropic.Mag.plus _ _ _ _ q369 _ q397) :); have q399 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q398 (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q408 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q399 q403) q407 :); have q411 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q408 q410) (@Tropic.Mag.forceOut q12 q42 q76 q75 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q112 q17 _ (@Tropic.Mag.plus q12 q42 q76 _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (Tropic.Mag.plus _ _ _ _ q111 _ q113)) (@Tropic.checked q12 q42 _ 63 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q411 :) :); have q413 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q412 :); have q417 := (fun (q251 : ¬Tropic.Cmp q12 q13 q26 q31) =>
       have q414 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q251 :); have q415 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 20)) q413 (Tropic.Pack.spot (Nat.pow 63 30)) q414 :);
       (Tropic.Lin.finish q12 q42 false q26 false (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot
       (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))))) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20)) (Tropic.Pack.spot (Nat.pow 63 30))))
       (Tropic.Lin.plus _ _ _ _ _ q367 _ q415) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q117 :) :); have q420 := (fun (q250 : Tropic.Good q12 true false q31) => have q418 := (Tropic.Step.sign_zero _ _ q250 (@Iff.mp _ _
       (@Tropic.Op.leSub q12 _ q28) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q417) q117 q418 :) :); have q422 := (fun (q246 : ¬Tropic.Cmp q12 q13 q31 q28) =>
       have q247 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q246 :); have q248 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 29)) q156 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 20))) q247 :); have q249 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q31 _ (@Tropic.Lin.radd q12 q42 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _
       (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ q155 (@Tropic.Op.subRow q12 _ q28))) _ q248 :); (Tropic.Lin.finish q12 q42 true q31 false (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))))) q249 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q420 :) :); have q423 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q417) q117 :);
       have q424 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q422) q423 :); have q425 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl)
       (mod_rd z) q424 q118 :); have q426 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _ (Tropic.Mag.ofUnit _ _ q76 _ q107) _ q111) _ (Tropic.Mag.plus _ _ _ _ q113 _ q425) :); have q427 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.ofUnit q12 q42 q76 _ q164) _ (@Tropic.Mag.ofUnit q12 q42 q76 _ q47)) _ (@Tropic.Mag.plus q12 q42 q76 _ q77 _ q86)) _ q426 :);
       have q429 := (Tropic.Mag.plus _ _ _ _ q428 _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q26 _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q31 _
       (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) (Classical.byContradiction q417) q117 (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _
       (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) (Classical.byContradiction q422) q423 (Tropic.Mag.twoMark q12 q76))) _ (Tropic.Mag.plus _ _ _ _ q370 _ q396)) :); have q430 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q427 _ q429) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q431 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q430 q403) q407 :); have q432 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q431 q410) (@Tropic.Mag.forceOut q12 q42 q76 q75 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q112 q17 _ (@Tropic.Mag.plus q12 q42 q76 _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (Tropic.Mag.plus _ _ _ _ q111 _ q113)) (@Tropic.checked q12 q42 _ 63 rfl rfl)) :);
       (Tropic.Mag.finish _ _ q432 :) :); have q434 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q433 :); have q435 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 40)) q434 2 :);
       have q436 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q25 _ q140) _ (Tropic.Lin.plus _ _ _ _ _ q244 _ q435) :); have q510 := (fun (q51 : Tropic.Cmp q12 q13 q26 q28) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) (mod_rd z) (Tropic.Step.cmp_link _ _ _ _ q51 q117) q118 :); have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q119 _ q130) _
       (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1)
       (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q2 _ (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q50 q55 (Tropic.Mag.twoMark q12 q76))) :);
       have q438 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q51 q117 (Tropic.Mag.twoMark q12 q76) :); have q455 := (fun
       (q437 : Tropic.Cmp q12 q13 q25 q33) => have q445 := (fun (q443 : Tropic.Good q12 true false q33) => have q444 := (Tropic.Step.sign_zero _ _ q443 (@Iff.mp _ _ (@Tropic.Op.leSub q12 _ q32) (@And.right _ _ (@And.right _ _ hs))) :);
       (Tropic.Step.cmp_link _ _ _ _ q437 q173 q444 :) :); have q447 := (fun (q439 : ¬Tropic.Promo q12 true q33 q32) => have q440 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q439 :);
       have q441 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 33)) q272 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q440 :); have q442 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q33 _
       (@Tropic.Lin.radd q12 q42 q33 _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q268 (@Tropic.Op.subRow q12 _ q32))) _ q441 :); (Tropic.Lin.finish q12 q42 true q33 false
       (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))) q442 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q445 :) :);
       have q448 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q447) :); have q449 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q448
       (Tropic.Step.cmp_link _ _ _ _ q437 q173) (Tropic.Mag.twoMark q12 q76) :); have q450 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q23 _ (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q25 _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) q33 _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q437 q173
       (Tropic.Mag.twoMark q12 q76))) _ (Tropic.Mag.plus _ _ _ _ q438 _ q449) :); have q451 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q114) _ (Tropic.Mag.plus _ _ _ _ q131 _ q450) :);
       have q452 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q451 (@Tropic.checked q12 q42 _ 63 rfl rfl) :);
       have q453 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q452 q403) q407 :); have q454 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q453 q410) (@Tropic.Mag.forceOut q12 q42 q76 q75 q14 _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q112 q17 _ (@Tropic.Mag.plus q12 q42 q76 _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (Tropic.Mag.plus _ _ _ _ q111 _ q113))
       (@Tropic.checked q12 q42 _ 63 rfl rfl)) :); (Tropic.Mag.finish _ _ q454 :) :); have q456 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q455 :); have q457 := (Tropic.Lin.times _ _ _ _
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) q456 2 :); have q482 := (fun (q458 : Tropic.Cmp q12 q13 q25 q38) => have q459 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) q458 q173 (Tropic.Mag.twoMark q12 q76) :); have q477 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q23 _
       (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q76)) _ q438) _ (Tropic.Mag.plus _ _ _ _ q459 _ q476) :); have q478 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q79 _ q114) _ (Tropic.Mag.plus _ _ _ _ q131 _ q477) :); have q479 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q478 (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q480 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q479 q403) q407 :); have q481 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q480 q410) (@Tropic.Mag.forceOut q12 q42 q76 q75 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q112 q17 _ (@Tropic.Mag.plus q12 q42 q76 _
       (Tropic.Mag.ofUnit _ _ q76 _ q164) _ (Tropic.Mag.plus _ _ _ _ q111 _ q113)) (@Tropic.checked q12 q42 _ 63 rfl rfl)) :); (Tropic.Mag.finish _ _ q481 :) :); have q483 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q12 q42 42 q38 63 rfl rfl) q482 :); have q484 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42))) q483 4 :); have q489 := (fun (q132 : ¬Tropic.Cmp q12 q13 q25 q39) =>
       have q485 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) q132 :); have q486 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 45)) q485 2 :);
       have q487 := (Tropic.Lin.plus _ _ _ _ _ q457 _ (Tropic.Lin.plus _ _ _ _ _ q484 _ q486) :); (Tropic.Lin.finish q12 q42 false q25 true (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 63 13)) 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.spot (Nat.pow 63 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38)))) 2))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 38)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 33)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 63 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot
       (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 40)) 2)))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 42))) 4) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 63 45)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q436 _ q487) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q173 :) :); have q490 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 17 q25 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) (Classical.byContradiction q489) q173 (Tropic.Mag.twoMark q12 q76) :); have q500 := (fun (q498 : Tropic.Good q12 true false q39) => Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q489) q173 (Tropic.Step.sign_zero _ _ q498 q388) :); have q502 := (fun (q491 : ¬Tropic.Cmp q12 q13 q39 q32) => have q496 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q491 :); have q497 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q39 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q496 :);
       (Tropic.Lin.finish q12 q42 true q39 false (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42))
       (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 42)) 2))) (Tropic.Lin.plus _ _ _ _ _ q497 _ q495) 0
       (@Tropic.checked q12 q42 _ 63 rfl rfl) q500 :) :); have q503 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q489) q173 :); have q504 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (Classical.byContradiction q502) q503 (Tropic.Mag.twoMark q12 q76) :); have q505 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q76 _ (@Tropic.Mag.weak q12 q42 q76 q13 q23 _
       (Tropic.spot_intro q12 q42 10 q23 63 rfl rfl) _ _ (@Tropic.spot_intro q12 q42 9 _ 63 rfl rfl) q106 q84 (Tropic.Mag.twoMark q12 q76)) _ (@Tropic.Mag.weak q12 q42 q76 q13 q26 _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q28 _
       (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q51 q117 (Tropic.Mag.twoMark q12 q76))) _ (Tropic.Mag.plus _ _ _ _ q490 _ q504) :); have q506 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q114) _
       (Tropic.Mag.plus _ _ _ _ q131 _ q505) :); have q507 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q506
       (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q508 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q507 q403) q407 :); have q509 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q508 q410)
       (@Tropic.Mag.forceOut q12 q42 q76 q75 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q112 q17 _ (@Tropic.Mag.plus q12 q42 q76 _ (Tropic.Mag.ofUnit _ _ q76 _ q164) _
       (Tropic.Mag.plus _ _ _ _ q111 _ q113)) (@Tropic.checked q12 q42 _ 63 rfl rfl)) :); (Tropic.Mag.finish _ _ q509 :) :); have q517 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q510 :);
       have q522 := (fun (q516 : ¬Tropic.Cmp q12 q13 q26 q31) => have q518 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q516 :); have q519 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 63 20)) q517 (Tropic.Pack.spot (Nat.pow 63 30)) q518 :); (Tropic.Lin.finish q12 q42 false q26 false (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29)) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))))) (Tropic.Pack.spot (Nat.pow 63 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 20))
       (Tropic.Pack.spot (Nat.pow 63 30)))) (Tropic.Lin.plus _ _ _ _ _ q367 _ q519) 0 q520 q117 :) :); have q525 := (fun (q515 : Tropic.Good q12 true false q31) => have q523 := (Tropic.Step.sign_zero _ _ q515 (@Iff.mp _ _
       (@Tropic.Op.leSub q12 _ q28) (@diff_le z p)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q522) q117 q523 :) :); have q527 := (fun (q511 : ¬Tropic.Cmp q12 q13 q31 q28) =>
       have q512 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) q511 :); have q513 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 29)) q156 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 20))) q512 :); have q514 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q31 _ (@Tropic.Lin.radd q12 q42 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _
       (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _ q155 (@Tropic.Op.subRow q12 _ q28))) _ q513 :); (Tropic.Lin.finish q12 q42 true q31 false (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl)
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 30)) (Tropic.Pack.spot (Nat.pow 63 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 29)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 29))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))))) q514 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q525 :) :); have q528 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q522) q117 :);
       have q529 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q527) q528 :); have q530 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q510 q529 _ (@Tropic.Mag.plus q12 q42 q13 _ (@Tropic.Mag.weak q12 q42 q13 q13 q26 _ (Tropic.spot_intro q12 q42 18 q26 63 rfl rfl) q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl)
       (Classical.byContradiction q522) q117 (@Tropic.Mag.rootMark q12 q13)) _ (@Tropic.Mag.weak q12 q42 q13 q13 q31 _ (Tropic.spot_intro q12 q42 30 q31 63 rfl rfl) q28 _ (Tropic.spot_intro q12 q42 20 q28 63 rfl rfl)
       (Classical.byContradiction q527) q528 (@Tropic.Mag.rootMark q12 q13))) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q530 :) :); have q532 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q12 q42 15 q2 63 rfl rfl) q531 :); have q533 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q49) (Tropic.Pack.spot (Nat.pow 63 15)) q532 :); have q662 := (fun (q534 : Tropic.Cmp q12 q13 q5 q3) =>
       have q535 := (Tropic.Step.prod_nz q12 q3 q27 q40 (Tropic.Op.divRow q12 q3 q7) (Tropic.Step.cmp_link _ _ _ _ q534 q55) q83 :); have q536 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q42 46 q3 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) (Tropic.Op.divRow q12 q3 q7) q535 :); have q537 := (Tropic.Mag.ofUnit _ _ q74 _ (Tropic.Mag.negUnit _ _ _ q536) :);
       have q538 := (Tropic.Mag.plus _ _ _ _ q537 _ (Tropic.Mag.marked _ _ _ _ _ q109 q253) :); have q539 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ (Tropic.Mag.ofUnit _ _ q74 _ q164) _
       (@Tropic.Mag.ofUnit q12 q42 q74 _ q47)) _ q538 :); have q540 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 46 q3 63 rfl rfl) q534 q55 (Tropic.Mag.twoMark q12 q74) :);
       have q548 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q16 _ q165 _ (@Tropic.Mag.ofUnit q12 q42 q16 _ (Tropic.Mag.negUnit _ _ _ q146))) _ (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.ofUnit q12 q42 q16 _ q47) _
       (@Tropic.Mag.plus q12 q42 q16 _ (@Tropic.Mag.strong q12 q42 q16 q29 q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17) _ (@Tropic.Mag.ofUnit q12 q42 q16 _
       (Tropic.Mag.negUnit _ _ _ q536)))) :); have q552 := (fun (q547 : Tropic.Cmp q12 q13 q40 q27) => have q550 := (Tropic.Mag.plus _ _ _ _ q549 _ (@Tropic.Mag.plus q12 q42 q16 _ q169 _ (@Tropic.Mag.plus q12 q42 q16 _
       (@Tropic.Mag.weak q12 q42 q16 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q3 _ (Tropic.spot_intro q12 q42 46 q3 63 rfl rfl) q534 q55 (Tropic.Mag.twoMark q12 q16)) _ (@Tropic.Mag.weak q12 q42 q16 q13 q40 _
       (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) q27 _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q547 q535 (Tropic.Mag.twoMark q12 q16)))) :); have q551 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 12 q7 63 rfl rfl) q81 q145 _ (Tropic.Mag.plus _ _ _ _ q548 _ q550) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q551 :) :);
       have q553 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q552 :); have q555 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 46 q3 63 rfl rfl) q534 q55 (Tropic.Mag.twoMark q12 q16) :); have q573 := (fun (q554 : Tropic.Cmp q12 q13 q40 q41) => have q556 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 49 q41 63 rfl rfl) q554 q535 (Tropic.Mag.twoMark q12 q16) :); have q566 := (fun (q564 : Tropic.Good q12 true false q41) =>
       have q565 := (Tropic.Step.sign_zero _ _ q564 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q40 q24) (@And.right _ _ (@ratioBill_load z s))) :); (Tropic.Step.cmp_link _ _ _ _ q554 q535 q565 :) :); have q568 := (fun
       (q557 : ¬Tropic.Cmp q12 q13 q41 q27) => have q559 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) q557 :); have q562 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 13))) q559 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 48))) (Tropic.Lin.ofGood _ _ _ q41 _ _ _ q560 q561) :); have q563 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q41 _ q558) _ q562 :);
       (Tropic.Lin.finish q12 q42 true q41 false (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.spot_intro q12 q42 49 q41 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 63 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 13)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.spot (Nat.pow 63 37)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 48)) (Tropic.Pack.spot (Nat.pow 63 47))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 47)))))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 48))))) q563 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q566 :) :); have q569 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 49 q41 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) (Classical.byContradiction q568) (Tropic.Step.cmp_link _ _ _ _ q554 q535) (Tropic.Mag.twoMark q12 q16) :);
       have q570 := (Tropic.Mag.plus _ _ _ _ q555 _ (Tropic.Mag.plus _ _ _ _ q556 _ q569) :); have q571 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q168 _ q170) _ q570 :); have q572 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q12 q42 11 _ 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 12 q7 63 rfl rfl) q81 q145 _ (Tropic.Mag.plus _ _ _ _ q548 _ q571) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q572 :) :);
       have q574 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 49 q41 63 rfl rfl) q573 :); have q575 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 13))) q553 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 49))) q574 :); have q593 := (fun (q576 : Tropic.Cmp q12 q13 q40 q36) => have q580 := (fun (q578 : Tropic.Good q12 true false q36) => Tropic.Step.cmp_link _ _ _ _ q576 q535
       (Tropic.Step.sign_zero _ _ q578 q461) :); have q585 := (fun (q577 : ¬Tropic.Cmp q12 q13 q36 q32) => have q581 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q577 :);
       have q582 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q581 :); (Tropic.Lin.finish q12 q42 true q36 false (Tropic.Pack.spot (Nat.pow 63 40))
       (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 42)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45))))) (Tropic.Lin.plus _ _ _ _ _ q582 _ q390) 0 q583 q580 :) :); have q586 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (Classical.byContradiction q585) (Tropic.Step.cmp_link _ _ _ _ q576 q535) (Tropic.Mag.twoMark q12 q74) :);
       have q587 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q576 q535 (Tropic.Mag.twoMark q12 q74) :); have q588 := (Tropic.Mag.plus _ _ _ _ q540 _
       (Tropic.Mag.plus _ _ _ _ q586 _ q587) :); have q589 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ q257 _ (@Tropic.Mag.weak q12 q42 q74 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _
       (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q74))) _ q588 :); have q590 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q539 _ q589) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q591 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q590 q292) q296 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q591 q302) :) :); have q594 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 40 q36 63 rfl rfl) q593 :); have q618 := (fun
       (q595 : Tropic.Cmp q12 q13 q40 q37) => have q596 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) q595 q535 (Tropic.Mag.twoMark q12 q74) :);
       have q613 := (Tropic.Mag.plus _ _ _ _ q540 _ (Tropic.Mag.plus _ _ _ _ q596 _ q612) :); have q614 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ q257 _ (@Tropic.Mag.weak q12 q42 q74 q13 q10 _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q74))) _ q613 :); have q615 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q539 _ q614) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q616 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q615 q292) q296 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q616 q302) :) :); have q619 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 43 q37 63 rfl rfl) q618 :);
       have q620 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 43))) q619 2 :); have q621 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 40)) q594 _ q620 :); have q640 := (fun
       (q622 : Tropic.Cmp q12 q13 q40 q33) => have q629 := (fun (q627 : Tropic.Good q12 true false q33) => have q628 := (Tropic.Step.sign_zero _ _ q627 (@Iff.mp _ _ (@Tropic.Op.leSub q12 _ q32) (@And.right _ _ (@And.right _ _ hs))) :);
       (Tropic.Step.cmp_link _ _ _ _ q622 q535 q628 :) :); have q631 := (fun (q623 : ¬Tropic.Promo q12 true q33 q32) => have q624 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q623 :);
       have q625 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 33)) q272 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))) q624 :); have q626 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q33 _
       (@Tropic.Lin.radd q12 q42 q33 _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q32 _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) _ _ q268 (@Tropic.Op.subRow q12 _ q32))) _ q625 :); (Tropic.Lin.finish q12 q42 true q33 false
       (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32))))) q626 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q629 :) :);
       have q632 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q631) :); have q633 := (Tropic.Mag.weak _ _ _ q13 _ _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q632
       (Tropic.Step.cmp_link _ _ _ _ q622 q535) (Tropic.Mag.twoMark q12 q74) :); have q634 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q622 q535
       (Tropic.Mag.twoMark q12 q74) :); have q635 := (Tropic.Mag.plus _ _ _ _ q540 _ (Tropic.Mag.plus _ _ _ _ q633 _ q634) :); have q636 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ q257 _
       (@Tropic.Mag.weak q12 q42 q74 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q74))) _ q635 :);
       have q637 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q539 _ q636) (@Tropic.checked q12 q42 _ 63 rfl rfl) :);
       have q638 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q637 q292) q296 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q638 q302) :) :); have q641 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q12 q42 31 q33 63 rfl rfl) q640 :); have q646 := (fun (q543 : ¬Tropic.Cmp q12 q13 q40 q39) => have q642 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) q543 :);
       have q643 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) q641 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45))) q642 :); have q644 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.plus _ _ _ _ _ q546 _ q575) _ (Tropic.Lin.plus _ _ _ _ _ q621 _ q643) :); (Tropic.Lin.finish q12 q42 false q40 true (Tropic.Pack.spot (Nat.pow 63 47)) (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 37)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 13)) 1))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 33)) (Tropic.Pack.spot (Nat.pow 63 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 38)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 63 49)) (Tropic.Pack.spot (Nat.pow 63 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 47)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 31)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 63 33))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 49))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 43))) 2))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 45)))))) q644 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q535 :) :); have q648 := (fun
       (q542 : Tropic.Good q12 true false q39) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q646) q535 (Tropic.Step.sign_zero _ _ q542 q388) :); have q653 := (fun (q541 : ¬Tropic.Cmp q12 q13 q39 q32) =>
       have q649 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) q541 :); have q650 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q42 _ q39 _ q379) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 32))) q649 :); (Tropic.Lin.finish q12 q42 true q39 false (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 40)) (Tropic.Pack.spot (Nat.pow 63 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 42)) (Tropic.Pack.spot (Nat.pow 63 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 63 44)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 43)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 45)) (Tropic.Pack.spot (Nat.pow 63 44)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 41)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 40))) (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 63 42)) 2))) (Tropic.Lin.plus _ _ _ _ _ q650 _ q495) 0 q651 q648 :) :); have q654 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q646) q535 :); have q655 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 32 q32 63 rfl rfl) (Classical.byContradiction q653) q654 (Tropic.Mag.twoMark q12 q74) :); have q656 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q12 q42 47 q40 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 45 q39 63 rfl rfl) (Classical.byContradiction q646) q535 (Tropic.Mag.twoMark q12 q74) :); have q657 := (Tropic.Mag.plus _ _ _ _ q540 _
       (Tropic.Mag.plus _ _ _ _ q655 _ q656) :); have q658 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q42 q74 _ q257 _ (@Tropic.Mag.weak q12 q42 q74 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _
       (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q74))) _ q657 :); have q659 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q539 _ q658) (@Tropic.checked q12 q42 _ 63 rfl rfl) :); have q660 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q659 q292) q296 :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q660 q302) :) :); have q663 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 46 q3 63 rfl rfl) q662 :); have q667 := (fun (q48 : ¬Tropic.Cmp q12 q13 q5 q4) =>
       have q664 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q42 51 q4 63 rfl rfl) q48 :); have q665 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 46)) q663 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 51))) q664 :); (Tropic.Lin.finish q12 q42 false q5 false (Tropic.Pack.spot (Nat.pow 63 14)) (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot (Nat.pow 63 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 14))
       (Tropic.Pack.spot (Nat.pow 63 51))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 50))))) (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 46)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 51))))) (Tropic.Lin.plus _ _ _ _ _ q533 _ q665) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) q55 :) :); have q668 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q667) q55 :);
       have q669 := (Tropic.Step.prod_nz _ q4 _ (q4 / q7) (Tropic.Op.divRow q12 q4 q7) q668 q83 :); have q670 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q42 51 q4 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 13 q27 63 rfl rfl) _ _
       (@Tropic.spot_intro q12 q42 52 _ 63 rfl rfl) (Tropic.Op.divRow q12 q4 q7) q669 :); have q671 := (Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q670) :); have q672 := (Tropic.Mag.ofUnit _ _ q29 _ q47 :);
       have q673 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q12 q42 q29 q29 _ _ (@Tropic.spot_intro q12 q42 52 _ 63 rfl rfl) q14 _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) ha q669 (@Tropic.Mag.rootMark q12 q29)) _
       (@Tropic.Mag.plus q12 q42 q29 _ (@Tropic.Mag.weak q12 q42 q29 q13 q10 _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q8 _ (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q45 (Tropic.Step.cmp_z q12 q29 q10 q14 q1)
       (@Tropic.Mag.twoMark q12 q29)) _ (@Tropic.Mag.weak q12 q42 q29 q13 q5 _ (Tropic.spot_intro q12 q42 14 q5 63 rfl rfl) q4 _ (Tropic.spot_intro q12 q42 51 q4 63 rfl rfl) (Classical.byContradiction q667) q55
       (@Tropic.Mag.twoMark q12 q29))) :); have q674 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q672 _ q671) _ q673 :); have q675 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ q674 (@Tropic.checked q12 q42 _ 63 rfl rfl) :); (Tropic.Mag.finish _ _ q675 :) :); have q677 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q12 q42 3 q8 63 rfl rfl) q676 :); have q681 := (fun (q18 : ¬Tropic.Cmp q12 q13 q10 q9) => have q678 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q42 2 q9 63 rfl rfl) q18 :);
       have q679 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 3)) q677 (Tropic.Pack.spot (Nat.pow 63 2)) q678 :); (Tropic.Lin.finish q12 q42 false q10 false (Tropic.Pack.spot (Nat.pow 63 1))
       (@Tropic.spot_intro q12 _ 1 q10 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 2))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 63 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 2)))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q679) 0 (@Tropic.checked q12 q42 _ 63 rfl rfl) (Tropic.Step.cmp_z q12 q29 q10 q14 q1) :) :);
       have q682 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q681) (Tropic.Step.cmp_z q12 q29 q10 q14 q1) :); have q683 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 2 q9 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) hb q682 (Tropic.Mag.rootMark q12 q29) :); have q684 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) _ _ (Tropic.spot_intro q12 q42 2 q9 63 rfl rfl)
       (Classical.byContradiction q681) (Tropic.Step.cmp_z q12 q29 q10 q14 q1) (Tropic.Mag.twoMark q12 q29) :); have q686 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q42 0 q14 63 rfl rfl) _ _
       (Tropic.spot_intro q12 q42 1 q10 63 rfl rfl) q1 q17 _ (Tropic.Mag.plus _ _ _ _ q683 _ q684) q685 :); (Tropic.Mag.finish _ _ q686 :)
     exact Classical.byContradiction q687))


lemma stroke_inward {a b} (ha : z.Light a) (hb : z.Light b)
    {i j} (g : i < j) :
    z.stroke j ◃ z.berth (p := p) s a ≤ z.stroke i ◃ z.berth s b := by
  refine (z.stroke_anti (show i+1 ≤ j by (suffices q0 : ∀ {x14 : ℕ}, ∀ {x15 : ℕ}, (x14 < x15) → @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x15 from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 i q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ q2
                                               (@Transfer.Prog.models_empty q1) q3 :); have q20 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 j q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q4 q6 q5 :);
                                               have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q19 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) =>
                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ i _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
                                               have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11 (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@instAddHy._proof_1 ℕ instAddNat i 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (i + 1) _ (fun i => q2 (q9.run i) + 1)
                                               (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                                               have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (Transfer.finish _ _ q16 (fun (q17 : ShelfModel.Sample) => q0 (q10 q17)) :);
                                               (Transfer.doneBase q9.stage _ q18 :) :); (Transfer.dischargeProof _ _ _ g _ q8 q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :) :);
                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                             exact Transfer.doneClose _ _ q24); clear i j g; intro i j g); omega) _).trans ?_
  rw [stroke_add,Wind.mul]
  exact (z.stroke i).mono (z.one_inward hp hs ha hb)

lemma stroke_le {a b} (ha : z.Light a) (hb : z.Light b) {i} (g : 1 ≤ i) :
    z.stroke i ◃ z.berth (p := p) s a ≤ z.berth s b :=
  (z.stroke_anti g _).trans (z.one_inward hp hs ha hb)

lemma master_plain :
    z.ballast (z.countMaster p) ◃ z.plain (p := p) s ≤ z.stroke 8 ◃ z.plain s := by
  refine z.ballast_vs_gust (fun c k => ?_)
  have l : z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  rw [flag_canon,mul_one]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q3 := Cell.height c (ieval (rhythm z 8) c)
   let q4 := Cell.pitch c s
   let q5 := q3 * q4
   let q6 := ask z p s + q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := z.toSettings
   let q11 := q10.bar
   let q12 := q11 ^ 2
   let q13 := Tropic.Step.one q9
   let q14 := slotCap z
   let q15 := floorWide z
   have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q17 := q3 - 2 * q11
   let q18 := Tropic.Op.inv q9 2
   let q19 : (Tropic.Basis q9) := { base := 21, env := Tropic.fork q9 14 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => ask z p s - Slot.t s * HPrime.log p) (Tropic.fork q9 1 (fun h => q13) fun h => q11)) (Tropic.fork q9 4
                                      (Tropic.fork q9 3 (fun h => q12) fun h => ask z p s) (Tropic.fork q9 5 (fun h => q5) fun h => q6))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 q6 (hintCast
                                      (hnatCast (countMaster z p)) * HPrime.log p / hnatCast q10.n)) fun h => hintCast (hnatCast (countMaster z p)) * HPrime.log p / hnatCast q10.n) (Tropic.fork q9 9 (fun h => Slot.t s * HPrime.log p)
                                      fun h => Tropic.Op.sub q9 q12 (hintCast (hnatCast (countMaster z p)) * HPrime.log p / hnatCast q10.n))) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => Tropic.Op.sub q9 (HB.b (Slot.I s)) q4) fun h =>
                                      q4) (Tropic.fork q9 13 (fun h => HB.b (Slot.I s)) fun h => Tropic.Op.sub q9 (HB.b (Slot.I s)) q14)))) (Tropic.fork q9 21 (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => q14) (Tropic.fork q9 16 (fun h =>
     q3) fun h => Tropic.Step.cost q9 q14)) (Tropic.fork q9 19 (Tropic.fork q9 18 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 20 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q9 (Scale.v (d z)))))
     (Tropic.fork q9 25 (Tropic.fork q9 23 (Tropic.fork q9 22 (fun h => 2 * q11) fun h => q17) (Tropic.fork q9 24 (fun h => Tropic.Op.sub q9 (Slot.t s) q14) fun h => Slot.t s)) (Tropic.fork q9 27 (Tropic.fork q9 26 (fun h => HPrime.log p)
     fun h => 1 / 2) (Tropic.fork q9 28 (fun h => q18) fun h => Tropic.Op.sub q9 (1 / 2) (HPrime.log p))))) }
   have q20 := Tropic.spot_intro q9 q19 4 (ask z p s) 21 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q9 q19 5 q5 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 6 q6 21 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q6)
   have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 7 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 8 _ 21 rfl rfl) q6 _ (Tropic.spot_intro q9 q19 6 q6 21 rfl rfl) (@Tropic.Op.subRow q9 q6 _))
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22) _ (@Tropic.Lin.rzPlus q9 q19 _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 9 _ 21 rfl rfl) _ _ q20
     (@Tropic.Op.subRow q9 _ _)) _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 10 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 8 _ 21 rfl rfl) q12 _ (@Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) (@Tropic.Op.subRow q9 q12 _)))
   let q25 := Tropic.Step.two q9
   let q26 := Scale.v q10.G
   have q27 := @Iff.mp _ (¬Tropic.Cmp q9 q26 q13 q17) (@Iff.refl _) (@beats_full qi1 z p c)
   have q29 := Tropic.Op.scaleMul q9 2 q11 (2 * q11) 1 2 rfl (Tropic.Op.castRow q9 2)
   have q30 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 22 (2 * q11) 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) _ _ q29
   have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q19 23 q17 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 22 (2 * q11) 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 16 q3 21 rfl rfl) (Tropic.Op.subRow q9 q3 (2 * q11))
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ q31
   have q34 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (d z)) q11 q13) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
   have q35 := Tropic.Step.cmp_link q9 (Scale.v q10.r) q11 q13 (@And.right _ _ (@Settings.on_r q10)) (Tropic.Step.cmp_z _ _ _ _ q34)
   have q38 := fun (q36 : Tropic.Good q9 false false q12) => Tropic.Step.cmp_z _ _ _ _ q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q11 q12 1 rfl) q36)
   let q40 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v (d z)) q14) q15
   have q42 := Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q9 q19 _ (@Tropic.Mag.ofPow q9 q19 q11 _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q12 _ (@Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q34)))
   have q43 := Tropic.spot_intro q9 q19 17 (Tropic.Step.cost q9 q14) 21 rfl rfl
   have q44 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q40 _ q15 (@Tropic.Mag.rootMark q9 q40))
   have q45 := Tropic.Mag.plus _ _ _ _ q42 _ (Tropic.Mag.marked _ _ _ _ _ q43 q44)
   let q46 := Scale.v q10.u
   have q47 := @Iff.mp _ (¬Tropic.Cmp q9 q46 q14 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q48 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q9 q40)
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q19 _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 11 _ 21 rfl rfl) q4 _ (Tropic.spot_intro q9 q19 12 q4 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 13 _ 21 rfl rfl)
     (@Tropic.Op.subRow q9 _ q4))) _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 14 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 13 _ 21 rfl rfl) (@Tropic.Op.subRow q9 _ q14))
   have q58 := fun (q56 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (HB.b (Slot.I s)) q4)) => Iff.mp (Tropic.Op.ltNot q9 q4 (HB.b (Slot.I s))) (And.right (@Cell.Lit.pitch qi1 _ _ _ _ k hs)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q4)
     (@Tropic.Step.sign_cover q9 _ q56))
   have q59 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q9 q19 11 _ 21 rfl rfl) (Classical.byContradiction q58)
   have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q55) (Tropic.Pack.spot (Nat.pow 21 11)) q59
   have q62 := Tropic.spot_intro q9 q19 14 (Tropic.Op.sub q9 (HB.b (Slot.I s)) q14) 21 rfl rfl
   have q63 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (HB.b (Slot.I s)) q14)) (Tropic.Op.leSub q9 (HB.b (Slot.I s)) q14) (@And.left _ _ hs)
   have q66 := fun (q54 : ¬Tropic.Promo q9 true q4 q14) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) q54 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 15))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q62 q63) :);
     (Tropic.Lin.finish q9 q19 true q4 true (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.spot_intro q9 q19 12 q4 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot
        (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 14))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q64) 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q4) (@Cell.pitch_pos qi1 z p c s)) :)
   have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
   let q69 := Tropic.Step.zero q9
   have q71 := fun (q68 : Tropic.Good q9 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q9 true true q4) (Tropic.Op.ltNot q9 q69 q4) (@Cell.pitch_pos qi1 z p c s) (Tropic.Step.of_zero q9 q4 true q68)
   have q72 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q9 q19 12 q4 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) q67 q71 (Tropic.Mag.twoMark q9 q40)
   have q76 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q15 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q77 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl)
   have q78 := Tropic.spot_intro q9 q19 19 (Tropic.Step.cost q9 q15) 21 rfl rfl
   have q79 := Tropic.Mag.marked _ _ _ _ _ q78 (@Tropic.Mag.rightMark q9 q40 _ q15 (@Tropic.Mag.rootMark q9 q40))
   have q80 := @Iff.mp _ (¬Tropic.Cmp q9 q46 q15 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q81 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q9 q19 18 q15 21 rfl rfl) _ _ q78 (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q9 q40)
   have q82 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q77) _ (Tropic.Mag.plus _ _ _ _ q79 _ q81)
   have q83 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 18 q15 21 rfl rfl) q76 q35 _ q82 (@Tropic.checked q9 q19 _ 21 rfl rfl)
   have q84 := Tropic.spot_intro q9 q19 20 (Scale.v (d z)) 21 rfl rfl
   have q85 := @Iff.mp _ (¬Tropic.Cmp q9 q15 (Scale.v (d z)) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q86 := Tropic.spot_intro q9 q19 21 (Tropic.Step.cost q9 (Scale.v (d z))) 21 rfl rfl
   have q87 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q40 _ q15 (@Tropic.Mag.rootMark q9 q40))
   have q88 := @Iff.mp _ (¬Tropic.Cmp q9 q46 (Scale.v (d z)) q13) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
   have q89 := Tropic.Mag.weak _ _ _ q25 _ _ q84 _ _ q86 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q9 q40)
   have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q87) _ q89
   have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q77) _ q90
   have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ q84 q85 q35 _ q91 (@Tropic.checked q9 q19 _ 21 rfl rfl)
   have q101 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 8) c)
   have q107 := Tropic.Mag.strong _ _ q26 _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u q10))) q35
   have q110 := fun (q24 : Tropic.Cmp q9 q25 q12 q5) => have q39 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q19 16 q3 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 12 q4 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 5 q5 21 rfl rfl) rfl
     (Tropic.Step.cmp_link _ _ _ _ q24 q38) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ (@Tropic.Mag.ofOne q9 q19 _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q40 _ q39) :);
     have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 5 q5 21 rfl rfl) q24 q38 (Tropic.Mag.twoMark q9 q40) :); have q52 := (fun (q50 : Tropic.Good q9 false false q3) =>
     Tropic.Step.cmp_link _ _ _ _ q24 q38 (Tropic.Step.prod_left q9 q3 q4 q5 rfl q50) :); have q94 := (fun (q33 : Tropic.Cmp q9 q25 q3 q11) => have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 16 q3 21 rfl rfl) _ _
     (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q33 q52 (Tropic.Mag.twoMark q9 q40) :); have q73 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q49) _ (Tropic.Mag.plus _ _ _ _ q53 _ q72) :); have q74 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q41 _ q45) _ q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@gaps_d z))) q35 _ q74 (@Tropic.checked q9 q19 _ 21 rfl rfl) :); have q93 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q83) q92 :); (Tropic.Mag.finish _ _ q93 :) :);
     have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q94 :); have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) q95 2 :); have q103 := (fun
     (q100 : Tropic.Good q9 true true q3) => have q102 := (Tropic.Step.prod_left q9 q3 q4 q5 rfl (Tropic.Step.sign_zero q9 q3 q101 q100) :); (Tropic.Step.cmp_link _ _ _ _ q24 q38 q102 :) :); have q105 := (fun
     (q28 : ¬Tropic.Promo q9 true q3 q17) => have q97 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q19 23 q17 21 rfl rfl) q28 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 23))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q32) _ q98 :); (Tropic.Lin.finish q9 q19 true q3 true (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.spot_intro q9 q19 16 q3 21 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot (Nat.pow 21 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 23))))) q99 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) q103 :) :); have q106 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q105) :);
     have q108 := (Tropic.Mag.plus _ _ _ _ q107 _ (@Tropic.Mag.plus q9 q19 q26 _ (@Tropic.Mag.strong q9 q19 q26 q25 q11 _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q3 _ (Tropic.spot_intro q9 q19 16 q3 21 rfl rfl) q94
     (Tropic.Step.cmp_z _ _ _ _ q34)) _ (@Tropic.Mag.weak q9 q19 q26 q25 q3 _ (Tropic.spot_intro q9 q19 16 q3 21 rfl rfl) q17 _ (Tropic.spot_intro q9 q19 23 q17 21 rfl rfl) q106 q52 (@Tropic.Mag.twoMark q9 q26))) :);
     have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 23 q17 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) q27 (Tropic.Step.cmp_link _ q25 _ _ q106 q52) _ q108 (@Tropic.checked q9 q19 _ 21 rfl rfl) :);
     (Tropic.Mag.finish _ _ q109 :)
   have q111 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 5 q5 21 rfl rfl) q110
   have q118 := Tropic.spot_intro q9 q19 9 (Slot.t s * HPrime.log p) 21 rfl rfl
   have q120 := Tropic.spot_intro q9 q19 25 (Slot.t s) 21 rfl rfl
   have q121 := Tropic.spot_intro q9 q19 26 (HPrime.log p) 21 rfl rfl
   have q124 := fun (q122 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q69 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q122)
   have q126 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q13 2) (Tropic.Op.oneRow q9)
   have q127 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q19 27 (1 / 2) 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 28 q18 21 rfl rfl) _ _ q126
   have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (@Tropic.Lin.radd q9 q19 _ _ (@Tropic.spot_intro q9 q19 29 _ 21 rfl rfl) _ _ q121 _ _ (Tropic.spot_intro q9 q19 27 (1 / 2) 21 rfl rfl) (@Tropic.Op.subRow q9 _ _))
   have q129 := Tropic.spot_intro q9 q19 29 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 21 rfl rfl
   have q130 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
   have q133 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q135 := fun (q125 : ¬Tropic.Promo q9 true q18 (HPrime.log p)) => have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 26))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q121 q125) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 29))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q129 q130) :); have q132 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q128) _ q131 :);
     (Tropic.Lin.finish q9 q19 true q18 true (Tropic.Pack.spot (Nat.pow 21 28)) (Tropic.spot_intro q9 q19 28 q18 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 27)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 28)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 29)) (Tropic.Pack.spot (Nat.pow 21 26))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 21 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 29))))) q132 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q133) :)
   have q136 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q135)
   have q139 := fun (q137 : Tropic.Good q9 false false q18) => Tropic.Op.scalePos _ _ _ _ q133 (Tropic.Step.of_zero _ _ true q137)
   have q140 := Tropic.Step.prod_nz q9 (Slot.t s) (HPrime.log p) (Slot.t s * HPrime.log p) rfl q124 (Tropic.Step.cmp_link _ q25 _ _ q136 q139)
   have q141 := Tropic.Mag.ofMul _ _ _ _ q120 _ _ q121 _ _ q118 rfl q140
   let q142 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v (d z)) q46) q14) q15
   have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 _ _ q77) _ (Tropic.Mag.ofUnit _ _ q142 _ q141)
   have q144 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q142 _ q14 (@Tropic.Mag.leftMark q9 q142 _ q15 (@Tropic.Mag.rootMark q9 q142)))
   have q145 := Tropic.Mag.weak _ _ _ _ _ _ q121 _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q10 p) hp) (Tropic.Step.cmp_link _ q25 _ _ q136 q139) q144
   have q146 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q19 q142 _ (@Tropic.Mag.negUnit q9 q19 _ (@Tropic.Mag.ofPow q9 q19 q11 _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q12 _ (Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) 2 rfl
     (Tropic.Step.cmp_z _ _ _ _ q34)))) _ q145
   have q147 := Tropic.Mag.marked _ _ _ _ _ q43 (@Tropic.Mag.rightMark q9 q142 _ q14 (@Tropic.Mag.leftMark q9 q142 _ q15 (@Tropic.Mag.rootMark q9 q142)))
   have q148 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) _ _ q43 (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q9 q142)
   have q149 := Tropic.Mag.strong _ _ q142 _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q34 q35
   have q153 := Tropic.spot_intro q9 q19 24 (Tropic.Op.sub q9 (Slot.t s) q14) 21 rfl rfl
   have q154 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q14)) (Tropic.Op.leSub q9 (Slot.t s) q14) (And.right (@And.right _ _ hs))
   have q155 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q153 q154
   have q159 := fun (q151 : ¬Tropic.Cmp q9 q25 (Slot.t s) q14) => have q152 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) q151 :); have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 15))) q152 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))) q155 :); have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q19 _ _ _ (@Tropic.Lin.radd q9 q19 _ _
     (@Tropic.spot_intro q9 q19 24 _ 21 rfl rfl) q14 _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) _ _ q120 (@Tropic.Op.subRow q9 _ q14))) _ q156 :);
     (Tropic.Lin.finish q9 q19 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 21 25)) q120 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 24)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 21 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))))) q157 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q9 q69 (Slot.t s)) (Slot.t_pos s)) :)
   have q160 := Tropic.Mag.weak _ _ _ _ _ _ q120 _ _ (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) (Classical.byContradiction q159) q124 (Tropic.Mag.twoMark q9 q142)
   have q166 := Tropic.Mag.marked _ _ _ _ _ q78 (@Tropic.Mag.rightMark q9 q142 _ q15 (@Tropic.Mag.rootMark q9 q142))
   have q167 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q9 q19 18 q15 21 rfl rfl) _ _ q78 (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q9 q142)
   have q168 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q142 _ q77) _ (Tropic.Mag.plus _ _ _ _ q166 _ q167)
   have q169 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 18 q15 21 rfl rfl) q76 q35 _ q168 (@Tropic.checked q9 q19 _ 21 rfl rfl)
   have q170 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q142 _ q14 (@Tropic.Mag.leftMark q9 q142 _ q15 (@Tropic.Mag.rootMark q9 q142)))
   have q171 := Tropic.Mag.weak _ _ _ q25 _ _ q84 _ _ q86 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q9 q142)
   have q172 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q170) _ q171
   have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q142 _ q77) _ q172
   have q174 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ q84 q85 q35 _ q173 (@Tropic.checked q9 q19 _ 21 rfl rfl)
   have q176 := fun (q119 : Tropic.Cmp q9 q25 q12 (Slot.t s * HPrime.log p)) => have q150 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) _ _ q118 q119 q38 (Tropic.Mag.twoMark q9 q142) :);
     have q161 := (Tropic.Mag.plus _ _ _ _ q149 _ (Tropic.Mag.plus _ _ _ _ q150 _ q160) :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q147 _ q148) _ q161 :); have q163 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q143 _ q146) _ q162 :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) _ _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q34 q35 _ q163
     (@Tropic.checked q9 q19 _ 21 rfl rfl) :); have q165 := (Tropic.Mag.joinOut _ _ _ _ q164 (@Tropic.Mag.forceOut q9 q19 q142 q46 q13 _ (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) q14 _
     (Tropic.spot_intro q9 q19 15 q14 21 rfl rfl) q47 q35 _ (@Tropic.Mag.plus q9 q19 q142 _ (@Tropic.Mag.ofUnit q9 q19 q142 _ q77) _ (Tropic.Mag.plus _ _ _ _ q147 _ q148)) (@Tropic.checked q9 q19 _ 21 rfl rfl)) :);
     have q175 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q169) q174 :); (Tropic.Mag.finish _ _ q175 :)
   have q178 := Tropic.spot_intro q9 q19 10 (Tropic.Op.sub q9 q12 (hintCast (hnatCast (countMaster z p)) * HPrime.log p / hnatCast q10.n)) 21 rfl rfl
   have q179 := @Iff.mp (wideMaster z ≤ fare z p (hnatCast (countMaster z p))) (Tropic.Good q9 true true (Tropic.Op.sub q9 q12 (hintCast (hnatCast (countMaster z p)) * HPrime.log p / hnatCast q10.n))) (@Tropic.Op.leSub q9 q12 _) l
   have q184 := fun (q182 : Tropic.Good q9 true true q12) => Tropic.Step.cmp_z _ _ _ _ q34 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q11 q12 1 rfl) (@Tropic.Step.sign_zero q9 q12 (@Tropic.Step.pow_even q9 q11 q12 1 rfl) q182))
   have q188 := Tropic.Mag.ofUnit _ _ q26 _ (@Tropic.Mag.negUnit q9 q19 _ (@Tropic.Mag.ofPow q9 q19 q11 _ (Tropic.spot_intro q9 q19 2 q11 21 rfl rfl) q12 _ (Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q34)))
   have q189 := Tropic.Mag.ofUnit _ _ q26 _ q77
   have q191 := Tropic.spot_intro q9 q19 0 (ask z p s - Slot.t s * HPrime.log p) 21 rfl rfl
   have q192 := @Iff.mp _ (¬Tropic.Cmp q9 q26 q13 (ask z p s - Slot.t s * HPrime.log p)) (@Iff.refl _) (ask_approx _ hp s)
   have q193 := Tropic.checked q9 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q195 := fun (q1 : ¬q6 ≤ fare z p (hnatCast (countMaster z p))) => have q114 := (fun (q112 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q6 (hintCast (hnatCast (countMaster z p)) * HPrime.log p / hnatCast q10.n))) => q1
     (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q6 _) (@Tropic.Step.sign_cover q9 _ q112)) :); have q115 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q9 q19 7 _ 21 rfl rfl) (Classical.byContradiction q114) :);
     have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q111 (Tropic.Pack.spot (Nat.pow 21 7)) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q23) _ q116 :);
     have q186 := (fun (q7 : ¬Tropic.Promo q9 true q12 (ask z p s - Slot.t s * HPrime.log p)) => have q177 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q19 0 _ 21 rfl rfl) q7 :); have q180 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q178 q179) :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 9))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q118 q176) _ q180 :); (Tropic.Lin.finish q9 q19 true q12 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro q9 _ 3 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 21 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Lin.plus _ _ _ _ _ q117 _ q181) 0 (@Tropic.checked q9 q19 _ 21 rfl rfl) q184 :) :); have q187 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q186) :); have q190 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q189 _ q188) _ (@Tropic.Mag.plus q9 q19 q26 _ (@Tropic.Mag.times q9 q19 q26 _ q107 2) _ (@Tropic.Mag.weak q9 q19 q26 q25 q12 _
     (Tropic.spot_intro q9 q19 3 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q9 q19 0 _ 21 rfl rfl) q187 q38 (@Tropic.Mag.twoMark q9 q26))) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _ q191 _ _
     (Tropic.spot_intro q9 q19 1 q13 21 rfl rfl) q192 (Tropic.Step.cmp_link _ q25 _ _ q187 q38) _ q190 q193 :); (Tropic.Mag.finish _ _ q194 :)
   exact Classical.byContradiction q195)

lemma sea_plain : z.sea ≤ z.stroke 8 ◃ z.plain (p := p) s := by
  have e : z.earth ≤ z.plain (p := p) s := by rw [plain_eq]; exact le_sup_left
  rw [sea_formula]
  exact sup_le ((Wind.mono _ e).trans (z.master_plain hp hs)) (Wind.mono _ e)


lemma sea_berth {a} (ha : z.Light a) {i} (l : i < 8) :
    z.sea ≤ z.stroke i ◃ z.berth (p := p) s a :=
  (z.sea_plain hp hs).trans (z.stroke_inward hp hs (by (set_option backward.isDefEq.respectTransparency false in
                                                        have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                        have q6 := fun (q2 : ¬Tropic.Cmp q4 (Scale.v (buoy z)) (hintCast (Mode.shift Mode.canon) / hnatCast z.n) (Tropic.Step.one q4)) => Tropic.Step.cmp_z _ _ _ _ q2
                                                          (@Tropic.Step.prod_left q4 _ _ _ (@Tropic.Op.divRow q4 _ _) cast_shift_canon)
                                                        have q7 := fun (q1 : ¬Light z Mode.canon) => q1 (Classical.byContradiction q6)
                                                        exact Classical.byContradiction q7)) ha l)

omit hp hs in
lemma plain_roof {K : z.soil p} (h : z.ghost s ≤ K) :
    z.plain s ≤ K ⊔ z.earth := by rw [plain_eq,sup_comm]; exact sup_le_sup h le_rfl


end Params
end OAI.NumberTheory.RankCircuits.Square
