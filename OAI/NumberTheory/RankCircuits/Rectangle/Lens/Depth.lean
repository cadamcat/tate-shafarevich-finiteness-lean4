-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: geometric layer -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Polaris
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Rule
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Digits
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Slack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {z} {s t : Slot} {k : ℕˢ}

namespace Pairing
variable (h : z.Pairing s t p k)
include h

lemma joint_sea {i} (l : i ≤ 8) :
    z.sea ≤ z.stroke i ◃ z.joint (p := p) s t := by
  have hs := h.low; have ht := h.high; have hp := h.has
  refine le_trans ?_ (z.stroke_anti l _)
  have b := z.earth_joint (p := p) s t
  rw [sea_formula]
  refine sup_le ((Wind.mono _ b).trans (h.joint_vs (fun c y => ?_))) (Wind.mono _ b)
  have k : z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q3 := Cell.height c (ieval (rhythm z 8) c)
   let q4 := Cell.pitch c t
   let q5 := q3 * q4
   let q6 := fare z p (hnatCast (countMaster z p)) - (ask z p s + ask z p t)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := z.bar
   let q11 := q10 ^ 2
   let q12 := HPrime.log p
   let q13 := Tropic.Step.one q9
   let q14 := slotCap z
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 := q3 - 2 * q10
   let q17 := Tropic.Op.inv q9 2
   let q18 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 17 (Tropic.fork q9 8 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => ask z p t - Slot.t t * q12) fun h => q13) (Tropic.fork q9 2 (fun h => q10) fun h =>
                                      q11)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => ask z p s) fun h => ask z p t) (Tropic.fork q9 6 (fun h => ask z p s + ask z p t) (Tropic.fork q9 7 (fun h => q6) fun h => hintCast (hnatCast
                                      (countMaster z p)) * q12 / hnatCast z.n)))) (Tropic.fork q9 12 (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9 q5 q6) fun h => q5) (Tropic.fork q9 11 (fun h =>
                                      ask z p s - Slot.t s * q12) fun h => Slot.t s * q12)) (Tropic.fork q9 14 (Tropic.fork q9 13 (fun h => Slot.t t * q12) fun h => Tropic.Op.sub q9 q11 (hintCast (hnatCast
                                      (countMaster z p)) * q12 / hnatCast z.n)) (Tropic.fork q9 15 (fun h => Tropic.Op.sub q9 (HB.b (Slot.I t)) q4) (Tropic.fork q9 16 (fun h => q4) fun h => HB.b (Slot.I t)))))) (Tropic.fork q9 26
     (Tropic.fork q9 21 (Tropic.fork q9 19 (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 (HB.b (Slot.I t)) q14) fun h => q14) (Tropic.fork q9 20 (fun h => q3) fun h => Tropic.Step.cost q9 q14)) (Tropic.fork q9 23 (Tropic.fork q9 22
     (fun h => floorWide z) fun h => Tropic.Step.cost q9 (floorWide z)) (Tropic.fork q9 24 (fun h => Scale.v (d z)) (Tropic.fork q9 25 (fun h => Tropic.Step.cost q9 (Scale.v (d z))) fun h => 2 * q10)))) (Tropic.fork q9 30 (Tropic.fork q9 28
     (Tropic.fork q9 27 (fun h => q16) fun h => Tropic.Op.sub q9 (Slot.t s) q14) (Tropic.fork q9 29 (fun h => Slot.t s) fun h => q12)) (Tropic.fork q9 32 (Tropic.fork q9 31 (fun h => 1 / 2) fun h => q17) (Tropic.fork q9 33 (fun h =>
     Tropic.Op.sub q9 (1 / 2) q12) (Tropic.fork q9 34 (fun h => Tropic.Op.sub q9 (Slot.t t) q14) fun h => Slot.t t))))) }
   have q19 := Tropic.spot_intro q9 q18 6 (ask z p s + ask z p t) 27 rfl rfl
   have q20 := Tropic.spot_intro q9 q18 8 (hintCast (hnatCast (countMaster z p)) * q12 / hnatCast z.n) 27 rfl rfl
   have q21 := Tropic.Op.subRow q9 (hintCast (hnatCast (countMaster z p)) * q12 / hnatCast z.n) (ask z p s + ask z p t)
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 7 q6 27 rfl rfl) _ _ q19 _ _ q20 q21
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 9 _ 27 rfl rfl) q6 _ (Tropic.spot_intro q9 q18 7 q6 27 rfl rfl) q5 _ (@Tropic.spot_intro q9 q18 10 q5 27 rfl rfl) (@Tropic.Op.subRow q9 q5 q6))
   have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 5 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 6 _ 27 rfl rfl) rfl) _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 4 _ 27 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
     (@Tropic.Lin.rzPlus q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 13 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 5 _ 27 rfl rfl) (@Tropic.Op.subRow q9 _ _)) _
     (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 14 _ 27 rfl rfl) _ _ q20 q11 _ (@Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) (@Tropic.Op.subRow q9 q11 _)))
   have q26 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q25)
   let q28 := Tropic.Step.two q9
   let q29 := Scale.v z.G
   have q30 := @Iff.mp _ (¬Tropic.Cmp q9 q29 q13 q16) (@Iff.refl _) (@beats_full qi1 z p c)
   have q32 := Tropic.Op.scaleMul q9 2 q10 (2 * q10) 1 2 rfl (Tropic.Op.castRow q9 2)
   have q33 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 26 (2 * q10) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) _ _ q32
   have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q18 27 q16 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 26 (2 * q10) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 20 q3 27 rfl rfl) (Tropic.Op.subRow q9 q3 (2 * q10))
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ q34
   have q37 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (d z)) q10 q13) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
   have q38 := Tropic.Step.cmp_link q9 (Scale.v z.r) q10 q13 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q37)
   have q41 := fun (q39 : Tropic.Good q9 false false q11) => Tropic.Step.cmp_z _ _ _ _ q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q10 q11 1 rfl) q39)
   let q43 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Scale.v (d z)) q14) (floorWide z)
   have q45 := Tropic.Mag.ofUnit _ _ q43 _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofPow q9 q18 q10 _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q11 _ (@Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q37)))
   have q46 := Tropic.spot_intro q9 q18 21 (Tropic.Step.cost q9 q14) 27 rfl rfl
   have q47 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q43 _ _ (@Tropic.Mag.rootMark q9 q43))
   have q48 := Tropic.Mag.plus _ _ _ _ q45 _ (Tropic.Mag.marked _ _ _ _ _ q46 q47)
   let q49 := Scale.v z.u
   have q50 := @Iff.mp _ (¬Tropic.Cmp q9 q49 q14 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q51 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q9 q43)
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q18 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 15 _ 27 rfl rfl) q4 _ (Tropic.spot_intro q9 q18 16 q4 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 17 _ 27 rfl rfl)
     (@Tropic.Op.subRow q9 _ q4))) _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 18 _ 27 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q18 17 _ 27 rfl rfl) (@Tropic.Op.subRow q9 _ q14))
   have q61 := fun (q59 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (HB.b (Slot.I t)) q4)) => Iff.mp (Tropic.Op.ltNot q9 q4 (HB.b (Slot.I t))) (And.right (@Cell.Lit.pitch qi1 _ _ _ _ y ht)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q4)
     (@Tropic.Step.sign_cover q9 _ q59))
   have q62 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q9 q18 15 _ 27 rfl rfl) (Classical.byContradiction q61)
   have q63 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q58) (Tropic.Pack.spot (Nat.pow 27 15)) q62
   have q65 := Tropic.spot_intro q9 q18 18 (Tropic.Op.sub q9 (HB.b (Slot.I t)) q14) 27 rfl rfl
   have q66 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (HB.b (Slot.I t)) q14)) (Tropic.Op.leSub q9 (HB.b (Slot.I t)) q14) (@And.left _ _ ht)
   have q69 := fun (q57 : ¬Tropic.Promo q9 true q4 q14) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) q57 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 19))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 18))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q65 q66) :);
     (Tropic.Lin.finish q9 q18 true q4 true (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.spot_intro q9 q18 16 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot
        (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 18))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q67) 0 (@Tropic.checked q9 q18 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q4) (@Cell.pitch_pos qi1 z p c t)) :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   let q72 := Tropic.Step.zero q9
   have q74 := fun (q71 : Tropic.Good q9 false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good q9 true true q4) (Tropic.Op.ltNot q9 q72 q4) (@Cell.pitch_pos qi1 z p c t) (Tropic.Step.of_zero q9 q4 true q71)
   have q75 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q9 q18 16 q4 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) q70 q74 (Tropic.Mag.twoMark q9 q43)
   have q79 := Tropic.spot_intro q9 q18 22 (floorWide z) 27 rfl rfl
   have q80 := @Iff.mp _ (¬Tropic.Cmp q9 q14 (floorWide z) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl)
   have q82 := Tropic.spot_intro q9 q18 23 (Tropic.Step.cost q9 (floorWide z)) 27 rfl rfl
   have q83 := Tropic.Mag.marked _ _ _ _ _ q82 (@Tropic.Mag.rightMark q9 q43 _ _ (@Tropic.Mag.rootMark q9 q43))
   have q84 := @Iff.mp _ (¬Tropic.Cmp q9 q49 (floorWide z) q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q85 := Tropic.Mag.weak _ _ _ q28 _ _ q79 _ _ q82 (Tropic.Step.cost_lb q9 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q9 q43)
   have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q81) _ (Tropic.Mag.plus _ _ _ _ q83 _ q85)
   have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ q79 q80 q38 _ q86 (@Tropic.checked q9 q18 _ 27 rfl rfl)
   have q88 := Tropic.spot_intro q9 q18 24 (Scale.v (d z)) 27 rfl rfl
   have q89 := @Iff.mp _ (¬Tropic.Cmp q9 (floorWide z) (Scale.v (d z)) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q90 := Tropic.spot_intro q9 q18 25 (Tropic.Step.cost q9 (Scale.v (d z))) 27 rfl rfl
   have q91 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q43 _ _ (@Tropic.Mag.rootMark q9 q43))
   have q92 := @Iff.mp _ (¬Tropic.Cmp q9 q49 (Scale.v (d z)) q13) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
   have q93 := Tropic.Mag.weak _ _ _ q28 _ _ q88 _ _ q90 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q9 q43)
   have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q90 q91) _ q93
   have q95 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q81) _ q94
   have q96 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ q88 q89 q38 _ q95 (@Tropic.checked q9 q18 _ 27 rfl rfl)
   have q105 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 8) c)
   have q111 := Tropic.Mag.strong _ _ q29 _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) q38
   have q114 := fun (q27 : Tropic.Cmp q9 q28 q11 q5) => have q42 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q18 20 q3 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 16 q4 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 10 q5 27 rfl rfl) rfl
     (Tropic.Step.cmp_link _ _ _ _ q27 q41) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ (@Tropic.Mag.ofOne q9 q18 _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl))) _ (Tropic.Mag.ofUnit _ _ q43 _ q42) :);
     have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 10 q5 27 rfl rfl) q27 q41 (Tropic.Mag.twoMark q9 q43) :); have q55 := (fun (q53 : Tropic.Good q9 false false q3) =>
     Tropic.Step.cmp_link _ _ _ _ q27 q41 (Tropic.Step.prod_left q9 q3 q4 q5 rfl q53) :); have q98 := (fun (q36 : Tropic.Cmp q9 q28 q3 q10) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 20 q3 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q36 q55 (Tropic.Mag.twoMark q9 q43) :); have q76 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) _ (Tropic.Mag.plus _ _ _ _ q56 _ q75) :); have q77 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q44 _ q48) _ q76 :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
     (@gaps_d z))) q38 _ q77 (@Tropic.checked q9 q18 _ 27 rfl rfl) :); have q97 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q87) q96 :); (Tropic.Mag.finish _ _ q97 :) :);
     have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q98 :); have q100 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q99 2 :); have q107 := (fun
     (q104 : Tropic.Good q9 true true q3) => have q106 := (Tropic.Step.prod_left q9 q3 q4 q5 rfl (Tropic.Step.sign_zero q9 q3 q105 q104) :); (Tropic.Step.cmp_link _ _ _ _ q27 q41 q106 :) :); have q109 := (fun
     (q31 : ¬Tropic.Promo q9 true q3 q16) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 27 q16 27 rfl rfl) q31 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ q100 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 27))) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q35) _ q102 :); (Tropic.Lin.finish q9 q18 true q3 true (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.spot_intro q9 q18 20 q3 27 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) q103 0 (@Tropic.checked q9 q18 _ 27 rfl rfl) q107 :) :); have q110 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q109) :);
     have q112 := (Tropic.Mag.plus _ _ _ _ q111 _ (@Tropic.Mag.plus q9 q18 q29 _ (@Tropic.Mag.strong q9 q18 q29 q28 q10 _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q3 _ (Tropic.spot_intro q9 q18 20 q3 27 rfl rfl) q98
     (Tropic.Step.cmp_z _ _ _ _ q37)) _ (@Tropic.Mag.weak q9 q18 q29 q28 q3 _ (Tropic.spot_intro q9 q18 20 q3 27 rfl rfl) q16 _ (Tropic.spot_intro q9 q18 27 q16 27 rfl rfl) q110 q55 (@Tropic.Mag.twoMark q9 q29))) :);
     have q113 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 27 q16 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) q30 (Tropic.Step.cmp_link _ q28 _ _ q110 q55) _ q112 (@Tropic.checked q9 q18 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q113 :)
   have q115 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 10 q5 27 rfl rfl) q114
   have q116 := Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q115
   have q121 := Tropic.spot_intro q9 q18 12 (Slot.t s * q12) 27 rfl rfl
   have q123 := Tropic.spot_intro q9 q18 29 (Slot.t s) 27 rfl rfl
   have q126 := fun (q124 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q72 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9 (Slot.t s) true q124)
   have q128 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q13 2) (Tropic.Op.oneRow q9)
   have q129 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q18 31 (1 / 2) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 32 q17 27 rfl rfl) _ _ q128
   have q130 := Tropic.Lin.rzPlus _ _ _ q129 _ (@Tropic.Lin.radd q9 q18 _ _ (@Tropic.spot_intro q9 q18 33 _ 27 rfl rfl) q12 _ (Tropic.spot_intro q9 q18 30 q12 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 31 (1 / 2) 27 rfl rfl)
     (@Tropic.Op.subRow q9 _ q12))
   have q132 := Tropic.spot_intro q9 q18 33 (Tropic.Op.sub q9 (1 / 2) q12) 27 rfl rfl
   have q133 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q12)) (Tropic.Op.leSub q9 (1 / 2) q12) (And.left (HPrime.log_bounds p))
   have q136 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
   have q138 := fun (q127 : ¬Tropic.Promo q9 true q17 q12) => have q131 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q18 30 q12 27 rfl rfl) q127 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 30))) q131 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 33))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q132 q133) :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q130) _ q134 :);
     (Tropic.Lin.finish q9 q18 true q17 true (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.spot_intro q9 q18 32 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 31)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 32)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 33)) (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 27 31))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 33))))) q135 0 (@Tropic.checked q9 q18 _ 27 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q136) :)
   have q139 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138)
   have q142 := fun (q140 : Tropic.Good q9 false false q17) => Tropic.Op.scalePos _ _ _ _ q136 (Tropic.Step.of_zero _ _ true q140)
   have q143 := Tropic.Step.prod_nz q9 (Slot.t s) q12 (Slot.t s * q12) rfl q126 (Tropic.Step.cmp_link _ q28 _ _ q139 q142)
   have q144 := Tropic.Mag.ofMul _ _ _ _ q123 _ _ (Tropic.spot_intro q9 q18 30 q12 27 rfl rfl) _ _ q121 rfl q143
   let q145 := Tropic.Mag.join q9 q43 q49
   have q146 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 _ _ q81) _ (Tropic.Mag.ofUnit _ _ q145 _ q144)
   have q147 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q145 _ _ (@Tropic.Mag.leftMark q9 q145 q43 q49 (@Tropic.Mag.rootMark q9 q145)))
   have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q18 q145 _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofPow q9 q18 q10 _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) 2 rfl
     (Tropic.Step.cmp_z _ _ _ _ q37)))) _ (Tropic.Mag.marked _ _ _ _ _ q46 q147)
   have q149 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q14) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q9 q145)
   have q150 := Tropic.Op.impApp _ _ (Settings.on_p z.toSettings p) hp
   have q151 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q145)
   have q152 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 30 q12 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) q150 (Tropic.Step.cmp_link _ q28 _ _ q139 q142) q151
   have q153 := Tropic.Mag.strong _ _ q145 _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q37 q38
   have q157 := Tropic.spot_intro q9 q18 28 (Tropic.Op.sub q9 (Slot.t s) q14) 27 rfl rfl
   have q158 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q14)) (Tropic.Op.leSub q9 (Slot.t s) q14) (And.right (@And.right _ _ hs))
   have q159 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q157 q158
   have q163 := fun (q155 : ¬Tropic.Cmp q9 q28 (Slot.t s) q14) => have q156 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) q155 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 19))) q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))) q159 :); have q161 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ _ _ (@Tropic.Lin.radd q9 q18 _ _
     (@Tropic.spot_intro q9 q18 28 _ 27 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) _ _ q123 (@Tropic.Op.subRow q9 _ q14))) _ q160 :);
     (Tropic.Lin.finish q9 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 29)) q123 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))))) q161 0 (@Tropic.checked q9 q18 _ 27 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q9 q72 (Slot.t s)) (Slot.t_pos s)) :)
   have q164 := Tropic.Mag.weak _ _ _ _ _ _ q123 _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) (Classical.byContradiction q163) q126 (Tropic.Mag.twoMark q9 q145)
   have q169 := Tropic.Mag.marked _ _ _ _ _ q82 (@Tropic.Mag.rightMark q9 q145 _ _ (@Tropic.Mag.leftMark q9 q145 q43 q49 (Tropic.Mag.rootMark q9 q145)))
   have q170 := Tropic.Mag.weak _ _ _ q28 _ _ q79 _ _ q82 (Tropic.Step.cost_lb q9 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q9 q145)
   have q171 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q145 _ q81) _ (Tropic.Mag.plus _ _ _ _ q169 _ q170)
   have q172 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ q79 q80 q38 _ q171 (@Tropic.checked q9 q18 _ 27 rfl rfl)
   have q173 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q145 _ _ (@Tropic.Mag.leftMark q9 q145 q43 q49 (Tropic.Mag.rootMark q9 q145)))
   have q174 := Tropic.Mag.weak _ _ _ q28 _ _ q88 _ _ q90 (Tropic.Step.cost_lb q9 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q9 q145)
   have q175 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q90 q173) _ q174
   have q176 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q145 _ q81) _ q175
   have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ q88 q89 q38 _ q176 (@Tropic.checked q9 q18 _ 27 rfl rfl)
   have q180 := fun (q122 : Tropic.Cmp q9 q28 q11 (Slot.t s * q12)) => have q154 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) _ _ q121 q122 q41 (Tropic.Mag.twoMark q9 q145) :);
     have q165 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q154 _ q164) :); have q166 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q149 _ q152) _ q165 :); have q167 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q146 _ q148) _ q166 :); have q168 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q37 q38 _ q167
     (@Tropic.checked q9 q18 _ 27 rfl rfl) :); have q178 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q172) q177 :); have q179 := (Tropic.Mag.joinOut _ _ _ _ q178 (@Tropic.Mag.forceOut q9 q18 q145 q49 q13 _
     (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) q50 q38 _ (@Tropic.Mag.plus q9 q18 q145 _ (Tropic.Mag.ofUnit _ _ q145 _ q81) _ (@Tropic.Mag.plus q9 q18 q145 _
     (Tropic.Mag.marked _ _ _ _ _ q46 q147) _ q149)) (@Tropic.checked q9 q18 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q179 :)
   have q183 := Tropic.Mag.ofUnit _ _ q29 _ (@Tropic.Mag.negUnit q9 q18 _ (@Tropic.Mag.ofPow q9 q18 q10 _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q37)))
   have q184 := Tropic.Mag.ofUnit _ _ q29 _ q81
   have q187 := fun (q182 : Tropic.Promo q9 true q11 (ask z p s - Slot.t s * q12)) => have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q184 _ q183) _ (@Tropic.Mag.plus q9 q18 q29 _ (@Tropic.Mag.times q9 q18 q29 _
     (@Tropic.Mag.strong q9 q18 q29 _ q13 _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) q10 _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q37 q38) 2) _ (@Tropic.Mag.weak q9 q18 q29 q28 q11 _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 11 _ 27 rfl rfl) (@Tropic.Step.promo_cmp q9 q11 _ _ q182) q41 (@Tropic.Mag.twoMark q9 q29))) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 11 _ 27 rfl rfl) _ _
     (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx z p hp s)) (@Tropic.Step.cmp_link q9 q28 q11 _ (@Tropic.Step.promo_cmp q9 q11 _ _ q182) q41) _ q185 (@Tropic.checked q9 q18 _ 27 rfl rfl) :);
     (Tropic.Mag.finish _ _ q186 :)
   have q188 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q9 q18 11 _ 27 rfl rfl) q187
   have q189 := Tropic.spot_intro q9 q18 13 (Slot.t t * q12) 27 rfl rfl
   have q191 := Tropic.spot_intro q9 q18 35 (Slot.t t) 27 rfl rfl
   have q194 := fun (q192 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q72 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q9 (Slot.t t) true q192)
   have q195 := Tropic.Step.prod_nz q9 (Slot.t t) q12 (Slot.t t * q12) rfl q194 (Tropic.Step.cmp_link _ q28 _ _ q139 q142)
   have q196 := Tropic.Mag.ofMul _ _ _ _ q191 _ _ (Tropic.spot_intro q9 q18 30 q12 27 rfl rfl) _ _ q189 rfl q195
   have q197 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q145 _ q81) _ (Tropic.Mag.ofUnit _ _ q145 _ q196)
   have q201 := Tropic.spot_intro q9 q18 34 (Tropic.Op.sub q9 (Slot.t t) q14) 27 rfl rfl
   have q202 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t t) q14)) (Tropic.Op.leSub q9 (Slot.t t) q14) (And.right (@And.right _ _ ht))
   have q203 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ q201 q202
   have q207 := fun (q199 : ¬Tropic.Cmp q9 q28 (Slot.t t) q14) => have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) q199 :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 19))) q200 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34))) q203 :); have q205 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q18 _ _ _ (@Tropic.Lin.radd q9 q18 _ _
     (@Tropic.spot_intro q9 q18 34 _ 27 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) _ _ q191 (@Tropic.Op.subRow q9 _ q14))) _ q204 :);
     (Tropic.Lin.finish q9 q18 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 27 35)) q191 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 27 35)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 34))))) q205 0 (@Tropic.checked q9 q18 _ 27 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q9 q72 (Slot.t t)) (Slot.t_pos t)) :)
   have q208 := Tropic.Mag.weak _ _ _ _ _ _ q191 _ _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) (Classical.byContradiction q207) q194 (Tropic.Mag.twoMark q9 q145)
   have q215 := fun (q190 : Tropic.Cmp q9 q28 q11 (Slot.t t * q12)) => have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) _ _ q189 q190 q41 (Tropic.Mag.twoMark q9 q145) :);
     have q209 := (Tropic.Mag.plus _ _ _ _ q153 _ (Tropic.Mag.plus _ _ _ _ q198 _ q208) :); have q210 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q149 _ q152) _ q209 :); have q211 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q197 _ q148) _ q210 :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q18 2 q10 27 rfl rfl) q37 q38 _ q211
     (@Tropic.checked q9 q18 _ 27 rfl rfl) :); have q213 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q172) q177 :); have q214 := (Tropic.Mag.joinOut _ _ _ _ q213 (@Tropic.Mag.forceOut q9 q18 q145 q49 q13 _
     (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) q14 _ (Tropic.spot_intro q9 q18 19 q14 27 rfl rfl) q50 q38 _ (@Tropic.Mag.plus q9 q18 q145 _ (Tropic.Mag.ofUnit _ _ q145 _ q81) _ (@Tropic.Mag.plus q9 q18 q145 _
     (Tropic.Mag.marked _ _ _ _ _ q46 q147) _ q149)) (@Tropic.checked q9 q18 _ 27 rfl rfl)) :); (Tropic.Mag.finish _ _ q214 :)
   have q216 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q188 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q189 q215)
   have q218 := Tropic.spot_intro q9 q18 14 (Tropic.Op.sub q9 q11 (hintCast (hnatCast (countMaster z p)) * q12 / hnatCast z.n)) 27 rfl rfl
   have q219 := @Iff.mp (wideMaster z ≤ fare z p (hnatCast (countMaster z p))) (Tropic.Good q9 true true (Tropic.Op.sub q9 q11 (hintCast (hnatCast (countMaster z p)) * q12 / hnatCast z.n))) (@Tropic.Op.leSub q9 q11 _) k
   have q224 := fun (q222 : Tropic.Good q9 true true q11) => Tropic.Step.cmp_z _ _ _ _ q37 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q10 q11 1 rfl) (@Tropic.Step.sign_zero q9 q11 (@Tropic.Step.pow_even q9 q10 q11 1 rfl) q222))
   have q229 := Tropic.spot_intro q9 q18 0 (ask z p t - Slot.t t * q12) 27 rfl rfl
   have q230 := @Iff.mp _ (¬Tropic.Cmp q9 q29 q13 (ask z p t - Slot.t t * q12)) (@Iff.refl _) (ask_approx _ hp t)
   have q231 := Tropic.checked q9 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) 27 rfl rfl
   have q233 := fun (q1 : ¬q5 ≤ q6) => have q119 := (fun (q117 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q5 q6)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q5 q6) (@Tropic.Step.sign_cover q9 _ q117)) :);
     have q120 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q9 q18 9 _ 27 rfl rfl) (Classical.byContradiction q119) :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) q120 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q121 q180) :); have q226 := (fun (q7 : ¬Tropic.Promo q9 true q11 (ask z p t - Slot.t t * q12)) => have q217 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (@Tropic.spot_intro q9 q18 0 _ 27 rfl rfl) q7 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q218 q219) :); have q221 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q116 _ q181) _ (Tropic.Lin.plus _ _ _ _ _ q216 _ q220) :); (Tropic.Lin.finish q9 q18 true q11 true (Tropic.Pack.spot
     (Nat.pow 27 3)) (@Tropic.spot_intro q9 _ 3 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4))
     (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 3))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 14)))))) q221 0 (@Tropic.checked q9 q18 _ 27 rfl rfl) q224 :) :); have q227 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q226) :); have q228 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q184 _ q183) _ (@Tropic.Mag.plus q9 q18 q29 _ (@Tropic.Mag.times q9 q18 q29 _ q111 2) _ (@Tropic.Mag.weak q9 q18 q29 q28 q11 _ (Tropic.spot_intro q9 q18 3 q11 27 rfl rfl) _ _
     (@Tropic.spot_intro q9 q18 0 _ 27 rfl rfl) q227 q41 (@Tropic.Mag.twoMark q9 q29))) :); have q232 := (Tropic.Mag.forceOut _ _ _ _ _ _ q229 _ _ (Tropic.spot_intro q9 q18 1 q13 27 rfl rfl) q230
     (Tropic.Step.cmp_link _ q28 _ _ q227 q41) _ q228 q231 :); (Tropic.Mag.finish _ _ q232 :)
   exact Classical.byContradiction q233)

lemma joint_extra {x j} (hx : z.Width x) (m : z.Digits p j x)
    (l : z.G.res ((s.t+t.t)*p.log) < z.G.res x) :
    ∃ a, 0 < a ∧ ∃ d : z.Pulse p, z.Plays d a ∧
      z.ballast j ◃ z.joint s t ≤ z.gust d ◃ z.joint s t := by
  have hs := h.low; have ht := h.high; have hp := h.has
  let a := (x - (s.t+t.t)*p.log) / t.b
  have pos : 0 < z.G.res a := by unfold a; (set_option backward.isDefEq.respectTransparency false in
                                            let q2 := z.toSettings
                                            let q3 := q2.G
                                            let q4 := Slot.t s + Slot.t t
                                            let q5 := q4 * HPrime.log p
                                            let q6 := x - q5
                                            let q7 := q6 / Slot.b t
                                            let q8 := Scale.res q3 q7
                                            have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                            let q11 := slotCap z
                                            let q12 := Tropic.Step.one q10
                                            let q13 := floorWide z
                                            let q14 := Scale.v q2.h
                                            let q15 := Scale.v q3
                                            let q16 := Scale.R.val (Scale.res q3 q5)
                                            let q17 := q5 - q16
                                            let q18 := Scale.R.val (Scale.res q3 x)
                                            let q19 := Tropic.Op.sub q10 q16 q18
                                            let q20 := Tropic.Op.sub q10 q18 q16
                                            let q21 := Scale.R.val q8
                                            let q22 := q7 - q21
                                            let q23 := (Slot.a t)⁻¹
                                            have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q25 := Tropic.Op.inv q10 2
                                            let q26 := HB.a (Slot.I t)
                                            let q27 := HB.b (Slot.I t)
                                            let q28 := Tropic.Op.inv q10 q27
                                            let q29 := Tropic.Op.sub q10 q27 (2 * Slot.a t)
                                            let q30 := Tropic.Op.sub q10 q27 q26
                                            let q31 := x - q18
                                            let q32 : (Tropic.Basis q10) := { base := 23, env := Tropic.fork q10 20 (Tropic.fork q10 9 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => Tropic.Op.sub q10 (Slot.t s) q11)
                                                                                fun h => q11) (Tropic.fork q10 2 (fun h => Slot.t s) (Tropic.fork q10 3 (fun h => Tropic.Op.sub q10 (Slot.t t) q11) fun h => Slot.t t))) (Tropic.fork q10 6
                                                                                (Tropic.fork q10 5 (fun h => q4) fun h => q12) (Tropic.fork q10 7 (fun h => q5) (Tropic.fork q10 8 (fun h => HPrime.log p) fun h => Tropic.Step.cost q10 q11))))
                                                                                (Tropic.fork q10 14 (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q13) fun h => Tropic.Step.cost q10 q13) (Tropic.fork q10 12 (fun h => Scale.v (d z))
                                                                                (Tropic.fork q10 13 (fun h => Tropic.Step.cost q10 (Scale.v (d z))) fun h => q2.bar))) (Tropic.fork q10 17 (Tropic.fork q10 15 (fun h => q14)
                                                                                (Tropic.fork q10 16 (fun h => Tropic.Step.cost q10 q14) fun h => q15)) (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 q15) (Tropic.fork q10 19 (fun h =>
                                                                                q17) fun h => q19))))) (Tropic.fork q10 30 (Tropic.fork q10 25 (Tropic.fork q10 22 (Tropic.fork q10 21 (fun h => q20) fun h => q22) (Tropic.fork q10 23
                                              (fun h => q21) (Tropic.fork q10 24 (fun h => q7) fun h => Tropic.Op.sub q10 q23 q11))) (Tropic.fork q10 27 (Tropic.fork q10 26 (fun h => q23) fun h => q6) (Tropic.fork q10 28 (fun h => x)
                                              (Tropic.fork q10 29 (fun h => 1 / 2) fun h => q25)))) (Tropic.fork q10 35 (Tropic.fork q10 32 (Tropic.fork q10 31 (fun h => Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) fun h => q26)
                                              (Tropic.fork q10 33 (fun h => q27) (Tropic.fork q10 34 (fun h => q28) fun h => Tropic.Op.sub q10 q27 q11))) (Tropic.fork q10 38 (Tropic.fork q10 36 (fun h => q16) (Tropic.fork q10 37 (fun h =>
                                              q18) fun h => 2 * Slot.a t)) (Tropic.fork q10 39 (fun h => q29) (Tropic.fork q10 40 (fun h => q30) fun h => q31))))) }
                                            have q33 := Tropic.spot_intro q10 q32 0 (Tropic.Op.sub q10 (Slot.t s) q11) 23 rfl rfl
                                            have q34 := Tropic.spot_intro q10 q32 2 (Slot.t s) 23 rfl rfl
                                            have q35 := Tropic.Lin.radd _ _ _ _ q33 _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) _ _ q34 (Tropic.Op.subRow q10 (Slot.t s) q11)
                                            have q36 := Tropic.spot_intro q10 q32 3 (Tropic.Op.sub q10 (Slot.t t) q11) 23 rfl rfl
                                            have q37 := Tropic.spot_intro q10 q32 4 (Slot.t t) 23 rfl rfl
                                            have q38 := Tropic.Lin.radd _ _ _ _ q36 _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) _ _ q37 (Tropic.Op.subRow q10 (Slot.t t) q11)
                                            have q39 := Tropic.Lin.radd _ _ _ _ q34 _ _ q37 _ _ (Tropic.spot_intro q10 q32 5 q4 23 rfl rfl) rfl
                                            have q40 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
                                            let q48 := Scale.v q2.u
                                            have q49 := @Iff.mp _ (¬Tropic.Cmp q10 q48 q2.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                            let q50 := Scale.v q2.r
                                            have q51 := Tropic.Step.cmp_link q10 q50 q2.bar q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q49)
                                            have q52 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (d z)) q50) q14) q15)
                                            have q53 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q52)
                                            have q54 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                              (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.rightMark _ _ _ _ q53)
                                            have q55 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d z))) q51 _ q54 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q56 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                            have q57 := @Iff.mp _ (¬Tropic.Cmp q10 q50 q14 q12) (@Iff.refl _) (And.left (And.right q56))
                                            have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl))) _ (@Tropic.Mag.plus q10 q32 _ _
                                              (@Tropic.Mag.marked q10 q32 _ q14 _ (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q52))) _ (@Tropic.Mag.weak q10 q32 _ _ q14 _
                                              (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 q14) (@Tropic.Step.cmp_z q10 q50 q14 q12 q57)
                                              (@Tropic.Mag.twoMark q10 _)))
                                            have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) q57 q51 _ q58 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q60 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q15 q12) (@Iff.refl _) (@And.right _ _ (And.right q56))
                                            let q61 := Tropic.Step.two q10
                                            have q62 := Tropic.spot_intro q10 q32 18 (Tropic.Step.cost q10 q15) 23 rfl rfl
                                            have q63 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (d z)) q50) q14) q15)
                                            have q64 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q60) q63
                                            have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q32 _ q15 _ (@Tropic.spot_intro q10 q32 18 _ 23 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q15 q52)) _ q64
                                            have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ (@Tropic.Mag.ofOne q10 q32 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl))) _ q65
                                            have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (And.right q56))) q51 _ q66 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q68 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q59) q67
                                            have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 7 q5 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 28 x 23 rfl rfl)
                                              (Tropic.Op.subRow q10 x q5)
                                            have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q16 _
                                              (@Tropic.spot_intro q10 q32 36 q16 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) (@Tropic.Op.subRow q10 q18 q16))) _ q74
                                            have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q32 19 q17 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 36 q16 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 7 q5 23 rfl rfl)
                                              (Tropic.Op.subRow q10 q5 q16)
                                            have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q31 _ (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) q18 _
                                              (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) x _ (Tropic.spot_intro q10 q32 28 x 23 rfl rfl) (@Tropic.Op.subRow q10 x q18)))
                                            have q78 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q75 _ q77)
                                            let q82 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 (Scale.v (d z))) q50) q14) q11) q13
                                            have q83 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q82)
                                            have q84 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q83)
                                            have q85 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q84)
                                            let q88 := Tropic.Step.zero q10
                                            have q92 := fun (q87 : Tropic.Good q10 false false q26) => have q89 := (Iff.mpr (Tropic.Step.inv_good q10 q26 q23 rfl false false) q87 :); have q90 := (Iff.mp
                                              (Tropic.Step.inv_good q10 q26 q23 rfl true true) (Tropic.Step.of_zero q10 q23 true q89) :);
                                              (@Iff.mp (0 < q26) (¬Tropic.Good q10 true true q26) (Tropic.Op.ltNot q10 q88 q26) (HB.a_pos (Slot.I t)) q90 :)
                                            have q93 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q32 32 q26 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 26 q23 23 rfl rfl) rfl q92
                                            have q96 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q30 _ (@Tropic.spot_intro q10 q32 40 q30 23 rfl rfl) q26 _
                                              (Tropic.spot_intro q10 q32 32 q26 23 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (@Tropic.Op.subRow q10 q27 q26))) 2
                                            have q97 := Tropic.spot_intro q10 q32 38 (2 * Slot.a t) 23 rfl rfl
                                            have q98 := Tropic.Op.scaleMul q10 2 q26 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q10 2)
                                            have q99 := Tropic.Lin.rscale _ _ _ _ q97 _ _ (Tropic.spot_intro q10 q32 32 q26 23 rfl rfl) _ _ q98
                                            have q100 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q32 39 q29 23 rfl rfl) _ _ q97 _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (Tropic.Op.subRow q10 q27 (2 * Slot.a t))
                                            have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q99) _ q100
                                            have q102 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q101)
                                            have q106 := fun (q104 : ¬Tropic.Good q10 true false q30) => Iff.mp (Tropic.Op.ltNot q10 q26 q27) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q27 q26)
                                              (@Tropic.Step.sign_cover q10 q30 q104))
                                            have q107 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q10 q32 40 q30 23 rfl rfl) (Classical.byContradiction q106)
                                            have q108 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 40)) q107 2
                                            have q120 := fun (q117 : Tropic.Good q10 false false q20) => have q118 := (@Iff.mpr _ (Tropic.Good q10 true true q20) (Tropic.Op.leSub q10 q18 q16) (Tropic.Step.of_zero _ _ true q117) :);
                                              (Iff.mp (Tropic.Op.ltNot q10 q16 q18) (Iff.mp (@RTrop.lt q3 _ _) l) q118 :)
                                            have q128 := Tropic.spot_intro q10 q32 9 (Tropic.Step.cost q10 q11) 23 rfl rfl
                                            have q129 := Tropic.Mag.marked _ _ _ _ _ q128 (@Tropic.Mag.rightMark q10 q82 _ q11 q83)
                                            have q130 := @Iff.mp _ (¬Tropic.Cmp q10 q48 q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                            have q131 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) _ _ q128 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q130) (Tropic.Mag.twoMark q10 q82)
                                            have q135 := Tropic.spot_intro q10 q32 25 (Tropic.Op.sub q10 q23 q11) 23 rfl rfl
                                            have q136 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q23 q11)) (Tropic.Op.leSub q10 q23 q11) (And.left (@And.right _ _ ht))
                                            have q141 := fun (q139 : Tropic.Good q10 true true q23) => @Iff.mp (0 < q26) (¬Tropic.Good q10 true true q26) (Tropic.Op.ltNot q10 q88 q26) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                              (Tropic.Step.inv_good q10 q26 q23 rfl true true) q139)
                                            have q143 := fun (q133 : ¬Tropic.Cmp q10 q61 q23 q11) => have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q133 :);
                                              have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q134 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25)))
                                              (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q135 q136) :); have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q23 _ (@Tropic.Lin.radd q10 q32 _ _
                                              (@Tropic.spot_intro q10 q32 25 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q23 _ (Tropic.spot_intro q10 q32 26 q23 23 rfl rfl) (@Tropic.Op.subRow q10 q23 q11))) _ q137 :);
                                              (Tropic.Lin.finish q10 q32 true q23 true (Tropic.Pack.spot (Nat.pow 23 26)) (Tropic.spot_intro q10 q32 26 q23 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))))) q138 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) q141 :)
                                            have q146 := fun (q144 : Tropic.Good q10 false false q23) => @Iff.mp (0 < q26) (¬Tropic.Good q10 true true q26) (Tropic.Op.ltNot q10 q88 q26) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                              (Tropic.Step.inv_good q10 q26 q23 rfl true true) (@Tropic.Step.of_zero q10 q23 _ q144))
                                            have q147 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 26 q23 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) (Classical.byContradiction q143) q146
                                              (Tropic.Mag.twoMark q10 q82)
                                            have q154 := fun (q152 : ¬Tropic.Good q10 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q10 true true (Slot.t t)) (Tropic.Op.ltNot q10 q88 (Slot.t t)) (Slot.t_pos t)
                                              (Tropic.Step.sign_cover _ _ q152)
                                            have q155 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q37 (Classical.byContradiction q154)
                                            have q160 := fun (q151 : ¬Tropic.Promo q10 true (Slot.t s) q4) => have q156 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 5 q4 23 rfl rfl) q151 :);
                                              have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q155 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q156 :); have q158 := (Tropic.Lin.plus _ _ _ _ _
                                              (@Tropic.Lin.ofZero q10 q32 _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ q39)) _ q157 :);
                                              (Tropic.Lin.finish q10 q32 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) q34 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                 (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 5))))) q158 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q10 q88 _) (@Slot.t_pos s)) :)
                                            have q162 := fun (q150 : ¬Tropic.Good q10 true false q4) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q160) (Tropic.Step.sign_cover _ _ q150)
                                            have q165 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q12 2) (Tropic.Op.oneRow q10)
                                            have q166 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q32 29 (1 / 2) 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 30 q25 23 rfl rfl) _ _ q165
                                            have q167 := Tropic.Lin.rzPlus _ _ _ q166 _ (@Tropic.Lin.radd q10 q32 _ _ (@Tropic.spot_intro q10 q32 31 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 8 _ 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 29 (1 / 2) 23 rfl rfl) (@Tropic.Op.subRow q10 _ _))
                                            have q168 := Tropic.spot_intro q10 q32 8 (HPrime.log p) 23 rfl rfl
                                            have q169 := Tropic.spot_intro q10 q32 31 (Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) 23 rfl rfl
                                            have q170 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q10 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                            have q173 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                            have q175 := fun (q164 : ¬Tropic.Promo q10 true q25 (HPrime.log p)) => have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q168 q164) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q169 q170) :); have q172 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q25 _ q167) _ q171 :); (Tropic.Lin.finish q10 q32 true q25 true (Tropic.Pack.spot (Nat.pow 23 30)) (Tropic.spot_intro q10 q32 30 q25 23 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 23 30)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))))) q172 0 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                                                                                    (Tropic.Op.scalePos _ _ _ _ q173) :)
                                            have q177 := fun (q163 : ¬Tropic.Good q10 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q175) (Tropic.Step.sign_cover _ _ q163)
                                            have q178 := Tropic.Step.prod_sign q10 q4 (HPrime.log p) q5 rfl false false (Classical.byContradiction q162) (Classical.byContradiction q177)
                                            have q179 := Tropic.Lin.ofGood _ _ _ q6 false _ _ (Tropic.spot_intro q10 q32 7 q5 23 rfl rfl) q178
                                            have q189 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                              (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rightMark q10 q82 _ q50 q84)
                                            have q190 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d z))) q51 _ q189 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q191 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl)
                                            have q192 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q191) _ (@Tropic.Mag.plus q10 q32 q82 _ (@Tropic.Mag.marked q10 q32 q82 q14 _ (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl)
                                              (@Tropic.Mag.rightMark q10 q82 _ q14 (Tropic.Mag.leftMark _ _ _ _ q83))) _ (@Tropic.Mag.weak q10 q32 q82 q61 q14 _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) _ _
                                              (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 q14) (@Tropic.Step.cmp_z q10 q50 q14 q12 q57) (Tropic.Mag.twoMark q10 q82)))
                                            have q193 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) q57 q51 _ q192 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q195 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q191) _ (@Tropic.Mag.plus q10 q32 q82 _ (@Tropic.Mag.marked q10 q32 q82 q15 _ q62 (@Tropic.Mag.leftMark q10 q82 q15 _
                                              (Tropic.Mag.leftMark _ _ _ _ q84))) _ (@Tropic.Mag.weak q10 q32 q82 q61 q15 _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q60)
                                              (Tropic.Mag.twoMark q10 q82)))
                                            have q196 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) q60 q51 _ q195 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q197 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q13 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                            have q198 := Tropic.spot_intro q10 q32 11 (Tropic.Step.cost q10 q13) 23 rfl rfl
                                            have q199 := Tropic.Mag.marked _ _ _ _ _ q198 (@Tropic.Mag.rightMark q10 q82 _ q13 (Tropic.Mag.rootMark q10 q82))
                                            have q200 := @Iff.mp _ (¬Tropic.Cmp q10 q48 q13 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                            have q201 := Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q10 q32 10 q13 23 rfl rfl) _ _ q198 (Tropic.Step.cost_lb q10 q13) (Tropic.Step.cmp_z _ _ _ _ q200) (Tropic.Mag.twoMark q10 q82)
                                            have q202 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q191) _ (Tropic.Mag.plus _ _ _ _ q199 _ q201)
                                            have q203 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 10 q13 23 rfl rfl) q197 q51 _ q202 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q205 := Tropic.spot_intro q10 q32 12 (Scale.v (d z)) 23 rfl rfl
                                            have q206 := @Iff.mp _ (¬Tropic.Cmp q10 q13 (Scale.v (d z)) q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                            have q207 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q191) _ (@Tropic.Mag.plus q10 q32 q82 _ (@Tropic.Mag.marked q10 q32 q82 _ _ (@Tropic.spot_intro q10 q32 13 _ 23 rfl rfl) q85) _
                                              (@Tropic.Mag.weak q10 q32 q82 q61 _ _ q205 _ _ (@Tropic.spot_intro q10 q32 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 _) (@Tropic.Step.cmp_z q10 q13 _ q12 q206) (Tropic.Mag.twoMark q10 q82)))
                                            have q208 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ q205 q206 q51 _ q207 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q237 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q16 _
                                              (Tropic.spot_intro q10 q32 36 q16 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) (@Tropic.Op.subRow q10 q18 q16))) _ (@Tropic.Lin.rzNeg q10 q32 _
                                              (@Tropic.Lin.radd q10 q32 q19 _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q10 q32 36 q16 23 rfl rfl)
                                              (@Tropic.Op.subRow q10 q16 q18)))
                                            have q242 := fun (q240 : Tropic.Good q10 true true q20) => Iff.mp (Tropic.Op.ltNot q10 q16 q18) (Iff.mp (@RTrop.lt q3 _ _) l) (@Iff.mpr _ _ (Tropic.Op.leSub q10 q18 q16) q240)
                                            have q244 := fun (q236 : ¬Tropic.Promo q10 false q20 q19) => have q238 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) q236 :);
                                              have q239 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q237) (Tropic.Pack.spot (Nat.pow 23 20)) q238 :);
                                              (Tropic.Lin.finish q10 q32 true q20 true (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 37))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 36)))))) (Tropic.Pack.spot (Nat.pow 23 20))) q239 0
                                                 (@Tropic.checked q10 q32 _ 23 rfl rfl) q242 :)
                                            have q245 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q244)
                                            have q247 := fun (q235 : q16 = q18) => Tropic.Step.cmp_link _ q61 _ _ q245 q120 (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q16 q18) q235)
                                            have q248 := Tropic.Op.impApp _ _ (@Scale.R.gap q3 _ _) (Iff.mpr (@Iff.refl _) q247)
                                            have q250 := fun (q234 : ¬Tropic.Cmp q10 q15 q12 q19) => @Iff.mp _ (¬¬Grow q15 1 (q16 - q18)) (@Iff.refl _) q248 (@Iff.mpr _ _ (@Iff.refl _) q234)
                                            have q251 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q11) q13) (Scale.v (d z))) q50) q14)
                                            have q252 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q251)
                                            have q253 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q252)
                                            have q254 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) (Classical.byContradiction q250) q51
                                              (Tropic.Mag.leftMark _ _ _ _ q253)
                                            have q258 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzPlus q10 q32 _ (@Tropic.Lin.radd q10 q32 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q16 _
                                              (Tropic.spot_intro q10 q32 36 q16 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) (@Tropic.Op.subRow q10 q18 q16)) _ (@Tropic.Lin.radd q10 q32 q19 _
                                              (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) q16 _ (Tropic.spot_intro q10 q32 36 q16 23 rfl rfl) (@Tropic.Op.subRow q10 q16 q18)))
                                            have q261 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q244)
                                            have q263 := fun (q257 : ¬Tropic.Cmp q10 q61 q19 q20) => have q259 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q257 :);
                                              have q260 := (Tropic.Lin.plus _ _ _ _ _ q258 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q259 :);
                                              (Tropic.Lin.finish q10 q32 true q19 false (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 37)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 23 20)) (Tropic.Pack.spot (Nat.pow 23 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 36))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))) q260 0
                                                 (@Tropic.checked q10 q32 _ 23 rfl rfl) q261 :)
                                            have q264 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q11) q13) (Scale.v (d z))) q50) q14)
                                            have q265 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Classical.byContradiction q263)
                                              (Tropic.Step.cmp_link _ q61 _ _ q245 q120) q264
                                            have q266 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q32 _ q61 q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) _ _ q128 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q130)
                                              (@Tropic.Mag.twoMark q10 _)) _ q265
                                            have q269 := Tropic.spot_intro q10 q32 35 (Tropic.Op.sub q10 q27 q11) 23 rfl rfl
                                            have q270 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q27 q11)) (Tropic.Op.leSub q10 q27 q11) (@And.left _ _ ht)
                                            have q280 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ q13 _ q198 (@Tropic.Mag.rightMark q10 _ _ q13
                                              (Tropic.Mag.leftMark _ _ _ _ q252))) _ (@Tropic.Mag.weak q10 q32 _ q61 q13 _ (Tropic.spot_intro q10 q32 10 q13 23 rfl rfl) _ _ q198 (Tropic.Step.cost_lb q10 q13)
                                              (Tropic.Step.cmp_z _ _ _ _ q200) q264))
                                            have q281 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 10 q13 23 rfl rfl) q197 q51 _ q280 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q282 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ _ _ (@Tropic.spot_intro q10 q32 13 _ 23 rfl rfl)
                                              (@Tropic.Mag.rightMark q10 _ _ _ q252)) _ (@Tropic.Mag.weak q10 q32 _ q61 _ _ q205 _ _ (@Tropic.spot_intro q10 q32 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 _)
                                              (@Tropic.Step.cmp_z q10 q13 _ q12 q206) q264))
                                            have q283 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ q205 q206 q51 _ q282 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q285 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d z))) q51 _ (@Tropic.Mag.weak q10 q32 _ q50 _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) q12 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                              (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rightMark q10 _ _ q50 (Tropic.Mag.leftMark _ _ _ _ q251))) (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q286 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ q14 _ (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl)
                                              (@Tropic.Mag.rightMark q10 _ _ q14 q251)) _ (@Tropic.Mag.weak q10 q32 _ q61 q14 _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl)
                                              (@Tropic.Step.cost_lb q10 q14) (@Tropic.Step.cmp_z q10 q50 q14 q12 q57) q264))
                                            have q287 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) q57 q51 _ q286 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q289 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) q60 q51 _ (@Tropic.Mag.plus q10 q32 _ _
                                              (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ q15 _ q62 (Tropic.Mag.leftMark _ _ _ _ q253)) _ (@Tropic.Mag.weak q10 q32 _ q61 q15 _
                                              (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q60) q264))) (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q330 := @Iff.mp _ (Tropic.Good q10 true true q29) (Tropic.Op.leSub q10 q27 (2 * Slot.a t)) (b_le t)
                                            have q331 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q10 q32 39 q29 23 rfl rfl) q330
                                            have q336 := fun (q334 : Tropic.Good q10 true true q30) => Iff.mp (Tropic.Op.ltNot q10 q26 q27) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q27 q26) q334)
                                            have q338 := fun (q328 : ¬Tropic.Promo q10 true q30 q27) => have q329 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) q328 :);
                                              have q332 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33))) q329 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 39))) q331 :);
                                              have q333 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q30 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q101)) _ q332 :);
                                              (Tropic.Lin.finish q10 q32 true q30 true (Tropic.Pack.spot (Nat.pow 23 40)) (Tropic.spot_intro q10 q32 40 q30 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 40)) (Tropic.Pack.spot (Nat.pow 23 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33))))) 2) (Tropic.Pack.plus
                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 32)) 2)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 39)) (Tropic.Pack.spot (Nat.pow 23 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 23 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 39))))) q333 1 (@Tropic.checked q10 q32 _ 23 rfl rfl) q336 :)
                                            have q340 := fun (q327 : ¬Tropic.Good q10 true false q28) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q338) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q27 q28 rfl _ _)
                                              (@Tropic.Step.sign_cover q10 q28 q327))
                                            have q357 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q338)
                                            have q368 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) (Classical.byContradiction q250) q51
                                              (Tropic.Mag.rootMark q10 q15)
                                            have q377 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q32 _ (@Tropic.Lin.radd q10 q32 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q16 _
                                              (Tropic.spot_intro q10 q32 36 q16 23 rfl rfl) q18 _ (@Tropic.spot_intro q10 q32 37 q18 23 rfl rfl) (@Tropic.Op.subRow q10 q18 q16))) _ q77
                                            have q384 := fun (q383 : Tropic.Promo q10 false q20 q5) => Tropic.Step.promo_sign _ _ _ _ q383 q178
                                            have q385 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 7 q5 23 rfl rfl) q384
                                            have q401 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q160)
                                            have q404 := fun (q402 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q88 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.of_zero q10 (Slot.t s) true q402)
                                            have q405 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q175)
                                            have q408 := fun (q406 : Tropic.Good q10 false false q25) => Tropic.Op.scalePos _ _ _ _ q173 (Tropic.Step.of_zero _ _ true q406)
                                            have q409 := Tropic.Step.prod_nz q10 q4 (HPrime.log p) q5 rfl (Tropic.Step.cmp_link _ q61 _ _ q401 q404) (Tropic.Step.cmp_link _ q61 _ _ q405 q408)
                                            have q410 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q32 5 q4 23 rfl rfl) _ _ q168 _ _ (Tropic.spot_intro q10 q32 7 q5 23 rfl rfl) rfl q409
                                            have q411 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q11) q13) (Scale.v
                                              (d z))) q50) q14) q48) _ q410
                                            have q412 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q15 q11) q13) (Scale.v
                                              (d z))) q50) q14) q48)
                                            have q413 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q412)
                                            have q414 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q413)
                                            have q415 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q414)
                                            have q416 := Tropic.Mag.plus _ _ _ _ q411 _ (Tropic.Mag.marked _ _ _ _ _ q128 q415)
                                            have q420 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ q13 _ q198 (@Tropic.Mag.rightMark q10 _ _ q13 q414)) _
                                              (@Tropic.Mag.weak q10 q32 _ q61 q13 _ (Tropic.spot_intro q10 q32 10 q13 23 rfl rfl) _ _ q198 (Tropic.Step.cost_lb q10 q13) (Tropic.Step.cmp_z _ _ _ _ q200) (@Tropic.Mag.twoMark q10 _)))
                                            have q421 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 10 q13 23 rfl rfl) q197 q51 _ q420 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q422 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ _ _ (@Tropic.spot_intro q10 q32 13 _ 23 rfl rfl)
                                              (@Tropic.Mag.rightMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q413))) _ (@Tropic.Mag.weak q10 q32 _ q61 _ _ q205 _ _ (@Tropic.spot_intro q10 q32 13 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 _)
                                              (@Tropic.Step.cmp_z q10 q13 _ q12 q206) (@Tropic.Mag.twoMark q10 _)))
                                            have q423 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ q205 q206 q51 _ q422 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q425 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d z))) q51 _ (@Tropic.Mag.weak q10 q32 _ q50 _ _ (Tropic.spot_intro q10 q32 14 q2.bar 23 rfl rfl) q12 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                              (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rightMark q10 _ _ q50 q413)) (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q426 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ q14 _ (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl)
                                              (@Tropic.Mag.rightMark q10 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q412))) _ (@Tropic.Mag.weak q10 q32 _ q61 q14 _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) _ _
                                              (@Tropic.spot_intro q10 q32 16 _ 23 rfl rfl) (@Tropic.Step.cost_lb q10 q14) (@Tropic.Step.cmp_z q10 q50 q14 q12 q57) (@Tropic.Mag.twoMark q10 _)))
                                            have q427 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 15 q14 23 rfl rfl) q57 q51 _ q426 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q429 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q32 _ _ q191) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.marked q10 q32 _ q15 _ q62 (@Tropic.Mag.leftMark q10 _ q15 q11
                                              (Tropic.Mag.leftMark _ _ _ _ q414))) _ (@Tropic.Mag.weak q10 q32 _ q61 q15 _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) _ _ q62 (Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q60)
                                              (@Tropic.Mag.twoMark q10 _)))
                                            have q430 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 17 q15 23 rfl rfl) q60 q51 _ q429 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q431 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ q205 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d z))) q51 _ q422
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                            have q437 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q11)) (Tropic.Op.leSub q10 (Slot.t s) q11) (And.right (@And.right _ _ hs))
                                            have q438 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t t) q11)) (Tropic.Op.leSub q10 (Slot.t t) q11) (And.right (@And.right _ _ ht))
                                            have q439 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q33 q437) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                              (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q36 q438)
                                            have q440 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q160)
                                            have q441 := Tropic.checked q10 q32 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                              (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 5)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) 1))) 23 rfl rfl
                                            have q443 := fun (q1 : ¬0 < q8) => have q216 := (fun (q214 : ¬Tropic.Good q10 true true q21) => q1 (@Iff.mpr _ _ (@RTrop.lt q3 _ q8) (@Iff.mpr _ _ (@Tropic.Op.ltNot q10 q88 q21) q214)) :);
                                              have q217 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q10 q32 23 q21 23 rfl rfl) (Classical.byContradiction q216) :); have q394 := (fun (q44 : ¬Tropic.Promo q10 true q20 q17) =>
                                              have q362 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 19 q17 23 rfl rfl) q44 :); have q371 := (fun (q46 : ¬Tropic.Good q10 false false x) => have q70 := (fun
                                              (q47 : ¬Tropic.Cmp q10 q15 x q12) => have q69 := (Tropic.Mag.joinOut _ _ _ _ q68 (@Tropic.Mag.forceOut q10 q32 _ q15 q12 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) x _
                                              (@Tropic.spot_intro q10 q32 28 x 23 rfl rfl) q47 q51 _ (@Tropic.Mag.weak q10 q32 _ _ x _ (@Tropic.spot_intro q10 q32 28 x 23 rfl rfl) q12 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl)
                                              (@And.right _ _ hx) q46 (@Tropic.Mag.leftMark q10 _ _ q50 q53)) (@Tropic.checked q10 q32 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q69 :) :); have q71 := (Tropic.Op.impApp _ _
                                              (@Scale.res_approx q3 x) (Classical.byContradiction q70) :); have q72 := (@Iff.mp _ (¬Tropic.Cmp q10 q15 q12 q31) (@Iff.refl _) q71 :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q10 q32 28 x 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) (And.right hx) q46 q85 :); have q94 := (Tropic.Mag.plus _ _ _ _ q86 _
                                              (Tropic.Mag.ofUnit _ _ q82 _ q93) :); have q359 := (fun (q79 : Tropic.Promo q10 true q20 q6) => have q121 := (Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) q120 :);
                                              have q183 := (fun (q148 : ¬Tropic.Cmp q10 q61 q6 x) => have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 28 x 23 rfl rfl) q148 :);
                                              have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))) q149 (Tropic.Pack.spot (Nat.pow 23 7)) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _
                                              (@Tropic.Lin.ofZero q10 q32 _ q6 _ (@Tropic.Lin.rzNeg q10 q32 _ q74)) _ q180 :); (Tropic.Lin.finish q10 q32 true q6 true (Tropic.Pack.spot (Nat.pow 23 27))
                                              (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 7)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))) (Tropic.Pack.spot (Nat.pow 23 7)))) q181 0
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q79) :) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 28 x 23 rfl rfl) (Classical.byContradiction q183) q121 (Tropic.Mag.twoMark q10 q82) :); have q224 := (fun (q222 : ¬Tropic.Good q10 true false q6) =>
                                              Tropic.Step.promo_sign _ _ _ _ q79 (Tropic.Step.sign_cover _ _ q222) :); have q291 := (fun (q112 : Tropic.Promo q10 true q26 q27) => have q114 := (Tropic.Step.cmp_link _ q61 _ _
                                              (Tropic.Step.promo_cmp _ _ _ _ q112) q92 :); have q115 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 34 q28 23 rfl rfl) rfl q114 :);
                                              have q116 := (Tropic.Mag.ofUnit _ _ q82 _ (Tropic.Mag.negUnit _ _ _ q115) :); have q124 := (fun (q122 : Tropic.Good q10 false false q28) => Tropic.Step.cmp_link _ q61 _ _
                                              (Tropic.Step.promo_cmp _ _ _ _ q112) q92 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q27 q28 rfl _ _) q122) :); have q125 := (Tropic.Step.prod_nz _ q6 _ q7
                                              (Tropic.Op.divRow q10 q6 q27) q121 q124 :); have q126 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 34 q28 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) (Tropic.Op.divRow q10 q6 q27) q125 :); have q127 := (Tropic.Mag.plus _ _ _ _ q116 _ (Tropic.Mag.ofUnit _ _ q82 _ q126) :);
                                              have q132 := (Tropic.Mag.weak _ _ _ q61 _ _ (Tropic.spot_intro q10 q32 32 q26 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q112) q92
                                              (Tropic.Mag.twoMark q10 q82) :); have q185 := (Tropic.Mag.plus _ _ _ _ q132 _ (Tropic.Mag.plus _ _ _ _ q147 _ q184) :); have q186 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.plus _ _ _ _ q129 _ q131) _ q185 :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q94 _ q127) _ q186 :); have q210 := (fun (q113 : ¬Tropic.Cmp q10 q15 q7 q12) =>
                                              have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) q113 q51 _ q187
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl) :); have q194 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q190) q193 :); have q204 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q194 q196) q203 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q204 q208) :) :); have q211 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7)
                                              (Classical.byContradiction q210) :); have q212 := (@Iff.mp _ (¬Tropic.Cmp q10 q15 q12 q22) (@Iff.refl _) q211 :); have q227 := (fun (q225 : ¬Tropic.Good q10 true false q28) =>
                                              Tropic.Step.promo_sign _ _ _ _ q112 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q27 q28 rfl _ _) (@Tropic.Step.sign_cover q10 q28 q225)) :); have q228 := (Tropic.Step.prod_sign q10 q6 q28 q7
                                              (Tropic.Op.divRow q10 q6 q27) false false (Classical.byContradiction q224) (Classical.byContradiction q227) :); have q230 := (fun (q221 : Tropic.Good q10 true true q7) =>
                                              Tropic.Step.prod_nz _ q6 _ _ (Tropic.Op.divRow q10 q6 q27) q121 q124 (Tropic.Step.sign_zero _ _ q228 q221) :); have q232 := (fun (q213 : ¬Tropic.Promo q10 true q7 q22) =>
                                              have q218 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) q213 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 23))) q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q218 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q7 _ (@Tropic.Lin.radd q10 q32 q22 _
                                              (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) q21 _ (@Tropic.spot_intro q10 q32 23 q21 23 rfl rfl) q7 _ (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) (@Tropic.Op.subRow q10 q7 q21))) _ q219 :);
                                              (Tropic.Lin.finish q10 q32 true q7 true (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))))) q220 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) q230 :) :); have q233 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q232) :);
                                              have q255 := (Tropic.Mag.plus _ _ _ _ q254 _ (@Tropic.Mag.ofUnit q10 q32 _ _ q115) :); have q256 := (Tropic.Mag.plus _ _ _ _ q255 _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.ofUnit q10 q32 _ _
                                              (@Tropic.Mag.negUnit q10 q32 _ q126)) _ (@Tropic.Mag.marked q10 q32 _ q11 _ q128 (@Tropic.Mag.rightMark q10 _ q15 q11 q253))) :); have q274 := (fun (q267 : ¬Tropic.Cmp q10 q61 q27 q11) =>
                                              have q268 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q267 :); have q271 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 1))) q268 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 35))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q269 q270) :); have q272 := (Tropic.Lin.plus _ _ _ _ _
                                              (@Tropic.Lin.ofZero q10 q32 _ q27 _ (@Tropic.Lin.radd q10 q32 _ _ (@Tropic.spot_intro q10 q32 35 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q27 _
                                              (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (@Tropic.Op.subRow q10 q27 q11))) _ q271 :); (Tropic.Lin.finish q10 q32 true q27 true (Tropic.Pack.spot (Nat.pow 23 33))
                                              (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 35)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 23 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 35))))) q272 0
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q112) :) :); have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) (Classical.byContradiction q274) q114 q264 :); have q276 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q32 _ q61 q7 _
                                              (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) q22 _ (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) q233 q125 q264) _ q275 :); have q277 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.weak q10 q32 _ q61 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q6 _ (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q79) q120 q264) _ q276 :);
                                              have q278 := (Tropic.Mag.plus _ _ _ _ q256 _ (Tropic.Mag.plus _ _ _ _ q266 _ q277) :); have q279 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) q212 (Tropic.Step.cmp_link _ q61 _ _ q233 q125) _ q278 (@Tropic.checked q10 q32 _ 23 rfl rfl) :); have q284 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q279 q281) q283 :); have q288 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q284 q285) q287 :); (Tropic.Mag.finish _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q288 q289) :) :); have q292 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) q291 :); have q297 := (fun
                                              (q111 : ¬Tropic.Cmp q10 q61 q26 q29) => have q293 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q32 39 q29 23 rfl rfl) q111 :); have q294 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33))) q292 (Tropic.Pack.spot (Nat.pow 23 39)) q293 :); have q295 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q26 _
                                              (@Tropic.Lin.rzPlus q10 q32 _ q99 _ (@Tropic.Lin.rzNeg q10 q32 _ q100))) _ q294 :); (Tropic.Lin.finish q10 q32 true q26 true (Tropic.Pack.spot (Nat.pow 23 32))
                                              (Tropic.spot_intro q10 q32 32 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 23 32)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 39)) (Tropic.Pack.spot (Nat.pow 23 38))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 23 33)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33))) (Tropic.Pack.spot (Nat.pow 23 39)))) q295 1 (@Tropic.checked q10 q32 _ 23 rfl rfl)
                                              (@Iff.mp _ _ (Tropic.Op.ltNot q10 q88 q26) (HB.a_pos (Slot.I t))) :) :); have q300 := (fun (q110 : Tropic.Good q10 true false q29) => have q298 := (Tropic.Step.sign_zero _ _ q110 (@Iff.mp _ _
                                              (@Tropic.Op.leSub q10 q27 _) (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q297) q92 q298 :) :); have q302 := (fun (q95 : ¬Tropic.Cmp q10 q61 q29 q27) =>
                                              have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) q95 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 33))) q103 _ q108 :); (Tropic.Lin.finish q10 q32 true q29 false (Tropic.Pack.spot (Nat.pow 23 39)) (Tropic.spot_intro q10 q32 39 q29 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 40)) (Tropic.Pack.spot (Nat.pow 23 32))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 33))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                              (Nat.pow 23 32)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 39)) (Tropic.Pack.spot (Nat.pow 23 38))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33))))))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 40)) 2))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q109) 0
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl) q300 :) :); have q303 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q297) q92 :); have q304 := (Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q302) q303 :); have q305 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 34 q28 23 rfl rfl) rfl q304 :);
                                              have q306 := (Tropic.Mag.ofUnit _ _ q82 _ (Tropic.Mag.negUnit _ _ _ q305) :); have q309 := (fun (q307 : Tropic.Good q10 false false q28) => Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q302) q303 (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q27 q28 rfl _ _) q307) :); have q310 := (Tropic.Step.prod_nz _ q6 _ q7 (Tropic.Op.divRow q10 q6 q27) q121 q309 :);
                                              have q311 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 34 q28 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl)
                                              (Tropic.Op.divRow q10 q6 q27) q310 :); have q312 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q82 _ q311) _ q129 :); have q313 := (Tropic.Mag.plus _ _ _ _ q94 _
                                              (Tropic.Mag.plus _ _ _ _ q306 _ q312) :); have q314 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 q82 _ q131 _ (@Tropic.Mag.weak q10 q32 q82 q61 q26 _
                                              (Tropic.spot_intro q10 q32 32 q26 23 rfl rfl) q29 _ (Tropic.spot_intro q10 q32 39 q29 23 rfl rfl) (Classical.byContradiction q297) q92 (Tropic.Mag.twoMark q10 q82))) _
                                              (@Tropic.Mag.plus q10 q32 q82 _ q147 _ (@Tropic.Mag.plus q10 q32 q82 _ q184 _ (@Tropic.Mag.weak q10 q32 q82 q61 q29 _ (Tropic.spot_intro q10 q32 39 q29 23 rfl rfl) q27 _
                                              (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (Classical.byContradiction q302) q303 (Tropic.Mag.twoMark q10 q82)))) :); have q319 := (fun (q81 : ¬Tropic.Cmp q10 q15 q7 q12) =>
                                              have q315 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) q81 q51 _ (Tropic.Mag.plus _ _ _ _ q313 _ q314)
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl) :); have q316 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q315 q190) q193 :); have q317 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q316 q196) q203 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q317 q208) :) :); have q320 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q7)
                                              (Classical.byContradiction q319) :); have q321 := (@Iff.mp _ (¬Tropic.Cmp q10 q15 q12 q22) (@Iff.refl _) q320 :); have q341 := (Tropic.Step.prod_sign q10 q6 q28 q7
                                              (Tropic.Op.divRow q10 q6 q27) false false (Classical.byContradiction q224) (Classical.byContradiction q340) :); have q343 := (fun (q326 : Tropic.Good q10 true true q7) =>
                                              Tropic.Step.prod_nz _ q6 _ _ (Tropic.Op.divRow q10 q6 q27) q121 q309 (Tropic.Step.sign_zero _ _ q341 q326) :); have q345 := (fun (q322 : ¬Tropic.Promo q10 true q7 q22) =>
                                              have q323 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) q322 :); have q324 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 23))) q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q323 :); have q325 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q7 _ (@Tropic.Lin.radd q10 q32 q22 _
                                              (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) q21 _ (Tropic.spot_intro q10 q32 23 q21 23 rfl rfl) q7 _ (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) (@Tropic.Op.subRow q10 q7 q21))) _ q324 :);
                                              (Tropic.Lin.finish q10 q32 true q7 true (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 23)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))))) q325 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) q343 :) :); have q346 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q345) :);
                                              have q347 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q32 _ _ q254 _ (@Tropic.Mag.ofUnit q10 q32 _ _ q305)) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.ofUnit q10 q32 _ _
                                              (@Tropic.Mag.negUnit q10 q32 _ q311)) _ (@Tropic.Mag.marked q10 q32 _ q11 _ q128 (@Tropic.Mag.rightMark q10 _ q15 q11 q253))) :); have q353 := (fun (q80 : Tropic.Cmp q10 q61 q27 q11) =>
                                              have q348 := (Tropic.Mag.plus _ _ _ _ q266 _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.weak q10 q32 _ q61 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q6 _
                                              (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q79) q120 q264) _ (@Tropic.Mag.plus q10 q32 _ _ (@Tropic.Mag.weak q10 q32 _ q61 q7 _
                                              (Tropic.spot_intro q10 q32 24 q7 23 rfl rfl) q22 _ (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) q346 q310 q264) _ (@Tropic.Mag.weak q10 q32 _ q61 q27 _
                                              (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q80 q304 q264))) :); have q349 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q10 q32 22 q22 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) q321 (Tropic.Step.cmp_link _ q61 _ _ q346 q310) _ (Tropic.Mag.plus _ _ _ _ q347 _ q348)
                                              (@Tropic.checked q10 q32 _ 23 rfl rfl) :); have q350 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q349 q281) q283 :); have q351 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q350 q285) q287 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q351 q289) :) :); have q354 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                              (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q353 :); have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q354 (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 23 35))) (Tropic.Lin.ofGood _ _ _ q27 _ _ _ q269 q270) :); have q356 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q32 _ q27 _ (@Tropic.Lin.radd q10 q32 _ _
                                              (@Tropic.spot_intro q10 q32 35 _ 23 rfl rfl) q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q27 _ (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (@Tropic.Op.subRow q10 q27 q11))) _ q355 :);
                                              (Tropic.Lin.finish q10 q32 true q27 true (Tropic.Pack.spot (Nat.pow 23 33)) (Tropic.spot_intro q10 q32 33 q27 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 23 35)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 35))))) q356 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) q357 :) :); have q360 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                              (Tropic.spot_intro q10 q32 27 q6 23 rfl rfl) q359 :); have q361 := (Tropic.Lin.plus _ _ _ _ _ q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27))) q360 :); have q366 := (fun
                                              (q73 : ¬Tropic.Promo q10 false q20 q31) => have q363 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) q73 :); have q364 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q362 (Tropic.Pack.spot (Nat.pow 23 41)) q363 :); (Tropic.Lin.finish q10 q32 true q20 true (Tropic.Pack.spot (Nat.pow 23 21))
                                              (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27))
                                              (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
                                              (Tropic.Pack.spot (Nat.pow 23 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 41))
                                              (Tropic.Pack.spot (Nat.pow 23 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 27)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.spot (Nat.pow 23 41)))) (Tropic.Lin.plus _ _ _ _ _ q361 _ q364) 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) q242 :) :);
                                              have q367 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q366) :); have q369 := (Tropic.Mag.plus _ _ _ _ q368 _ (@Tropic.Mag.plus q10 q32 q15 _
                                              (@Tropic.Mag.weak q10 q32 q15 q61 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q31 _ (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) q367 q120 (@Tropic.Mag.twoMark q10 q15)) _
                                              (@Tropic.Mag.weak q10 q32 q15 q61 q19 _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Classical.byContradiction q263)
                                              (Tropic.Step.cmp_link _ q61 _ _ q245 q120) (@Tropic.Mag.twoMark q10 q15))) :); have q370 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) q72 (Tropic.Step.cmp_link _ q61 _ _ q367 q120) _ q369 (@Tropic.checked q10 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q370 :) :); have q373 := (fun
                                              (q45 : ¬Tropic.Cmp q10 q15 x q12) => Tropic.Step.cmp_z _ _ _ _ q45 (Classical.byContradiction q371) :); have q374 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 x)
                                              (Classical.byContradiction q373) :); have q375 := (@Iff.mp _ (¬Tropic.Cmp q10 q15 q12 q31) (@Iff.refl _) q374 :); have q380 := (fun (q378 : Tropic.Cmp q10 q61 q20 x) =>
                                              Tropic.Step.cmp_link _ _ _ _ q378 q120 (Classical.byContradiction q371) :); have q381 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q32 28 x 23 rfl rfl) q380 :);
                                              have q382 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q377) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))) q381 :); have q390 := (fun
                                              (q376 : ¬Tropic.Promo q10 false q20 q31) => have q386 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) q376 :); have q387 := (Tropic.Lin.plus _ _ _ _
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) q362 (Tropic.Pack.spot (Nat.pow 23 41)) q386 :); have q388 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q385 _ q387 :);
                                              (Tropic.Lin.finish q10 q32 true q20 true (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 37))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 41)) (Tropic.Pack.spot (Nat.pow 23 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 23 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 19))) (Tropic.Pack.spot
                                              (Nat.pow 23 41))))) (Tropic.Lin.plus _ _ _ _ _ q382 _ q388) 0 (@Tropic.checked q10 q32 _ 23 rfl rfl) q242 :) :); have q391 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q390) :);
                                              have q392 := (Tropic.Mag.plus _ _ _ _ q368 _ (@Tropic.Mag.plus q10 q32 q15 _ (@Tropic.Mag.weak q10 q32 q15 q61 q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q31 _
                                              (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) q391 q120 (@Tropic.Mag.twoMark q10 q15)) _ (@Tropic.Mag.weak q10 q32 q15 q61 q19 _ (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) q20 _
                                              (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Classical.byContradiction q263) (Tropic.Step.cmp_link _ q61 _ _ q245 q120) (@Tropic.Mag.twoMark q10 q15))) :);
                                              have q393 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 41 q31 23 rfl rfl) _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) q375
                                              (Tropic.Step.cmp_link _ q61 _ _ q391 q120) _ q392 (@Tropic.checked q10 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q393 :) :); have q395 := (Tropic.Step.promo_cmp _ _ _ _
                                              (Classical.byContradiction q394) :); have q396 := (Tropic.Mag.plus _ _ _ _ q368 _ (@Tropic.Mag.plus q10 q32 q15 _ (@Tropic.Mag.weak q10 q32 q15 q61 q20 _
                                              (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) q17 _ (Tropic.spot_intro q10 q32 19 q17 23 rfl rfl) q395 q120 (@Tropic.Mag.twoMark q10 q15)) _ (@Tropic.Mag.weak q10 q32 q15 q61 q19 _
                                              (Tropic.spot_intro q10 q32 20 q19 23 rfl rfl) q20 _ (Tropic.spot_intro q10 q32 21 q20 23 rfl rfl) (Classical.byContradiction q263) (Tropic.Step.cmp_link _ q61 _ _ q245 q120)
                                              (@Tropic.Mag.twoMark q10 q15))) :); have q398 := (fun (q43 : ¬Tropic.Cmp q10 q15 q12 q17) => have q397 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 19 q17 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) q43 (Tropic.Step.cmp_link _ q61 _ _ q395 q120) _ q396 (@Tropic.checked q10 q32 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q397 :) :); have q400 := (fun
                                              (q42 : Tropic.Cmp q10 q15 q5 q12) => @Iff.mp _ (¬Tropic.Cmp q10 q15 q12 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q5) q42) (Classical.byContradiction q398) :);
                                              have q433 := (fun (q41 : Tropic.Promo q10 true q4 q11) => have q417 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q32 _ q48 _ _ q168 q12 _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl)
                                              (@Tropic.Op.impApp _ _ (@Settings.on_p q2 p) hp) (Tropic.Step.cmp_link _ q61 _ _ q405 q408) (@Tropic.Mag.rightMark q10 _ _ q48 q412)) _ (@Tropic.Mag.weak q10 q32 _ q61 q4 _
                                              (Tropic.spot_intro q10 q32 5 q4 23 rfl rfl) q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) (@Tropic.Step.promo_cmp q10 q4 q11 _ q41) (Tropic.Step.cmp_link _ q61 _ _ q401 q404)
                                              (@Tropic.Mag.twoMark q10 _)) :); have q418 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q32 _ q61 q11 _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) _ _ q128 (Tropic.Step.cost_lb q10 q11)
                                              (Tropic.Step.cmp_z _ _ _ _ q130) (@Tropic.Mag.twoMark q10 _)) _ q417 :); have q419 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q32 6 q12 23 rfl rfl) _ _
                                              (Tropic.spot_intro q10 q32 7 q5 23 rfl rfl) q400 q51 _ (Tropic.Mag.plus _ _ _ _ q416 _ q418) (@Tropic.checked q10 q32 _ 23 rfl rfl) :); have q424 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q419 q421) q423 :); have q428 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q424 q425) q427 :); have q432 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q428 q430) q431 :); (Tropic.Mag.finish _ _ q432 :) :); have q434 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q32 1 q11 23 rfl rfl) q433 :);
                                              have q435 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q434 2 :); have q436 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q40) _ q435 :);
                                              (Tropic.Lin.finish q10 q32 true q4 true (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro q10 q32 5 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 23 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q436 _ q439) 0 q441 q440 :)
                                            exact Classical.byContradiction q443)
  have b : a*t.b ≤ₐ[z.G.v] z.fare p j - (z.ask p s + z.ask p t) := by
    unfold a; rw [div_mul_cancel₀ _ t.b_pos.ne',add_mul]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toSettings
     let q3 := x - (Slot.t s * HPrime.log p + Slot.t t * HPrime.log p)
     let q4 := fare z p (hnatCast j) - (ask z p s + ask z p t)
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Tropic.Step.two q7
     let q9 := q3 - q4
     let q10 := max q9 0
     let q11 := Tropic.Step.one q7
     let q12 := Tropic.Op.sub q7 q10 q9
     let q13 : (Tropic.Basis q7) := { base := 33, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => fare z p (hnatCast j) - x) fun h => q11) (Tropic.fork q7 2 (fun h => q10) fun h =>
                                        Slot.t s * HPrime.log p)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Slot.t t * HPrime.log p) fun h => Slot.t s * HPrime.log p + Slot.t t * HPrime.log p) (Tropic.fork q7 6 (fun h => q3)
                                        (Tropic.fork q7 7 (fun h => x) fun h => ask z p s)))) (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => ask z p t) fun h => ask z p s + ask z p t) (Tropic.fork q7 11 (fun h => q4)
       (Tropic.fork q7 12 (fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n) fun h => q9))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => q12) fun h => ask z p s - Slot.t s * HPrime.log p) (Tropic.fork q7 16 (fun h =>
       ask z p t - Slot.t t * HPrime.log p) (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 q10 (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7)))) }
     have q14 := Tropic.spot_intro q7 q13 8 (ask z p s) 33 rfl rfl
     have q15 := Tropic.spot_intro q7 q13 9 (ask z p t) 33 rfl rfl
     have q16 := Tropic.spot_intro q7 q13 10 (ask z p s + ask z p t) 33 rfl rfl
     have q17 := @Eq.refl (Obj.El (fixed ℝ)) (ask z p s + ask z p t)
     have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q13 q4 _ (@Tropic.spot_intro q7 q13 11 q4 33 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q7 q13 12 _ 33 rfl rfl) (@Tropic.Op.subRow q7 _ _))
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 _ _ (@Tropic.Lin.radd q7 _ _ _ (@Tropic.spot_intro q7 _ 3 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 4 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 33 rfl rfl) rfl) _
       (@Tropic.Lin.radd q7 _ q3 _ (@Tropic.spot_intro q7 _ 6 q3 33 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 33 rfl rfl) x _ (@Tropic.spot_intro q7 _ 7 x 33 rfl rfl) (@Tropic.Op.subRow q7 x _))) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
     have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 13 q9 33 rfl rfl) _ _ (Tropic.spot_intro q7 q13 11 q4 33 rfl rfl) _ _ (Tropic.spot_intro q7 q13 6 q3 33 rfl rfl) (Tropic.Op.subRow q7 q3 q4)
     have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q12 _ (@Tropic.spot_intro q7 q13 14 q12 33 rfl rfl) q9 _ (Tropic.spot_intro q7 q13 13 q9 33 rfl rfl) q10 _
       (@Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) (@Tropic.Op.subRow q7 q10 q9)))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 3 _ 33 rfl rfl) _ _ q14 (@Tropic.Op.subRow q7 _ _))) _
       (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 16 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 4 _ 33 rfl rfl) _ _ q15 (@Tropic.Op.subRow q7 _ _)))
     have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 0 _ 33 rfl rfl) x _ (@Tropic.spot_intro q7 q13 7 x 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 12 _ 33 rfl rfl)
       (@Tropic.Op.subRow q7 _ x)) _ q23
     have q25 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q24)
     have q29 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
     have q30 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q29)
     have q33 := Tropic.Lin.ofZero _ _ false q10 _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 17 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 18 _ 33 rfl rfl) q10 _
       (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) (@Tropic.Op.subRow q7 q10 _)))
     have q34 := Tropic.spot_intro q7 q13 18 (Tropic.Step.zero q7) 33 rfl rfl
     have q35 := Tropic.Lin.ofGood _ _ false q10 false _ _ q34 rfl
     have q45 := Tropic.spot_intro q7 q13 0 (fare z p (hnatCast j) - x) 33 rfl rfl
     have q59 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.G) q11 (fare z p (hnatCast j) - x)) (@Iff.refl _) (Digits.approx m)
     have q62 := Tropic.checked q7 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) 33 rfl rfl
     have q64 := fun (q1 : ¬AlmostLE (Scale.v q2.G) q3 q4) => have q28 := (fun (q27 : ¬Tropic.Cmp q7 (Scale.v q2.G) q11 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q28) q30 :); have q40 := (fun (q32 : ¬Tropic.Good q7 false false q12) => have q36 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q32 :); have q37 := (Tropic.Lin.ofGood _ _ false q10 false _ _
       (@Tropic.spot_intro q7 q13 17 _ 33 rfl rfl) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 18)) q35 (Tropic.Pack.spot (Nat.pow 33 17)) q37 :); (Tropic.Lin.finish q7 q13 false q10 false (Tropic.Pack.spot
       (Nat.pow 33 2)) (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 17)) (Tropic.Pack.spot (Nat.pow 33 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 17)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q38) 0 (@Tropic.checked q7 q13 _ 33 rfl rfl) q31 :) :); have q42 := (fun
       (q26 : Tropic.Cmp q7 q8 q10 q12) => Tropic.Step.cmp_link _ _ _ _ q26 q31 (Classical.byContradiction q40) :); have q43 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q13 14 q12 33 rfl rfl) q42 :);
       have q44 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q10 _ q25) (Tropic.Pack.spot (Nat.pow 33 14)) q43 :); have q48 := (fun (q46 : Tropic.Cmp q7 q8 q10 (ask z p s - Slot.t s * HPrime.log p)) =>
       have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q13 15 _ 33 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx z p hp s)) (@Tropic.Step.cmp_link q7 q8 q10 _ q46 q31) _
       (@Tropic.Mag.plus q7 q13 _ _ (@Tropic.Mag.weak q7 q13 _ _ q11 _ (Tropic.spot_intro q7 q13 1 q11 33 rfl rfl) q10 _ (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) (Classical.byContradiction q28) q30 (@Tropic.Mag.rootMark q7 _)) _
       (@Tropic.Mag.weak q7 q13 _ q8 q10 _ (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 15 _ 33 rfl rfl) q46 q31 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q13 _ 33 rfl rfl) :);
       (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q13 15 _ 33 rfl rfl) q48 :); have q52 := (fun (q50 : Tropic.Cmp q7 q8 q10 (ask z p t - Slot.t t * HPrime.log p)) =>
       have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q13 16 _ 33 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 q11 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx z p hp t)) (@Tropic.Step.cmp_link q7 q8 q10 _ q50 q31) _
       (@Tropic.Mag.plus q7 q13 _ _ (@Tropic.Mag.weak q7 q13 _ _ q11 _ (Tropic.spot_intro q7 q13 1 q11 33 rfl rfl) q10 _ (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) (Classical.byContradiction q28) q30 (@Tropic.Mag.rootMark q7 _)) _
       (@Tropic.Mag.weak q7 q13 _ q8 q10 _ (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 16 _ 33 rfl rfl) q50 q31 (@Tropic.Mag.twoMark q7 _))) (@Tropic.checked q7 q13 _ 33 rfl rfl) :);
       (Tropic.Mag.finish _ _ q51 :) :); have q53 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q7 q13 16 _ 33 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 15)) q49 (Tropic.Pack.spot
       (Nat.pow 33 16)) q53 :); have q57 := (fun (q5 : ¬Tropic.Cmp q7 q8 q10 (fare z p (hnatCast j) - x)) => have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0)))
       (Tropic.Lin.ofSmall _ _ false _ true _ _ q45 q5) _ q54 :); (Tropic.Lin.finish q7 q13 false q10 false (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro q7 _ 2 q10 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8))
       (Tropic.Pack.spot (Nat.pow 33 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 33 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot
       (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))))))) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 16))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q55) 0 (@Tropic.checked q7 q13 _ 33 rfl rfl) q31 :) :); have q58 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q57) q31 :);
       have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 1 q11 33 rfl rfl) _ _ (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) (Classical.byContradiction q28) q30 (Tropic.Mag.rootMark q7 (Scale.v q2.G)) :);
       have q61 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q13 2 q10 33 rfl rfl) _ _ q45 (Classical.byContradiction q57) q31 (Tropic.Mag.twoMark q7 (Scale.v q2.G)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _
       (Tropic.spot_intro q7 q13 1 q11 33 rfl rfl) q59 q58 _ (Tropic.Mag.plus _ _ _ _ q60 _ q61) q62 :); (Tropic.Mag.finish _ _ q63 :)
     exact Classical.byContradiction q64)
  obtain ⟨d,u,r⟩ := z.pulse_low (p := p) ht (by unfold a; (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toSettings
                                                           let q3 := Slot.t s + Slot.t t
                                                           let q4 := q3 * HPrime.log p
                                                           let q5 := x - q4
                                                           let q6 := q5 / Slot.b t
                                                           have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q8 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                           let q9 := (Slot.a t)⁻¹
                                                           let q10 := slotCap z
                                                           let q11 := Tropic.Step.one q8
                                                           let q12 := HB.b (Slot.I t)
                                                           let q13 := HB.a (Slot.I t)
                                                           let q14 := Scale.v q2.h
                                                           let q15 := Scale.v q2.G
                                                           let q16 := floorWide z
                                                           have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q18 := Tropic.Op.inv q8 2
                                                           let q19 := Tropic.Op.sub q8 q12 (2 * Slot.a t)
                                                           let q20 : (Tropic.Basis q8) := { base := 29, env := Tropic.fork q8 15 (Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Slot.t s) fun h => Slot.t t)
                                                                                              (Tropic.fork q8 2 (fun h => q3) fun h => Tropic.Op.sub q8 q9 q10)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => q10) fun h => q9)
                                                                                              (Tropic.fork q8 6 (fun h => q11) fun h => q6))) (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => q12) fun h =>
                                                                                              Tropic.Op.inv q8 q12) (Tropic.fork q8 10 (fun h => q5) fun h => x)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q13) fun h =>
                                                                                              Tropic.Step.cost q8 q10) (Tropic.fork q8 14 (fun h => q2.bar) fun h => q14)))) (Tropic.fork q8 23 (Tropic.fork q8 19 (Tropic.fork q8 17
                                                             (Tropic.fork q8 16 (fun h => Tropic.Step.cost q8 q14) fun h => q15) (Tropic.fork q8 18 (fun h => Tropic.Step.cost q8 q15) fun h => q16)) (Tropic.fork q8 21 (Tropic.fork q8 20
                                                             (fun h => Tropic.Step.cost q8 q16) fun h => Scale.v (d z)) (Tropic.fork q8 22 (fun h => Tropic.Step.cost q8 (Scale.v (d z))) fun h => q4))) (Tropic.fork q8 27 (Tropic.fork q8 25
                                                             (Tropic.fork q8 24 (fun h => Tropic.Op.sub q8 (Slot.t s) q10) fun h => Tropic.Op.sub q8 (Slot.t t) q10) (Tropic.fork q8 26 (fun h => HPrime.log p) fun h => 1 / 2))
                                                             (Tropic.fork q8 29 (Tropic.fork q8 28 (fun h => q18) fun h => Tropic.Op.sub q8 (1 / 2) (HPrime.log p)) (Tropic.fork q8 30 (fun h => 2 * Slot.a t) (Tropic.fork q8 31 (fun h => q19)
                                                             fun h => Tropic.Op.sub q8 q12 q13))))) }
                                                           have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 0 (Slot.t s) 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 (Slot.t t) 29 rfl rfl) _ _
                                                             (Tropic.spot_intro q8 q20 2 q3 29 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) q3)
                                                           have q22 := Tropic.Lin.ofZero _ _ true (Slot.t s) _ (Tropic.Lin.rzNeg _ _ _ q21)
                                                           let q24 := Tropic.Step.zero q8
                                                           have q26 := fun (q23 : ¬Tropic.Good q8 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q24 (Slot.t t)) (Slot.t_pos t)
                                                             (Tropic.Step.sign_cover _ _ q23)
                                                           have q27 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q8 q20 1 (Slot.t t) 29 rfl rfl) (Classical.byContradiction q26)
                                                           let q29 := Scale.v q2.u
                                                           have q30 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q2.bar q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           let q31 := Scale.v q2.r
                                                           have q32 := Tropic.Step.cmp_link q8 q31 q2.bar q11 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                                           have q33 := Tropic.spot_intro q8 q20 26 (HPrime.log p) 29 rfl rfl
                                                           let q35 := Tropic.Step.two q8
                                                           have q36 := Tropic.Lin.ofZero _ _ false q5 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q5 _ (Tropic.spot_intro q8 q20 10 q5 29 rfl rfl) q4 _
                                                             (Tropic.spot_intro q8 q20 23 q4 29 rfl rfl) x _ (@Tropic.spot_intro q8 q20 11 x 29 rfl rfl) (@Tropic.Op.subRow q8 x q4)))
                                                           have q38 := Tropic.spot_intro q8 q20 9 (Tropic.Op.inv q8 q12) 29 rfl rfl
                                                           have q40 := Tropic.Step.inv_good q8 q12 (Tropic.Op.inv q8 q12) rfl false false
                                                           let q44 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Scale.v (d z))) q31) q14) q10) q16
                                                           have q50 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q44 _ q10 (@Tropic.Mag.leftMark q8 q44 _ q16 (@Tropic.Mag.rootMark q8 q44)))
                                                           have q51 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q50)
                                                           have q57 := fun (q53 : Tropic.Good q8 false false q13) => have q54 := (Iff.mpr (Tropic.Step.inv_good q8 q13 q9 rfl false false) q53 :); have q55 := (Iff.mp
                                                             (Tropic.Step.inv_good q8 q13 q9 rfl true true) (Tropic.Step.of_zero q8 q9 true q54) :);
                                                             (@Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q24 q13) (HB.a_pos (Slot.I t)) q55 :)
                                                           have q58 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 5 q9 29 rfl rfl) rfl q57
                                                           have q60 := Tropic.spot_intro q8 q20 13 (Tropic.Step.cost q8 q10) 29 rfl rfl
                                                           have q61 := Tropic.Mag.marked _ _ _ _ _ q60 (@Tropic.Mag.rightMark q8 q44 _ q10 (@Tropic.Mag.leftMark q8 q44 _ q16 (@Tropic.Mag.rootMark q8 q44)))
                                                           have q62 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                           have q63 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) _ _ q60 (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q62)
                                                             (Tropic.Mag.twoMark q8 q44)
                                                           have q67 := Tropic.spot_intro q8 q20 30 (2 * Slot.a t) 29 rfl rfl
                                                           have q68 := Tropic.Op.scaleMul q8 2 q13 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q8 2)
                                                           have q69 := Tropic.Lin.rscale _ _ _ _ q67 _ _ (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) _ _ q68
                                                           have q70 := Tropic.Lin.rzPlus _ _ _ q69 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q19 _ (Tropic.spot_intro q8 q20 31 q19 29 rfl rfl) _ _ q67 q12 _
                                                             (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) (@Tropic.Op.subRow q8 q12 _)))
                                                           have q81 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 32 _ 29 rfl rfl) q13 _
                                                             (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) q12 _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) (@Tropic.Op.subRow q8 q12 q13))) 2
                                                           have q82 := Tropic.Lin.rzPlus _ _ _ q81 _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.rzNeg q8 q20 _ q69) _ (@Tropic.Lin.radd q8 q20 q19 _
                                                             (Tropic.spot_intro q8 q20 31 q19 29 rfl rfl) _ _ q67 q12 _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) (@Tropic.Op.subRow q8 q12 _)))
                                                           have q86 := fun (q84 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q12 q13)) => Iff.mp (Tropic.Op.ltNot q8 q13 q12) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q12 q13)
                                                             (@Tropic.Step.sign_cover q8 _ q84))
                                                           have q87 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q8 q20 32 _ 29 rfl rfl) (Classical.byContradiction q86)
                                                           have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 32)) q87 2
                                                           have q105 := Tropic.spot_intro q8 q20 3 (Tropic.Op.sub q8 q9 q10) 29 rfl rfl
                                                           have q106 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 q10)) (Tropic.Op.leSub q8 q9 q10) (And.left (@And.right _ _ ht))
                                                           have q111 := fun (q109 : Tropic.Good q8 true true q9) => @Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q24 q13) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q8 q13 q9 rfl true true) q109)
                                                           have q113 := fun (q103 : ¬Tropic.Promo q8 true q9 q10) => have q104 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) q103 :);
                                                             have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                             (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q105 q106) :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q20 _ q9 _ (@Tropic.Lin.radd q8 q20 _ _
                                                             (@Tropic.spot_intro q8 q20 3 _ 29 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) q9 _ (Tropic.spot_intro q8 q20 5 q9 29 rfl rfl)
                                                             (@Tropic.Op.subRow q8 q9 q10))) _ q107 :); (Tropic.Lin.finish q8 q20 true q9 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q8 q20 5 q9 29 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 29 3))))) q108 0 (@Tropic.checked q8 q20 _ 29 rfl rfl) q111 :)
                                                           have q114 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113)
                                                           have q117 := fun (q115 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q13) (¬Tropic.Good q8 true true q13) (Tropic.Op.ltNot q8 q24 q13) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                             (Tropic.Step.inv_good q8 q13 q9 rfl true true) (@Tropic.Step.of_zero q8 q9 _ q115))
                                                           have q118 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 5 q9 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) q114 q117 (Tropic.Mag.twoMark q8 q44)
                                                           have q123 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 14 q2.bar 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                             (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rightMark q8 q44 _ q31 q50)
                                                           have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 14 q2.bar 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                             (@And.right _ _ (@gaps_d z))) q32 _ q123 (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q125 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q126 := @Iff.mp _ (¬Tropic.Cmp q8 q31 q14 q11) (@Iff.refl _) (And.left (And.right q125))
                                                           have q127 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl)
                                                           have q128 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q44 _ q10 (@Tropic.Mag.leftMark q8 q44 _ q16 (@Tropic.Mag.rootMark q8 q44)))
                                                           have q129 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 16 _ 29 rfl rfl) q128
                                                           have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.weak q8 q20 q44 q35 q14 _ (Tropic.spot_intro q8 q20 15 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 16 _ 29 rfl rfl)
                                                             (@Tropic.Step.cost_lb q8 q14) (@Tropic.Step.cmp_z q8 q31 q14 q11 q126) (Tropic.Mag.twoMark q8 q44))
                                                           have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q127) _ q130
                                                           have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q14 29 rfl rfl) q126 q32 _ q131
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q134 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q50)
                                                           have q135 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 18 _ 29 rfl rfl) q134
                                                           have q136 := @Iff.mp _ (¬Tropic.Cmp q8 q14 q15 q11) (@Iff.refl _) (@And.right _ _ (And.right q125))
                                                           have q137 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 17 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 18 _ 29 rfl rfl) (Tropic.Step.cost_lb q8 q15)
                                                             (Tropic.Step.cmp_z _ _ _ _ q136) (Tropic.Mag.twoMark q8 q44)
                                                           have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q127) _ (Tropic.Mag.plus _ _ _ _ q135 _ q137)
                                                           have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 17 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                             (And.right q125))) q32 _ q138 (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q140 := @Iff.mp _ (¬Tropic.Cmp q8 q10 q16 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
                                                           have q141 := Tropic.spot_intro q8 q20 20 (Tropic.Step.cost q8 q16) 29 rfl rfl
                                                           have q142 := Tropic.Mag.marked _ _ _ _ _ q141 (@Tropic.Mag.rightMark q8 q44 _ q16 (@Tropic.Mag.rootMark q8 q44))
                                                           have q143 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q16 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                           have q144 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 19 q16 29 rfl rfl) _ _ q141 (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q143)
                                                             (Tropic.Mag.twoMark q8 q44)
                                                           have q145 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q127) _ (Tropic.Mag.plus _ _ _ _ q142 _ q144)
                                                           have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 19 q16 29 rfl rfl) q140 q32 _ q145
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q148 := Tropic.spot_intro q8 q20 21 (Scale.v (d z)) 29 rfl rfl
                                                           have q149 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Scale.v (d z)) q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
                                                           have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q44 _ q127) _ (@Tropic.Mag.plus q8 q20 q44 _ (@Tropic.Mag.marked q8 q20 q44 _ _
                                                             (@Tropic.spot_intro q8 q20 22 _ 29 rfl rfl) q51) _ (@Tropic.Mag.weak q8 q20 q44 q35 _ _ q148 _ _ (@Tropic.spot_intro q8 q20 22 _ 29 rfl rfl) (@Tropic.Step.cost_lb q8 _)
                                                             (@Tropic.Step.cmp_z q8 q16 _ q11 q149) (Tropic.Mag.twoMark q8 q44)))
                                                           have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ q148 q149 q32 _ q150 (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q163 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q10) q16) (Scale.v
                                                             (d z))) q31) q14) q29)
                                                           have q164 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q163)
                                                           have q165 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q164)
                                                           have q166 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q165)
                                                           have q167 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q60 q166) 2
                                                           have q168 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q58) _ q167
                                                           have q171 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q8 q11 2) (Tropic.Op.oneRow q8)
                                                           have q172 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q20 27 (1 / 2) 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 28 q18 29 rfl rfl) _ _ q171
                                                           have q173 := Tropic.Lin.rzPlus _ _ _ q172 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 29 _ 29 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro q8 q20 27 (1 / 2) 29 rfl rfl)
                                                             (@Tropic.Op.subRow q8 _ _))
                                                           have q174 := Tropic.spot_intro q8 q20 29 (Tropic.Op.sub q8 (1 / 2) (HPrime.log p)) 29 rfl rfl
                                                           have q175 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q8 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                           have q178 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                           have q180 := fun (q170 : ¬Tropic.Promo q8 true q18 (HPrime.log p)) => have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 26)))
                                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q170) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 29))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q174 q175) :);
                                                             have q177 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q173) _ q176 :);
                                                             (Tropic.Lin.finish q8 q20 true q18 true (Tropic.Pack.spot (Nat.pow 29 28)) (Tropic.spot_intro q8 q20 28 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 28)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 29 29)) (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 29 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 29))))) q177 0 (@Tropic.checked q8 q20 _ 29 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q178) :)
                                                           have q181 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180)
                                                           have q184 := fun (q182 : Tropic.Good q8 false false q18) => Tropic.Op.scalePos _ _ _ _ q178 (Tropic.Step.of_zero _ _ true q182)
                                                           have q185 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q2 p) hp)
                                                             (Tropic.Step.cmp_link _ q35 _ _ q181 q184) (@Tropic.Mag.rightMark q8 _ _ q29 q163)
                                                           have q189 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzPlus q8 q20 _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 24 _ 29 rfl rfl) q10 _
                                                             (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 (Slot.t s) 29 rfl rfl) (@Tropic.Op.subRow q8 _ q10)) _ (@Tropic.Lin.radd q8 q20 _ _
                                                             (@Tropic.spot_intro q8 q20 25 _ 29 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 (Slot.t t) 29 rfl rfl) (@Tropic.Op.subRow q8 _ q10)))
                                                           have q193 := Tropic.spot_intro q8 q20 24 (Tropic.Op.sub q8 (Slot.t s) q10) 29 rfl rfl
                                                           have q194 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t s) q10)) (Tropic.Op.leSub q8 (Slot.t s) q10) (And.right (@And.right _ _ hs))
                                                           have q195 := Tropic.spot_intro q8 q20 25 (Tropic.Op.sub q8 (Slot.t t) q10) 29 rfl rfl
                                                           have q196 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (Slot.t t) q10)) (Tropic.Op.leSub q8 (Slot.t t) q10) (And.right (@And.right _ _ ht))
                                                           have q197 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q193 q194) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 29 25))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q195 q196)
                                                           have q204 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q10) q16) (Scale.v
                                                             (d z))) q31) q14) q29)
                                                           have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q127) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.marked q8 q20 _ q16 _ q141
                                                             (@Tropic.Mag.rightMark q8 _ _ q16 q165)) _ (@Tropic.Mag.weak q8 q20 _ q35 q16 _ (Tropic.spot_intro q8 q20 19 q16 29 rfl rfl) _ _ q141 (Tropic.Step.cost_lb q8 q16)
                                                             (Tropic.Step.cmp_z _ _ _ _ q143) q204))
                                                           have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 19 q16 29 rfl rfl) q140 q32 _ q210
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q212 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q127) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.marked q8 q20 _ _ _ (@Tropic.spot_intro q8 q20 22 _ 29 rfl rfl)
                                                             (@Tropic.Mag.rightMark q8 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q164))) _ (@Tropic.Mag.weak q8 q20 _ q35 _ _ q148 _ _ (@Tropic.spot_intro q8 q20 22 _ 29 rfl rfl)
                                                             (@Tropic.Step.cost_lb q8 _) (@Tropic.Step.cmp_z q8 q16 _ q11 q149) q204))
                                                           have q213 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ q148 q149 q32 _ q212 (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q215 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 14 q2.bar 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                             (@And.right _ _ (@gaps_d z))) q32 _ (@Tropic.Mag.weak q8 q20 _ q31 _ _ (Tropic.spot_intro q8 q20 14 q2.bar 29 rfl rfl) q11 _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl)
                                                             (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30) (@Tropic.Mag.rightMark q8 _ _ q31 q164)) (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q216 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q127) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.marked q8 q20 _ q14 _
                                                             (@Tropic.spot_intro q8 q20 16 _ 29 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q163))) _ (@Tropic.Mag.weak q8 q20 _ q35 q14 _
                                                             (Tropic.spot_intro q8 q20 15 q14 29 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 16 _ 29 rfl rfl) (@Tropic.Step.cost_lb q8 q14) (@Tropic.Step.cmp_z q8 q31 q14 q11 q126) q204))
                                                           have q217 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 15 q14 29 rfl rfl) q126 q32 _ q216
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q219 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q127) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.marked q8 q20 _ q15 _
                                                             (@Tropic.spot_intro q8 q20 18 _ 29 rfl rfl) (@Tropic.Mag.leftMark q8 _ q15 q10 (Tropic.Mag.leftMark _ _ _ _ q165))) _ (@Tropic.Mag.weak q8 q20 _ q35 q15 _
                                                             (Tropic.spot_intro q8 q20 17 q15 29 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 18 _ 29 rfl rfl) (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q136) q204))
                                                           have q220 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 17 q15 29 rfl rfl) q136 q32 _ q219
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q221 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ q148 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d z))) q32 _ q212
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                           have q227 := fun (q1 : ¬Scale.Mod q2.G q6) => have q42 := (fun (q39 : Tropic.Good q8 false false q12) => have q41 := (Tropic.Step.prod_right _ q5 _ q6 (Tropic.Op.divRow q8 q5 q12)
                                                             (Iff.mpr q40 q39) :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q41 :) :); have q43 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) _ _ q38 rfl q42 :);
                                                             have q45 := (Tropic.Mag.ofUnit _ _ q44 _ (Tropic.Mag.negUnit _ _ _ q43) :); have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.ofUnit q8 q20 q44 _
                                                             (@Tropic.Mag.ofMul q8 q20 q5 _ (Tropic.spot_intro q8 q20 10 q5 29 rfl rfl) _ _ q38 q6 _ (Tropic.spot_intro q8 q20 7 q6 29 rfl rfl) (Tropic.Op.divRow q8 q5 q12)
                                                             (@Tropic.Step.cmp_z q8 q15 q6 q11 q1))) :); have q49 := (fun (q47 : Tropic.Good q8 false false q5) => have q48 := (Tropic.Step.prod_left q8 q5 (Tropic.Op.inv q8 q12) q6
                                                             (Tropic.Op.divRow q8 q5 q12) q47 :); (Tropic.Step.cmp_z q8 q15 q6 q11 q1 q48 :) :); have q101 := (fun (q65 : ¬Tropic.Cmp q8 q35 q13 q12) => have q72 := (fun
                                                             (q71 : Tropic.Promo q8 true q13 q12) => q65 (Tropic.Step.promo_cmp _ _ _ _ q71) :); have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                             (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) q72 :); have q78 := (fun (q66 : ¬Tropic.Cmp q8 q35 q13 q19) => have q74 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                                             (Tropic.spot_intro q8 q20 31 q19 29 rfl rfl) q66 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) q73 (Tropic.Pack.spot
                                                             (Nat.pow 29 31)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q70) _ q75 :); (Tropic.Lin.finish q8 q20 true q13 true (Tropic.Pack.spot
                                                             (Nat.pow 29 12)) (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 30)) 1)
                                                             (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 12)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 31))
                                                             (Tropic.Pack.spot (Nat.pow 29 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))
                                                             (Tropic.Pack.spot (Nat.pow 29 31)))) q76 1 (@Tropic.checked q8 q20 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q24 q13) (HB.a_pos (Slot.I t))) :) :);
                                                             have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 31 q19 29 rfl rfl) (Classical.byContradiction q78) q57
                                                             (Tropic.Mag.rootMark q8 q35) :); have q94 := (fun (q91 : Tropic.Good q8 true false q19) => have q92 := (Tropic.Step.sign_zero _ _ q91 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q12 _)
                                                             (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q57 q92 :) :); have q96 := (fun (q80 : ¬Tropic.Promo q8 true q19 q12) =>
                                                             have q83 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) q80 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 29 8))) q83 _ q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q82) _ q89 :); (Tropic.Lin.finish q8 q20 true q19 false (Tropic.Pack.spot
                                                             (Nat.pow 29 31)) (Tropic.spot_intro q8 q20 31 q19 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 29 32)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 12)) 2)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 31)) (Tropic.Pack.spot (Nat.pow 29 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 32)) 2))) q90 0 (@Tropic.checked q8 q20 _ 29 rfl rfl) q94 :) :);
                                                             have q97 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96) :); have q98 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q57 :);
                                                             have q99 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q20 31 q19 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) q97 q98 (Tropic.Mag.rootMark q8 q35) :);
                                                             have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) q65 q42 _
                                                             (Tropic.Mag.plus _ _ _ _ q79 _ q99) (@Tropic.checked q8 q20 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q100 :) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _
                                                             (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) (Classical.byContradiction q101) q57 (Tropic.Mag.twoMark q8 q44) :); have q153 := (fun
                                                             (q37 : Tropic.Cmp q8 q35 q5 x) => have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 11 x 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl)
                                                             (And.right hx) (Tropic.Step.cmp_link _ _ _ _ q37 q49) q51 :); have q59 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.ofUnit _ _ q44 _ q58) :);
                                                             have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 10 q5 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 11 x 29 rfl rfl) q37 q49 (Tropic.Mag.twoMark q8 q44) :);
                                                             have q119 := (Tropic.Mag.plus _ _ _ _ q64 _ (Tropic.Mag.plus _ _ _ _ q102 _ q118) :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q63) _ q119 :);
                                                             have q121 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q59) _ q120 :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _
                                                             (Tropic.spot_intro q8 q20 7 q6 29 rfl rfl) q1 q32 _ q121 (@Tropic.checked q8 q20 _ 29 rfl rfl) :); have q133 := (Tropic.Mag.joinOut _ _ _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q122 q124) q132 :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q133 q139) q146 :); (Tropic.Mag.finish _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q147 q151) :) :); have q154 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 11 x 29 rfl rfl) q153 :); have q158 := (fun
                                                             (q34 : ¬Tropic.Cmp q8 q35 q5 q4) => have q155 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 23 q4 29 rfl rfl) q34 :);
                                                             have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q154 (Tropic.Pack.spot (Nat.pow 29 23)) q155 :);
                                                             (Tropic.Lin.finish q8 q20 false q5 true (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.spot_intro q8 q20 10 q5 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q156) 0
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl) q49 :) :); have q159 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q49 :); have q160 := (Tropic.Mag.ofMul _ _ _ _
                                                             (Tropic.spot_intro q8 q20 2 q3 29 rfl rfl) _ _ q33 _ _ (Tropic.spot_intro q8 q20 23 q4 29 rfl rfl) rfl q159 :); have q161 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8
                                                             (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 q10) q16) (Scale.v (d z))) q31) q14) q29) _ q160 :);
                                                             have q162 := (Tropic.Mag.plus _ _ _ _ q161 _ (@Tropic.Mag.ofUnit q8 q20 _ _ (Tropic.Mag.negUnit _ _ _ q43)) :); have q169 := (Tropic.Mag.plus _ _ _ _
                                                             (@Tropic.Mag.ofUnit q8 q20 _ _ (@Tropic.Mag.ofMul q8 q20 q5 _ (Tropic.spot_intro q8 q20 10 q5 29 rfl rfl) _ _ q38 q6 _ (Tropic.spot_intro q8 q20 7 q6 29 rfl rfl)
                                                             (Tropic.Op.divRow q8 q5 q12) (@Tropic.Step.cmp_z q8 q15 q6 q11 q1))) _ q168 :); have q186 := (Tropic.Mag.plus _ _ _ _ q185 _ (@Tropic.Mag.weak q8 q20 _ q35 q5 _
                                                             (Tropic.spot_intro q8 q20 10 q5 29 rfl rfl) q4 _ (Tropic.spot_intro q8 q20 23 q4 29 rfl rfl) (Classical.byContradiction q158) q49 (@Tropic.Mag.twoMark q8 _)) :);
                                                             have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q20 _ _ (@Tropic.Mag.weak q8 q20 _ q35 q10 _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) _ _ q60
                                                             (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.twoMark q8 _)) 2) _ q186 :); have q203 := (fun (q200 : Tropic.Good q8 false false q3) =>
                                                             have q201 := (Tropic.Step.prod_left q8 q3 (HPrime.log p) q4 rfl q200 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q158) q49 q201 :) :); have q223 := (fun
                                                             (q28 : ¬Tropic.Good q8 true true q3) => have q199 := (fun (q188 : ¬Tropic.Cmp q8 q35 q3 q10) => have q190 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                             (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) q188 :); have q191 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q190 2 :);
                                                             have q192 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q189) _ q191 :); (Tropic.Lin.finish q8 q20 true q3 true (Tropic.Pack.spot (Nat.pow 29 2))
                                                             (Tropic.spot_intro q8 q20 2 q3 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                                             (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24))
                                                             (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.spot
                                                             (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) 2)) (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25))))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q197) 0
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl) q28 :) :); have q205 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 2 q3 29 rfl rfl) _ _
                                                             (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) (Classical.byContradiction q199) q203 q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q20 _ q35 q9 _
                                                             (Tropic.spot_intro q8 q20 5 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 4 q10 29 rfl rfl) q114 q117 (@Tropic.Mag.twoMark q8 _)) _ q205 :); have q207 := (Tropic.Mag.plus _ _ _ _
                                                             (@Tropic.Mag.weak q8 q20 _ q35 q13 _ (Tropic.spot_intro q8 q20 12 q13 29 rfl rfl) q12 _ (Tropic.spot_intro q8 q20 8 q12 29 rfl rfl) (Classical.byContradiction q101) q57
                                                             (@Tropic.Mag.twoMark q8 _)) _ q206 :); have q208 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q162 _ q169) _ (Tropic.Mag.plus _ _ _ _ q187 _ q207) :);
                                                             have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q11 29 rfl rfl) _ _ (Tropic.spot_intro q8 q20 7 q6 29 rfl rfl) q1 q32 _ q208
                                                             (@Tropic.checked q8 q20 _ 29 rfl rfl) :); have q214 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q209 q211) q213 :); have q218 := (Tropic.Mag.joinOut _ _ _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q214 q215) q217 :); have q222 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q218 q220) q221 :); (Tropic.Mag.finish _ _ q222 :) :);
                                                             have q224 := (Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q8 q20 2 q3 29 rfl rfl) (Classical.byContradiction q223) :); have q225 := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.spot (Nat.pow 29 1)) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q224 :);
                                                             (Tropic.Lin.finish q8 q20 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q225) 0 (@Tropic.checked q8 q20 _ 29 rfl rfl)
                                                                (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q24 _) (@Slot.t_pos s)) :)
                                                           exact Classical.byContradiction q227)) pos b
  exact ⟨_,pos,d,u,h.joint_vs r⟩

lemma stroke_slits :
    z.stroke 1 ◃ z.plain (p := p) s ≤ z.slit s t ∧
    z.stroke 1 ◃ z.plain (p := p) t ≤ z.slit t s := by
  have hs := h.low; have ht := h.high; have hp := h.has
  refine h.slits_u (fun c y => ?_)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Cell.height c (ieval (rhythm z 1) c)
   let q3 := Cell.pitch c t
   let q4 := q2 * q3
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := z.toSettings
   let q8 := Scale.v q7.G
   let q9 := Tropic.Step.one q6
   let q10 := q7.bar
   have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q12 := q2 - q10 / 4
   have q13 := @Iff.mp _ (¬Tropic.Cmp q6 q8 q9 q12) (@Iff.refl _) (@beats_one qi1 z p c)
   let q15 := Tropic.Op.inv q6 4
   have q16 := Tropic.Op.flipMul q6 q10 q15 (q10 / 4) (Tropic.Op.divRow q6 q10 4)
   have q17 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 4)
   let q18 := (Slot.a t)⁻¹
   let q19 := slotCap z
   let q20 := HPrime.log p
   let q21 := HB.a (Slot.I t)
   let q22 := floorWide z
   have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q24 : (Tropic.Basis q6) := { base := 29, env := Tropic.fork q6 18 (Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q12) fun h => q9) (Tropic.fork q6 2 (fun h => q10) fun h => q10 / 4))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q2) fun h => Tropic.Op.sub q6 q18 q19) (Tropic.fork q6 6 (fun h => q19) (Tropic.fork q6 7 (fun h => q18) fun h => q3)))) (Tropic.fork q6 13
                                      (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q4) fun h => Slot.t s) (Tropic.fork q6 11 (fun h => q20) (Tropic.fork q6 12 (fun h => Slot.t s * q20) fun h => q21))) (Tropic.fork q6 15 (Tropic.fork q6 14
                                      (fun h => Tropic.Step.cost q6 q19) fun h => q22) (Tropic.fork q6 16 (fun h => Tropic.Step.cost q6 q22) (Tropic.fork q6 17 (fun h => Scale.v (d z)) fun h => Tropic.Step.cost q6 (Scale.v (d z)))))))
                                      (Tropic.fork q6 27 (Tropic.fork q6 22 (Tropic.fork q6 20 (Tropic.fork q6 19 (fun h => q15) fun h => Tropic.Op.inv q6 2) (Tropic.fork q6 21 (fun h => 1 / 2) fun h => Tropic.Op.sub q6 (1 / 2) q20))
     (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => Tropic.Op.sub q6 (Slot.t s) q19) fun h => Tropic.Op.sub q6 q3 q21) (Tropic.fork q6 25 (fun h => ask z p s - Slot.t s * q20) (Tropic.fork q6 26 (fun h => Scale.v q7.h) fun h =>
     Tropic.Step.cost q6 (Scale.v q7.h))))) (Tropic.fork q6 32 (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q8) fun h => Tropic.Step.cost q6 q8) (Tropic.fork q6 30 (fun h => Slot.t t) (Tropic.fork q6 31 (fun h => Slot.t t * q20) fun h =>
     Tropic.Op.sub q6 (Slot.t t) q19))) (Tropic.fork q6 34 (Tropic.fork q6 33 (fun h => ask z p s) fun h => ask z p t) (Tropic.fork q6 35 (fun h => ask z p s + ask z p t) (Tropic.fork q6 36 (fun h => Tropic.Op.sub q6
     (ask z p s + ask z p t) q4) fun h => ask z p t - Slot.t t * q20))))) }
   have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q24 3 (q10 / 4) 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q16 q17)
   have q26 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 q12 _ (@Tropic.spot_intro q6 q24 0 q12 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 3 (q10 / 4) 29 rfl rfl) q2 _
     (@Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) 4
   have q27 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
   let q29 := Tropic.Step.two q6
   have q30 := Tropic.spot_intro q6 q24 17 (Scale.v (d z)) 29 rfl rfl
   have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q22 (Scale.v (d z)) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q32 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (d z)) q10 q9) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
   have q33 := Tropic.Step.cmp_link q6 (Scale.v q7.r) q10 q9 (@And.right _ _ (@Settings.on_r q7)) (Tropic.Step.cmp_z _ _ _ _ q32)
   have q34 := Tropic.spot_intro q6 q24 18 (Tropic.Step.cost q6 (Scale.v (d z))) 29 rfl rfl
   have q35 := Tropic.Mag.marked _ _ _ _ _ q34 (@Tropic.Mag.rightMark q6 _ q22 _ (@Tropic.Mag.leftMark q6 _ _ q19 (@Tropic.Mag.rootMark q6 _)))
   let q36 := Scale.v q7.u
   have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q36 (Scale.v (d z)) q9) (@Iff.refl _) (@And.left _ _ (@gaps_d z))
   let q38 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q22 (Scale.v (d z))) q19
   have q39 := Tropic.Mag.weak _ _ _ q29 _ _ q30 _ _ q34 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q6 q38)
   have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (@Tropic.Mag.ofOne q6 q24 _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39)
   have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ q30 q31 q33 _ q40 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   let q44 := Tropic.Step.zero q6
   have q46 := fun (q43 : Tropic.Good q6 false false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q44 q3) (@Cell.pitch_pos qi1 z p c t) (Tropic.Step.of_zero q6 q3 true q43)
   have q50 := Tropic.spot_intro q6 q24 33 (ask z p s) 29 rfl rfl
   have q51 := Tropic.spot_intro q6 q24 34 (ask z p t) 29 rfl rfl
   have q52 := Tropic.spot_intro q6 q24 35 (ask z p s + ask z p t) 29 rfl rfl
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q51 _ _ q52 rfl) _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 36 _ 29 rfl rfl) q4 _
     (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) _ _ q52 (@Tropic.Op.subRow q6 _ q4)))
   have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzPlus q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 25 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 12 _ 29 rfl rfl) _ _ q50 (@Tropic.Op.subRow q6 _ _)) _
     (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 37 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 31 _ 29 rfl rfl) _ _ q51 (@Tropic.Op.subRow q6 _ _)))
   have q59 := Tropic.spot_intro q6 q24 12 (Slot.t s * q20) 29 rfl rfl
   have q61 := Tropic.spot_intro q6 q24 10 (Slot.t s) 29 rfl rfl
   have q64 := fun (q62 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q44 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q62)
   have q66 := Tropic.spot_intro q6 q24 20 (Tropic.Op.inv q6 2) 29 rfl rfl
   have q67 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
   have q68 := Tropic.Lin.rscale _ _ _ _ q66 _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ q67
   have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.rscale q6 q24 q15 _ (Tropic.spot_intro q6 q24 19 q15 29 rfl rfl) q9 _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) 4 1 q17)) _ q68
   have q70 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
   have q71 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q24 21 (1 / 2) 29 rfl rfl) _ _ q66 _ _ q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q71 2) _ (@Tropic.Lin.rzTimes q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 22 _ 29 rfl rfl) q20 _ (Tropic.spot_intro q6 q24 11 q20 29 rfl rfl) _ _
     (Tropic.spot_intro q6 q24 21 (1 / 2) 29 rfl rfl) (@Tropic.Op.subRow q6 _ q20)) 2)
   have q73 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q69 _ q72)
   have q76 := Tropic.spot_intro q6 q24 22 (Tropic.Op.sub q6 (1 / 2) q20) 29 rfl rfl
   have q77 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (1 / 2) q20)) (Tropic.Op.leSub q6 (1 / 2) q20) (And.left (HPrime.log_bounds p))
   have q78 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q76 q77) 2
   have q81 := fun (q65 : ¬Tropic.Promo q6 true q15 q20) => have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q24 11 q20 29 rfl rfl) q65 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 11))) q74 2 :); have q79 := (Tropic.Lin.plus _ _ _ _ _ q73 _ (Tropic.Lin.plus _ _ _ _ _ q75 _ q78) :);
     (Tropic.Lin.finish q6 q24 true q15 true (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.spot_intro q6 q24 19 q15 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 29 19)) 4) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 2) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 29 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 20)) 1))) 2)
        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 21)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) 2))) q79 3 (@Tropic.checked q6 q24 _ 29 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q17) :)
   have q82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81)
   have q85 := fun (q83 : Tropic.Good q6 false false q15) => Tropic.Op.scalePos _ _ _ _ q17 (Tropic.Step.of_zero _ _ true q83)
   have q86 := Tropic.Step.prod_nz q6 (Slot.t s) q20 (Slot.t s * q20) rfl q64 (Tropic.Step.cmp_link _ q29 _ _ q82 q85)
   have q87 := Tropic.Mag.ofMul _ _ _ _ q61 _ _ (Tropic.spot_intro q6 q24 11 q20 29 rfl rfl) _ _ q59 rfl q86
   let q88 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (d z)) q19) q22) q36
   have q94 := fun (q90 : Tropic.Good q6 false false q21) => have q91 := (Iff.mpr (Tropic.Step.inv_good q6 q21 q18 rfl false false) q90 :); have q92 := (Iff.mp (Tropic.Step.inv_good q6 q21 q18 rfl true true)
     (Tropic.Step.of_zero q6 q18 true q91) :); (@Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q44 q21) (HB.a_pos (Slot.I t)) q92 :)
   have q95 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q24 13 q21 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 7 q18 29 rfl rfl) rfl q94
   have q96 := Tropic.spot_intro q6 q24 14 (Tropic.Step.cost q6 q19) 29 rfl rfl
   have q97 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q88 _ q22 (@Tropic.Mag.leftMark q6 q88 _ q36 (@Tropic.Mag.rootMark q6 q88)))
   have q98 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q96 q97) 2
   have q99 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q19 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q100 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) _ _ q96 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q6 q88)
   have q101 := Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.times _ _ _ _ q100 2)
   have q102 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q95) _ q101
   have q103 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 11 q20 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) (Tropic.Op.impApp _ _ (Settings.on_p q7 p) hp) (Tropic.Step.cmp_link _ q29 _ _ q82 q85)
     (@Tropic.Mag.rightMark q6 q88 _ q36 (@Tropic.Mag.rootMark q6 q88))
   have q107 := Tropic.spot_intro q6 q24 23 (Tropic.Op.sub q6 (Slot.t s) q19) 29 rfl rfl
   have q108 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q19)) (Tropic.Op.leSub q6 (Slot.t s) q19) (And.right (@And.right _ _ hs))
   have q109 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q107 q108
   have q113 := fun (q105 : ¬Tropic.Cmp q6 q29 (Slot.t s) q19) => have q106 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) q105 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q24 _ _ _ (@Tropic.Lin.radd q6 q24 _ _
     (@Tropic.spot_intro q6 q24 23 _ 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) _ _ q61 (@Tropic.Op.subRow q6 _ q19))) _ q110 :);
     (Tropic.Lin.finish q6 q24 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 29 10)) q61 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))))) q111 0 (@Tropic.checked q6 q24 _ 29 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q6 q44 (Slot.t s)) (Slot.t_pos s)) :)
   have q114 := Tropic.Mag.weak _ _ _ _ _ _ q61 _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) (Classical.byContradiction q113) q64 (Tropic.Mag.twoMark q6 q88)
   have q116 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q6 q24 _ (@Tropic.Lin.radd q6 q24 _ _ (@Tropic.spot_intro q6 q24 24 _ 29 rfl rfl) q21 _ (Tropic.spot_intro q6 q24 13 q21 29 rfl rfl) q3 _
     (Tropic.spot_intro q6 q24 8 q3 29 rfl rfl) (@Tropic.Op.subRow q6 q3 q21)))
   have q120 := fun (q118 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q3 q21)) => Iff.mp (Tropic.Op.ltNot q6 q21 q3) (And.left (@Cell.Lit.pitch qi1 _ _ _ _ y ht)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q3 q21)
     (@Tropic.Step.sign_cover q6 _ q118))
   have q121 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q6 q24 24 _ 29 rfl rfl) (Classical.byContradiction q120)
   have q124 := fun (q115 : ¬Tropic.Cmp q6 q29 q21 q3) => have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 8 q3 29 rfl rfl) q115 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 8))) q117 (Tropic.Pack.spot (Nat.pow 29 24)) q121 :); (Tropic.Lin.finish q6 q24 true q21 true (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.spot_intro q6 q24 13 q21 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 24)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.spot (Nat.pow 29 24)))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q122) 0
                                                                          (@Tropic.checked q6 q24 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q44 q21) (HB.a_pos (Slot.I t))) :)
   have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 13 q21 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 8 q3 29 rfl rfl) (Classical.byContradiction q124) q94 (Tropic.Mag.twoMark q6 q88)
   have q128 := Tropic.spot_intro q6 q24 5 (Tropic.Op.sub q6 q18 q19) 29 rfl rfl
   have q129 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q18 q19)) (Tropic.Op.leSub q6 q18 q19) (And.left (@And.right _ _ ht))
   have q134 := fun (q132 : Tropic.Good q6 true true q18) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q44 q21) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q21 q18 rfl true true) q132)
   have q136 := fun (q126 : ¬Tropic.Cmp q6 q29 q18 q19) => have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 6))) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q128 q129) :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q24 _ q18 _ (@Tropic.Lin.radd q6 q24 _ _
     (@Tropic.spot_intro q6 q24 5 _ 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) q18 _ (Tropic.spot_intro q6 q24 7 q18 29 rfl rfl) (@Tropic.Op.subRow q6 q18 q19))) _ q130 :);
     (Tropic.Lin.finish q6 q24 true q18 true (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q6 q24 7 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
        (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) q131 0
        (@Tropic.checked q6 q24 _ 29 rfl rfl) q134 :)
   have q139 := fun (q137 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q21) (¬Tropic.Good q6 true true q21) (Tropic.Op.ltNot q6 q44 q21) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q6 q21 q18 rfl true true)
     (@Tropic.Step.of_zero q6 q18 _ q137))
   have q140 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q24 7 q18 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) (Classical.byContradiction q136) q139 (Tropic.Mag.twoMark q6 q88)
   have q141 := Tropic.Mag.plus _ _ _ _ q114 _ (Tropic.Mag.plus _ _ _ _ q125 _ q140)
   have q144 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q22 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q145 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl)
   have q146 := Tropic.spot_intro q6 q24 16 (Tropic.Step.cost q6 q22) 29 rfl rfl
   have q147 := Tropic.Mag.marked _ _ _ _ _ q146 (@Tropic.Mag.rightMark q6 q88 _ q22 (@Tropic.Mag.leftMark q6 q88 _ q36 (@Tropic.Mag.rootMark q6 q88)))
   have q148 := @Iff.mp _ (¬Tropic.Cmp q6 q36 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q149 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q24 15 q22 29 rfl rfl) _ _ q146 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q148) (Tropic.Mag.twoMark q6 q88)
   have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q145) _ (Tropic.Mag.plus _ _ _ _ q147 _ q149)
   have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 q22 29 rfl rfl) q144 q33 _ q150 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q152 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q88 _ q22 (@Tropic.Mag.leftMark q6 q88 _ q36 (@Tropic.Mag.rootMark q6 q88)))
   have q153 := Tropic.Mag.weak _ _ _ q29 _ _ q30 _ _ q34 (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q6 q88)
   have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q152) _ q153
   have q155 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q145) _ q154
   have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ q30 q31 q33 _ q155 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q163 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q19) q22) (Scale.v (d z))) (Scale.v q7.r)) (Scale.v q7.h))
   have q164 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q163)
   have q165 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q164)
   have q166 := Tropic.Mag.marked _ _ _ _ _ q96 (Tropic.Mag.rightMark _ _ _ _ q165)
   have q167 := Tropic.Mag.plus _ _ _ _ q166 _ (@Tropic.Mag.weak q6 q24 _ q29 q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) _ _ q96 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q99) (@Tropic.Mag.twoMark q6 _))
   have q169 := Tropic.spot_intro q6 q24 25 (ask z p s - Slot.t s * q20) 29 rfl rfl
   have q170 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q8 q19) q22) (Scale.v (d z))) (Scale.v q7.r)) (Scale.v q7.h))
   have q172 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q24 _ q29 q21 _ (Tropic.spot_intro q6 q24 13 q21 29 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 8 q3 29 rfl rfl) (Classical.byContradiction q124) q94 q170) _
     (@Tropic.Mag.weak q6 q24 _ q29 q18 _ (Tropic.spot_intro q6 q24 7 q18 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) (Classical.byContradiction q136) q139 q170)
   have q175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ q145) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.marked q6 q24 _ q22 _ q146 (@Tropic.Mag.rightMark q6 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q164))) _
     (@Tropic.Mag.weak q6 q24 _ q29 q22 _ (Tropic.spot_intro q6 q24 15 q22 29 rfl rfl) _ _ q146 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q148) q170))
   have q176 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 q22 29 rfl rfl) q144 q33 _ q175 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ q145) _ (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.marked q6 q24 _ _ _ q34 (@Tropic.Mag.rightMark q6 _ _ _ q164)) _ (@Tropic.Mag.weak q6 q24 _ q29 _ _ q30 _ _ q34
     (Tropic.Step.cost_lb q6 (Scale.v (d z))) (Tropic.Step.cmp_z _ _ _ _ q37) q170))
   have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ q30 q31 q33 _ q177 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q180 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q32 q33 _ (@Tropic.Mag.weak q6 q24 _ _ q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q9 _
     (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) (@And.right _ _ (@Settings.on_r q7)) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.rightMark q6 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q163))) (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q181 := Tropic.spot_intro q6 q24 26 (Scale.v q7.h) 29 rfl rfl
   have q182 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q7.r) (Scale.v q7.h) q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q7))
   have q183 := Tropic.Mag.weak _ _ _ q29 _ _ q181 _ _ (@Tropic.spot_intro q6 q24 27 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 (Scale.v q7.h)) (Tropic.Step.cmp_z _ _ _ _ q182) q170
   have q184 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ _ _ (@Tropic.spot_intro q6 q24 27 _ 29 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q163)) _ q183
   have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ q145) _ q184
   have q186 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ q181 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q7))) q33 _ q185 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q188 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q7.h) q8 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q7))
   have q189 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q24 28 q8 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 29 _ 29 rfl rfl) (Tropic.Step.cost_lb q6 q8) (Tropic.Step.cmp_z _ _ _ _ q188) q170
   have q190 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q24 _ q8 _ (@Tropic.spot_intro q6 q24 29 _ 29 rfl rfl) (@Tropic.Mag.leftMark q6 _ q8 q19 q165)) _ q189
   have q191 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ q145) _ q190
   have q192 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 28 q8 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q7))) q33 _ q191
     (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q196 := Tropic.spot_intro q6 q24 31 (Slot.t t * q20) 29 rfl rfl
   have q198 := Tropic.spot_intro q6 q24 30 (Slot.t t) 29 rfl rfl
   have q201 := fun (q199 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q44 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q6 (Slot.t t) true q199)
   have q202 := Tropic.Step.prod_nz q6 (Slot.t t) q20 (Slot.t t * q20) rfl q201 (Tropic.Step.cmp_link _ q29 _ _ q82 q85)
   have q203 := Tropic.Mag.ofMul _ _ _ _ q198 _ _ (Tropic.spot_intro q6 q24 11 q20 29 rfl rfl) _ _ q196 rfl q202
   have q207 := Tropic.spot_intro q6 q24 32 (Tropic.Op.sub q6 (Slot.t t) q19) 29 rfl rfl
   have q208 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q19)) (Tropic.Op.leSub q6 (Slot.t t) q19) (And.right (@And.right _ _ ht))
   have q209 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ q207 q208
   have q213 := fun (q205 : ¬Tropic.Cmp q6 q29 (Slot.t t) q19) => have q206 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) q205 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 6))) q206 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))) q209 :); have q211 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q24 _ _ _ (@Tropic.Lin.radd q6 q24 _ _
     (@Tropic.spot_intro q6 q24 32 _ 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) _ _ q198 (@Tropic.Op.subRow q6 _ q19))) _ q210 :);
     (Tropic.Lin.finish q6 q24 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 29 30)) q198 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 32)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 29 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 32))))) q211 0 (@Tropic.checked q6 q24 _ 29 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q6 q44 (Slot.t t)) (Slot.t_pos t)) :)
   have q214 := Tropic.Mag.weak _ _ _ _ _ _ q198 _ _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) (Classical.byContradiction q213) q201 (Tropic.Mag.twoMark q6 q88)
   have q215 := Tropic.Mag.plus _ _ _ _ q214 _ (Tropic.Mag.plus _ _ _ _ q125 _ q140)
   have q225 := @Cell.height_nonneg qi1 z p c (ieval (rhythm z 1) c)
   have q228 := fun (q226 : ¬Tropic.Good q6 true false q3) => @Iff.mp (0 < q3) (¬Tropic.Good q6 true true q3) (Tropic.Op.ltNot q6 q44 q3) (@Cell.pitch_pos qi1 z p c t) (Tropic.Step.sign_cover _ _ q226)
   have q229 := Tropic.Step.prod_sign q6 q2 q3 q4 rfl false false q225 (Classical.byContradiction q228)
   have q237 := Tropic.Mag.marked _ _ _ _ _ q96 (@Tropic.Mag.rightMark q6 q38 _ q19 (@Tropic.Mag.rootMark q6 q38))
   have q238 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q95) _ q237
   have q242 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q38 _ q19 (@Tropic.Mag.rootMark q6 q38))
   have q243 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q24 15 q22 29 rfl rfl) _ _ q146 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q148) (Tropic.Mag.twoMark q6 q38)
   have q244 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q146 q242) _ q243
   have q245 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q145) _ q244
   have q246 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 15 q22 29 rfl rfl) q144 q33 _ q245 (@Tropic.checked q6 q24 _ 29 rfl rfl)
   have q254 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q7)))
   have q255 := @Iff.mp (0 < q10) (¬Tropic.Good q6 true true q10) (Tropic.Op.ltNot q6 q44 q10) q254
   have q261 := fun (q1 : ¬ask z p s + ask z p t ≤ q4) => have q57 := (fun (q55 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (ask z p s + ask z p t) q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q4)
     (@Tropic.Step.sign_cover q6 _ q55)) :); have q58 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q6 q24 36 _ 29 rfl rfl) (Classical.byContradiction q57) :); have q248 := (fun (q28 : Tropic.Cmp q6 q29 q10 q2) =>
     have q42 := (Tropic.Step.cmp_link _ _ _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q32) :); have q47 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 8 q3 29 rfl rfl) _ _
     (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) rfl (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46) :); have q48 := (Tropic.Mag.ofUnit _ _ q38 _ (Tropic.Mag.negUnit _ _ _ q47) :); have q89 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 q24 _ _ (Tropic.Mag.negUnit _ _ _ q47)) _ (Tropic.Mag.ofUnit _ _ q88 _ q87) :); have q159 := (fun (q60 : Tropic.Cmp q6 q29 q4 (Slot.t s * q20)) => have q104 := (Tropic.Mag.plus _ _ _ _ q103 _
     (@Tropic.Mag.plus q6 q24 q88 _ (@Tropic.Mag.weak q6 q24 q88 q29 q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q2 _ (Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q88)) _
     (@Tropic.Mag.weak q6 q24 q88 q29 q4 _ (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) _ _ q59 q60 (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46) (Tropic.Mag.twoMark q6 q88))) :); have q142 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q89 _ q102) _ (Tropic.Mag.plus _ _ _ _ q104 _ q141) :); have q143 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q32 q33 _ q142
     (@Tropic.checked q6 q24 _ 29 rfl rfl) :); have q157 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q143 q151) q156 :); have q158 := (Tropic.Mag.joinOut _ _ _ _ q157 (@Tropic.Mag.forceOut q6 q24 q88 q36 q9 _
     (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) q99 q33 _ (@Tropic.Mag.plus q6 q24 q88 _ (Tropic.Mag.ofUnit _ _ q88 _ q145) _ (@Tropic.Mag.plus q6 q24 q88 _
     (Tropic.Mag.marked _ _ _ _ _ q96 q97) _ q100)) (@Tropic.checked q6 q24 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 36)) q58 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q59 q159) :); have q161 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q54) _ q160 :); have q168 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.ofUnit q6 q24 _ _ (Tropic.Mag.negUnit _ _ _ q47)) _ (@Tropic.Mag.ofUnit q6 q24 _ _ q95)) _ q167 :); have q194 := (fun (q162 : Tropic.Promo q6 true q4 (ask z p s - Slot.t s * q20)) =>
     have q171 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) _ _ q169 (Tropic.Step.promo_cmp _ _ _ _ q162) (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46) q170 :); have q173 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q24 _ _ (@Tropic.Mag.strong q6 q24 _ _ q9 _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q32 q33) _ (@Tropic.Mag.weak q6 q24 _ q29 q10 _
     (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q2 _ (Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q6 _))) _ (Tropic.Mag.plus _ _ _ _ q171 _ q172) :);
     have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 q24 25 _ 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx z p hp s)) (@Tropic.Step.cmp_link q6 q29 q4 _
     (@Tropic.Step.promo_cmp q6 q4 _ _ q162) (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46)) _ (Tropic.Mag.plus _ _ _ _ q168 _ q173) (@Tropic.checked q6 q24 _ 29 rfl rfl) :); have q179 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q174 q176) q178 :); have q187 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q179 q180) q186 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q192) :) :);
     have q195 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q6 q24 25 _ 29 rfl rfl) q194 :); have q204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q24 q88 _ (Tropic.Mag.negUnit _ _ _ q47)) _
     (Tropic.Mag.ofUnit _ _ q88 _ q203) :); have q221 := (fun (q197 : Tropic.Cmp q6 q29 q4 (Slot.t t * q20)) => have q216 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q24 q88 _ q103 _ (@Tropic.Mag.plus q6 q24 q88 _
     (@Tropic.Mag.weak q6 q24 q88 q29 q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q2 _ (Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q88)) _ (@Tropic.Mag.weak q6 q24 q88 q29 q4 _
     (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) _ _ q196 q197 (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46) (Tropic.Mag.twoMark q6 q88)))) _ q215 :); have q217 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q204 _ q102) _ q216 :);
     have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q32 q33 _ q217 (@Tropic.checked q6 q24 _ 29 rfl rfl) :); have q219 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q218 q151) q156 :); have q220 := (Tropic.Mag.joinOut _ _ _ _ q219 (@Tropic.Mag.forceOut q6 q24 q88 q36 q9 _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) q19 _
     (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) q99 q33 _ (@Tropic.Mag.plus q6 q24 q88 _ (Tropic.Mag.ofUnit _ _ q88 _ q145) _ (@Tropic.Mag.plus q6 q24 q88 _ (Tropic.Mag.marked _ _ _ _ _ q96 q97) _ q100))
     (@Tropic.checked q6 q24 _ 29 rfl rfl)) :); (Tropic.Mag.finish _ _ q220 :) :); have q231 := (fun (q224 : Tropic.Good q6 true true q4) => Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46 (Tropic.Step.sign_zero _ _ q229 q224) :);
     have q233 := (fun (q49 : ¬Tropic.Promo q6 true q4 (ask z p t - Slot.t t * q20)) => have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 31))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q196 q221)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 37))) (@Tropic.Lin.ofNotPromo q6 q24 q4 _ _ _ (@Tropic.spot_intro q6 q24 37 _ 29 rfl rfl) q49) :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 25))) q195 _ q222 :); (Tropic.Lin.finish q6 q24 true q4 true (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 33)) (Tropic.Pack.spot (Nat.pow 29 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 36)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 25)) (Tropic.Pack.spot (Nat.pow 29 12)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 37)) (Tropic.Pack.spot (Nat.pow 29 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 34))))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 37)))))) (Tropic.Lin.plus _ _ _ _ _ q161 _ q223) 0 (@Tropic.checked q6 q24 _ 29 rfl rfl) q231 :) :); have q234 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q233) :); have q235 := (Tropic.Step.cmp_link _ q29 _ _ q234 (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46) :); have q236 := (Tropic.Mag.strong _ _ q38 _ _ _ (@Tropic.spot_intro q6 q24 37 _ 29 rfl rfl) _ _
     (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@ask_approx z p hp t)) q235 :); have q239 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q236) _ q238 :); have q240 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q6 q24 q38 _ (@Tropic.Mag.weak q6 q24 q38 q29 q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) _ _ q96 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q6 q38)) _
     (@Tropic.Mag.weak q6 q24 q38 q29 q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q2 _ (Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) q28 (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q6 q38))) _ (@Tropic.Mag.plus q6 q24 q38 _
     (@Tropic.Mag.weak q6 q24 q38 q29 q4 _ (Tropic.spot_intro q6 q24 9 q4 29 rfl rfl) _ _ (@Tropic.spot_intro q6 q24 37 _ 29 rfl rfl) q234 (Tropic.Step.prod_nz q6 q2 q3 q4 rfl q42 q46) (Tropic.Mag.twoMark q6 q38)) _
     (@Tropic.Mag.plus q6 q24 q38 _ (@Tropic.Mag.weak q6 q24 q38 q29 q21 _ (Tropic.spot_intro q6 q24 13 q21 29 rfl rfl) q3 _ (Tropic.spot_intro q6 q24 8 q3 29 rfl rfl) (Classical.byContradiction q124) q94 (Tropic.Mag.twoMark q6 q38)) _
     (@Tropic.Mag.weak q6 q24 q38 q29 q18 _ (Tropic.spot_intro q6 q24 7 q18 29 rfl rfl) q19 _ (Tropic.spot_intro q6 q24 6 q19 29 rfl rfl) (Classical.byContradiction q136) q139 (Tropic.Mag.twoMark q6 q38)))) :);
     have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) _ _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q32 q33 _ (Tropic.Mag.plus _ _ _ _ q239 _ q240) (@Tropic.checked q6 q24 _ 29 rfl rfl) :);
     have q247 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q41 q241) q246 :); (Tropic.Mag.finish _ _ q247 :) :); have q249 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q24 4 q2 29 rfl rfl) q248 :);
     have q250 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q249 4 :); have q257 := (fun (q14 : ¬Tropic.Promo q6 false q10 q12) => have q251 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q6 q24 0 q12 29 rfl rfl) q14 :); have q252 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q251 4 :); have q253 := (Tropic.Lin.plus _ _ _ _ _ q27 _ (Tropic.Lin.plus _ _ _ _ _ q250 _ q252) :);
     (Tropic.Lin.finish q6 q24 true q10 true (Tropic.Pack.spot (Nat.pow 29 2)) (@Tropic.spot_intro q6 _ 2 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 4)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 4))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 0)) 4))) q253 0
     (@Tropic.checked q6 q24 _ 29 rfl rfl) q255 :) :); have q258 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q257) :); have q259 := (Tropic.Step.cmp_link _ q29 _ _ q258 (Tropic.Step.cmp_z _ _ _ _ q32) :);
     have q260 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) q13 q259 _ (@Tropic.Mag.plus q6 q24 q8 _ (@Tropic.Mag.strong q6 q24 q8 _ q9 _
     (Tropic.spot_intro q6 q24 1 q9 29 rfl rfl) q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q32 q33) _ (@Tropic.Mag.weak q6 q24 q8 q29 q10 _ (Tropic.spot_intro q6 q24 2 q10 29 rfl rfl) q12 _
     (Tropic.spot_intro q6 q24 0 q12 29 rfl rfl) q258 (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q6 q8))) (@Tropic.checked q6 q24 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q260 :)
   exact Classical.byContradiction q261)

lemma stroke_free :
    z.stroke 1 ◃ z.freejoint (p := p) s t ≤ z.joint s t := by
  refine ((z.stroke 1).mono h.split.polaris_onto).trans ?_
  rw [Wind.sup,← Wind.send_blow]
  refine sup_le (z.gust_le ..) ?_
  rw [Rod.send_iff,← Rod.pull_iff,h.split.pull_polaris]
  exact h.stroke_slits.1

lemma stroke_roof :
    z.stroke 2 ◃ z.freejoint (p := p) s t ≤ z.stroke 2 ◃ z.joint s t ⊔ z.earth :=
  (z.stroke_anti (show 1 ≤ 2 by norm_num) _).trans
    (h.stroke_free.trans (h.split.joint_roof _))
end Pairing

end Params
end OAI.NumberTheory.RankCircuits.Square
