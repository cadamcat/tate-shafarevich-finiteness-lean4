-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Dense.Dial
public import OAI.NumberTheory.RankCircuits.Rectangle.Vertical

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth HX Obj Dense
set_option synthInstance.maxSize 4096


namespace Params

lemma Live.offstage {z : Params} {s} (hs : z.Live s) : z.Extra s := by
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
   let q4 := Tropic.Step.two q3
   let q5 := Tropic.Step.one q3
   have q6 := @Iff.mp _ (¬Tropic.Cmp q3 q4 (Scale.v z.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q7 := Tropic.Step.cmp_link q3 (Scale.v z.sharp) (Scale.v z.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
   let q8 := slotCap z
   let q9 := loft z
   let q10 := Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Scale.v (bigger z)) q8) (floorWide z)) (Scale.v (basic z))) (ledge z)) q9
   let q11 := z.bar ^ 2
   let q12 := Tropic.Op.sub q3 (Slot.t s) q9
   let q13 := Tropic.Op.sub q3 q9 q5
   let q14 : (Tropic.Basis q3) := { base := 15, env := Tropic.fork q3 10 (Tropic.fork q3 4 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => q5) fun h => z.bar) (Tropic.fork q3 2 (fun h => q11) (Tropic.fork q3 3 (fun h =>
                                      Tropic.Step.cost q3 q8) fun h => q8))) (Tropic.fork q3 7 (Tropic.fork q3 5 (fun h => floorWide z) (Tropic.fork q3 6 (fun h => Tropic.Step.cost q3 (floorWide z)) fun h => Scale.v (basic z)))
                                      (Tropic.fork q3 8 (fun h => Tropic.Step.cost q3 (Scale.v (basic z))) (Tropic.fork q3 9 (fun h => ledge z) fun h => Tropic.Step.cost q3 (ledge z))))) (Tropic.fork q3 15 (Tropic.fork q3 12
     (Tropic.fork q3 11 (fun h => q9) fun h => Tropic.Step.cost q3 q9) (Tropic.fork q3 13 (fun h => Scale.v (bigger z)) (Tropic.fork q3 14 (fun h => Tropic.Step.cost q3 (Scale.v (bigger z))) fun h => Tropic.Op.sub q3 (Slot.a s)⁻¹ q11)))
     (Tropic.fork q3 18 (Tropic.fork q3 16 (fun h => (Slot.a s)⁻¹) (Tropic.fork q3 17 (fun h => Tropic.Op.sub q3 (Slot.a s)⁻¹ q8) fun h => q12)) (Tropic.fork q3 19 (fun h => Slot.t s) (Tropic.fork q3 20 (fun h => Tropic.Op.sub q3
     (Slot.t s) q8) fun h => q13)))) }
   have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl)
   have q16 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) 2
   have q17 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (d z)) z.bar q5) (@Iff.refl _) (@And.right _ _ (@gaps_d z))
   have q18 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q3 q14 1 z.bar 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 2 q11 15 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q17)
   have q19 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q18)
   have q20 := Tropic.spot_intro q3 q14 3 (Tropic.Step.cost q3 q8) 15 rfl rfl
   have q21 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q3 q10 _ _ (@Tropic.Mag.leftMark q3 q10 _ q9 (@Tropic.Mag.rootMark q3 q10)))
   have q22 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
   have q23 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.marked _ _ _ _ _ q20 q22)
   have q24 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) q8 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q25 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q3 q8) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q3 q10)
   have q26 := Tropic.Mag.strong _ _ q10 _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 1 z.bar 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger z))) q7
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 15 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q3 q14 2 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 16 _ 15 rfl rfl)
     (@Tropic.Op.subRow q3 _ q11))) _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 17 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 16 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ q8))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q3 q14 _ _ (@Tropic.spot_intro q3 q14 20 _ 15 rfl rfl) q8 _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 19 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ q8)) _
     (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 q13 _ (Tropic.spot_intro q3 q14 21 q13 15 rfl rfl) q5 _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) q9 _ (@Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) (@Tropic.Op.subRow q3 q9 q5)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q14 _ (@Tropic.Lin.radd q3 q14 q12 _ (@Tropic.spot_intro q3 q14 18 q12 15 rfl rfl) q9 _ (@Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) _ _
     (@Tropic.spot_intro q3 q14 19 _ 15 rfl rfl) (@Tropic.Op.subRow q3 _ q9))) _ q31
   have q35 := fun (q33 : ¬Tropic.Good q3 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q33)
   have q36 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) (Classical.byContradiction q35)
   have q37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q32) (Tropic.Pack.spot (Nat.pow 15 0)) q36
   have q40 := And.right (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
   have q41 := @Iff.mp _ (¬Tropic.Cmp q3 (ledge z) q9 q5) (@Iff.refl _) q40
   have q42 := Tropic.Mag.rootMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (ledge z) q8) (floorWide z)) (Scale.v (basic z)))
   have q43 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42)
   have q44 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q43)
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ q15) _ q44
   have q49 := fun (q47 : Tropic.Cmp q3 q4 q9 q5) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q3 q14 _ _ q5 _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) q9 _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) q41 q7 _
     (@Tropic.Mag.weak q3 q14 _ q4 q9 _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) q5 _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) q47 (@Tropic.Step.cmp_z q3 _ q9 q5 q41) (@Tropic.Mag.twoMark q3 _)) (@Tropic.checked q3 q14 _ 15 rfl rfl))
   have q50 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) q49
   have q55 := fun (q46 : ¬Tropic.Cmp q3 q4 q9 q13) => have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q3 q14 21 q13 15 rfl rfl) q46 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 0))) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q3 q14 _ q9 _ (@Tropic.Lin.radd q3 q14 q13 _
     (Tropic.spot_intro q3 q14 21 q13 15 rfl rfl) q5 _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) q9 _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) (@Tropic.Op.subRow q3 q9 q5))) _ q52 :);
     (Tropic.Lin.finish q3 q14 false q9 true (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 21)) (Tropic.Pack.spot
        (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 21))))) q53 0
        (@Tropic.checked q3 q14 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q41) :)
   have q56 := Tropic.Mag.twoMark q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (Tropic.Mag.join q3 (ledge z) q8) (floorWide z)) (Scale.v (basic z)))
   have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 21 q13 15 rfl rfl) (Classical.byContradiction q55) (Tropic.Step.cmp_z _ _ _ _ q41) q56
   have q61 := fun (q58 : Tropic.Good q3 false false q13) => have q59 := (@Iff.mpr _ (Tropic.Good q3 true true q13) (Tropic.Op.leSub q3 q9 q5) (Tropic.Step.of_zero _ _ true q58) :);
     (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q3 q5 q9) (And.left (loft_gaps z)) q59 :)
   have q65 := Tropic.spot_intro q3 q14 5 (floorWide z) 15 rfl rfl
   have q66 := @Iff.mp _ (¬Tropic.Cmp q3 q8 (floorWide z) q5) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap z)))
   have q67 := Tropic.spot_intro q3 q14 6 (Tropic.Step.cost q3 (floorWide z)) 15 rfl rfl
   have q68 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) (floorWide z) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide z)))
   have q69 := Tropic.Mag.weak _ _ _ q4 _ _ q65 _ _ q67 (Tropic.Step.cost_lb q3 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q68) q56
   have q70 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q14 _ _ _ (@Tropic.spot_intro q3 q14 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q42))) _ q69
   have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ q15) _ q70
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ q65 q66 q7 _ q71 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q73 := Tropic.spot_intro q3 q14 7 (Scale.v (basic z)) 15 rfl rfl
   have q74 := @Iff.mp _ (¬Tropic.Cmp q3 (floorWide z) (Scale.v (basic z)) q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@ledge_gaps z)))
   have q75 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v z.u) (Scale.v (basic z)) q5) (@Iff.refl _) (@And.left _ _ (@gaps_basic z))
   have q76 := Tropic.Mag.weak _ _ _ q4 _ _ q73 _ _ (@Tropic.spot_intro q3 q14 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q3 (Scale.v (basic z))) (Tropic.Step.cmp_z _ _ _ _ q75) q56
   have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q3 q14 _ _ _ (@Tropic.spot_intro q3 q14 8 _ 15 rfl rfl) (@Tropic.Mag.rightMark q3 _ _ _ q42)) _ q76
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ q15) _ q77
   have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ q73 q74 q7 _ q78 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q81 := And.left (@And.right _ _ (@And.right _ _ (@ledge_gaps z)))
   have q82 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (basic z)) (ledge z) q5) (@Iff.refl _) q81
   have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q3 q14 _ _ q15) _ (@Tropic.Mag.plus q3 q14 _ _ (@Tropic.Mag.marked q3 q14 _ _ _ (@Tropic.spot_intro q3 q14 10 _ 15 rfl rfl) (@Tropic.Mag.leftMark q3 _ _ q8 q43)) _
     (@Tropic.Mag.weak q3 q14 _ q4 _ _ (Tropic.spot_intro q3 q14 9 (ledge z) 15 rfl rfl) _ _ (@Tropic.spot_intro q3 q14 10 _ 15 rfl rfl) (@Tropic.Step.cost_lb q3 _) (@Tropic.Step.cmp_z q3 _ _ q5 q82) q56))
   have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 9 (ledge z) 15 rfl rfl) q82 q7 _ q83 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q86 := fun (q39 : Tropic.Promo q3 true q13 q8) => have q62 := (Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q14 21 q13 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q39) q61 q56 :);
     have q63 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q3 q14 _ q4 q8 _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) _ _ q20 (Tropic.Step.cost_lb q3 q8) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.twoMark q3 _)) _
     (Tropic.Mag.plus _ _ _ _ q57 _ q62) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) q41 q7 _ (Tropic.Mag.plus _ _ _ _ q45 _ q63)
     (@Tropic.checked q3 q14 _ 15 rfl rfl) :); have q80 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q72) q79 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q84) :)
   have q87 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) q86
   have q88 := Tropic.spot_intro q3 q14 20 (Tropic.Op.sub q3 (Slot.t s) q8) 15 rfl rfl
   have q89 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.t s) q8)) (Tropic.Op.leSub q3 (Slot.t s) q8) (And.right (@And.right _ _ hs))
   have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q88 q89)
   have q94 := fun (q92 : Tropic.Good q3 true true q13) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q3 q5 q9) (And.left (loft_gaps z)) (@Iff.mpr _ _ (Tropic.Op.leSub q3 q9 q5) q92)
   have q96 := fun (q30 : Tropic.Good q3 true false q12) => have q38 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q3 q14 18 q12 15 rfl rfl) q30 :); have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 15 18)) q38 _ q90 :); (Tropic.Lin.finish q3 q14 true q13 true (Tropic.Pack.spot (Nat.pow 15 21)) (Tropic.spot_intro q3 q14 21 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 20)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 19)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 21)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))))) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 15 18)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 20)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q91) 0
                                       (@Tropic.checked q3 q14 _ 15 rfl rfl) q94 :)
   have q97 := @Iff.mpr _ (Tropic.Good q3 true true q12) (Tropic.Op.leSub q3 (Slot.t s) q9) (Tropic.Step.sign_cover _ _ q96)
   have q103 := Tropic.spot_intro q3 q14 17 (Tropic.Op.sub q3 (Slot.a s)⁻¹ q8) 15 rfl rfl
   have q104 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Slot.a s)⁻¹ q8)) (Tropic.Op.leSub q3 ((Slot.a s)⁻¹) q8) (And.left (@And.right _ _ hs))
   have q108 := fun (q106 : Tropic.Good q3 true true q11) => Tropic.Step.cmp_z _ _ _ _ q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q11 1 rfl) (@Tropic.Step.sign_zero q3 q11 (@Tropic.Step.pow_even q3 _ q11 1 rfl) q106))
   have q114 := fun (q112 : Tropic.Good q3 false false q11) => Tropic.Step.cmp_z _ _ _ _ q17 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q11 1 rfl) q112)
   have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) _ (@Tropic.Mag.plus q3 q14 q10 _ (@Tropic.Mag.marked q3 q14 q10 _ _ q67 (@Tropic.Mag.rightMark q3 q10 _ _ q21)) _ (@Tropic.Mag.weak q3 q14 q10 q4 _ _ q65 _ _ q67
     (Tropic.Step.cost_lb q3 (floorWide z)) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q3 q10)))
   have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ q65 q66 q7 _ q119 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q121 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q3 q10 _ _ (@Tropic.Mag.leftMark q3 q10 _ q9 (@Tropic.Mag.rootMark q3 q10)))
   have q122 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q14 8 _ 15 rfl rfl) q121
   have q123 := Tropic.Mag.plus _ _ _ _ q122 _ (@Tropic.Mag.weak q3 q14 q10 q4 _ _ q73 _ _ (@Tropic.spot_intro q3 q14 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q3 (Scale.v (basic z))) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q3 q10))
   have q124 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) _ q123
   have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ q73 q74 q7 _ q124 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q127 := Tropic.spot_intro q3 q14 10 (Tropic.Step.cost q3 (ledge z)) 15 rfl rfl
   have q128 := Tropic.Mag.marked _ _ _ _ _ q127 (@Tropic.Mag.rightMark q3 q10 _ _ (@Tropic.Mag.leftMark q3 q10 _ q9 (@Tropic.Mag.rootMark q3 q10)))
   have q129 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q14 9 (ledge z) 15 rfl rfl) _ _ q127 (Tropic.Step.cost_lb q3 (ledge z)) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q3 q10)
   have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) _ (Tropic.Mag.plus _ _ _ _ q128 _ q129)
   have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 9 (ledge z) 15 rfl rfl) q82 q7 _ q130 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q132 := Tropic.spot_intro q3 q14 12 (Tropic.Step.cost q3 q9) 15 rfl rfl
   have q133 := Tropic.Mag.marked _ _ _ _ _ q132 (@Tropic.Mag.rightMark q3 q10 _ q9 (@Tropic.Mag.rootMark q3 q10))
   have q134 := Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) _ _ q132 (Tropic.Step.cost_lb q3 q9) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q3 q10)
   have q135 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) _ (Tropic.Mag.plus _ _ _ _ q133 _ q134)
   have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 11 q9 15 rfl rfl) q41 q7 _ q135 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q138 := Tropic.spot_intro q3 q14 13 (Scale.v (bigger z)) 15 rfl rfl
   have q139 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q21)
   have q140 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q3 q14 14 _ 15 rfl rfl) q139
   have q141 := @Iff.mp _ (¬Tropic.Cmp q3 (Scale.v (basic z)) (Scale.v (bigger z)) q5) (@Iff.refl _) (@And.left _ _ (@gaps_bigger z))
   have q142 := Tropic.Mag.weak _ _ _ q4 _ _ q138 _ _ (@Tropic.spot_intro q3 q14 14 _ 15 rfl rfl) (Tropic.Step.cost_lb q3 (Scale.v (bigger z))) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q3 q10)
   have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q10 _ q15) _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q14 0 q5 15 rfl rfl) _ _ q138 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ (loft_gaps z)))) q7 _ q143 (@Tropic.checked q3 q14 _ 15 rfl rfl)
   have q146 := fun (q1 : ¬Extra z s) => have q99 := (fun (q29 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Slot.a s)⁻¹ q11)) => have q98 := (And.intro q97 (@And.intro _ _ (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ q11)
     (@Tropic.Step.sign_cover q3 _ q29)) (@And.left _ _ hs)) :); (q1 q98 :) :); have q100 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q3 q14 15 _ 15 rfl rfl) (Classical.byContradiction q99) :);
     have q101 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q28) (Tropic.Pack.spot (Nat.pow 15 15)) q100 :); have q110 := (fun (q27 : ¬Tropic.Promo q3 true q11 q8) => have q102 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) q27 :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q102 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))
     (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q103 q104) :); (Tropic.Lin.finish q3 q14 true q11 true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q3 q14 2 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q105) 0 (@Tropic.checked q3 q14 _ 15 rfl rfl) q108 :) :); have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q110) :);
     have q115 := (Tropic.Mag.weak _ _ _ q4 _ _ (Tropic.spot_intro q3 q14 2 q11 15 rfl rfl) _ _ (Tropic.spot_intro q3 q14 4 q8 15 rfl rfl) q111 q114 (Tropic.Mag.twoMark q3 q10) :); have q116 := (Tropic.Mag.plus _ _ _ _ q25 _
     (Tropic.Mag.plus _ _ _ _ q26 _ q115) :); have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q16 _ q23) _ q116 :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_bigger z))) q7 _ q117 (@Tropic.checked q3 q14 _ 15 rfl rfl) :); have q126 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q118 q120) q125 :); have q137 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q126 q131) q136 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q137 q144) :)
   exact Classical.byContradiction q146)

lemma Extra.ports {z : Params} {s} (hs : z.Extra s) : s.mu+1 ≤ z.ports := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (Params.ports z)
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Scale.v (basic z)
   let q6 := Tropic.Step.one q4
   have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (loft z) q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@loft_gaps z)))
   let q8 := Tropic.Step.two q4
   have q9 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Scale.v z.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q10 := Tropic.Step.cmp_link q4 (Scale.v z.sharp) (Scale.v z.G) q6 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   let q11 := loft z ^ 2
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := Tropic.Op.sub q4 q2 (q11 + 1 + 2)
   let q14 := HB.ell (Slot.I s)
   let q15 := Tropic.Op.sub q4 (Slot.t s) (loft z)
   let q16 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
   let q17 := Tropic.Op.sub q4 (Scale.v ⊥) q16
   let q18 := Tropic.Op.sub q4 (q11 + 2) q2
   let q19 : (Tropic.Basis q4) := { base := 33, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q6) fun h => loft z) (Tropic.fork q4 2 (fun h => q11) (Tropic.fork q4 3 (fun h => q13) fun h =>
                                      Slot.t s * Slot.ell s))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Slot.mu s + 1) fun h => Tropic.Op.sub q4 (Slot.mu s + 1) q2) (Tropic.fork q4 7 (fun h => q2) (Tropic.fork q4 8 (fun h => 2)
                                      fun h => q11 + 1)))) (Tropic.fork q4 14 (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q11 + 1 + 2) fun h => Tropic.Op.sub q4 q6 q14) (Tropic.fork q4 12 (fun h => q14) (Tropic.fork q4 13 (fun h => q15)
     fun h => Slot.t s))) (Tropic.fork q4 17 (Tropic.fork q4 15 (fun h => q16) (Tropic.fork q4 16 (fun h => Tropic.Op.sub q4 (Scale.v ⊥) 2) fun h => Scale.v ⊥)) (Tropic.fork q4 18 (fun h => q17) (Tropic.fork q4 19 (fun h => q11 + 2)
     fun h => q18)))) }
   have q20 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q19 1 (loft z) 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) _ (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11) (Tropic.Step.cmp_z _ _ _ _ q7)
   have q21 := Tropic.Mag.ofUnit _ _ q5 _ (Tropic.Mag.negUnit _ _ _ q20)
   have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q5 _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 33 rfl rfl))) _ q21
   have q23 := Tropic.Mag.strong _ _ q5 _ _ _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 (loft z) 33 rfl rfl) q7 q10
   have q25 := Tropic.spot_intro q4 q19 4 (Slot.t s * Slot.ell s) 33 rfl rfl
   have q26 := Tropic.spot_intro q4 q19 5 (Slot.mu s + 1) 33 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) _ _ q26 rfl
   have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q19 8 2 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) _ _ (Tropic.Op.castRow q4 2)
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 6 _ 33 rfl rfl) q2 _ (@Tropic.spot_intro q4 q19 7 q2 33 rfl rfl) _ _ q26 (@Tropic.Op.subRow q4 _ q2))) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q11 _ (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) q6 _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 9 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 9 _ 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 2 33 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 10 _ 33 rfl rfl) rfl))
   have q31 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 11 _ 33 rfl rfl) q14 _ (@Tropic.spot_intro q4 q19 12 q14 33 rfl rfl) q6 _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl)
     (@Tropic.Op.subRow q4 q6 q14))) 2
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q13 _ (Tropic.spot_intro q4 q19 3 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 10 _ 33 rfl rfl) q2 _ (@Tropic.spot_intro q4 q19 7 q2 33 rfl rfl)
     (@Tropic.Op.subRow q4 q2 _))) _ q31
   have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32)
   let q35 := Tropic.Step.zero q4
   have q37 := fun (q34 : ¬Tropic.Good q4 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q35 q14) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q34)
   have q38 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q19 12 q14 33 rfl rfl) (Classical.byContradiction q37)
   have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 12)) q38 2
   have q41 := Tropic.spot_intro q4 q19 14 (Slot.t s) 33 rfl rfl
   have q44 := fun (q42 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q35 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4 (Slot.t s) true q42)
   have q47 := fun (q45 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q35 q14) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q14 true q45)
   have q48 := Tropic.Step.prod_nz q4 (Slot.t s) q14 (Slot.t s * Slot.ell s) rfl q44 q47
   have q49 := Tropic.Mag.ofMul _ _ _ _ q41 _ _ (Tropic.spot_intro q4 q19 12 q14 33 rfl rfl) _ _ q25 rfl q48
   have q51 := Tropic.spot_intro q4 q19 17 (Scale.v ⊥) 33 rfl rfl
   have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q19 18 q17 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 15 q16 33 rfl rfl) _ _ q51 (Tropic.Op.subRow q4 (Scale.v ⊥) q16)
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 16 _ 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 2 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 17 _ 33 rfl rfl)
     (@Tropic.Op.subRow q4 _ _))) _ q52
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q19 _ q28 _ q31) _ q53
   have q57 := fun (q55 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q6 q14)) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q4 q14 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q6 q14) (@Tropic.Step.sign_cover q4 _ q55))
   have q58 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q19 11 _ 33 rfl rfl) (Classical.byContradiction q57)
   have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) q58 2
   have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q54) _ q59
   have q61 := Tropic.spot_intro q4 q19 16 (Tropic.Op.sub q4 (Scale.v ⊥) 2) 33 rfl rfl
   have q62 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) Scale.v_bot)
   have q64 := @Iff.mp _ (Tropic.Good q4 false false q17) (Tropic.Op.eqSub q4 (Scale.v ⊥) q16) rfl
   have q65 := Tropic.Lin.ofGood q4 q19 true q14 true q17 (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.spot_intro q4 q19 18 q17 33 rfl rfl) (Tropic.Step.of_zero _ _ true q64)
   have q69 := fun (q50 : ¬Tropic.Promo q4 true q14 q16) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 15 q16 33 rfl rfl) q50 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 15))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 18))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q61 q62) _ q66 :);
     (Tropic.Lin.finish q4 q19 true q14 true (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.spot_intro q4 q19 12 q14 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11))
        (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot
        (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 18)) (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 33 17)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 11)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 15))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 18)))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q67) 1 (@Tropic.checked q4 q19 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q35 q14) (HB.ell_pos (Slot.I s))) :)
   have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
   have q71 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q19 15 q16 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q8 _ _ q70 q47)
     (Tropic.Mag.twoMark q4 q5)
   have q72 := Tropic.Mag.ofUnit _ _ q5 _ q49
   have q73 := Tropic.Mag.plus _ _ _ _ q21 _ q71
   have q74 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q4 q19 12 q14 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 15 q16 33 rfl rfl) q70 q47 (Tropic.Mag.twoMark q4 q5)
   have q77 := fun (q75 : Tropic.Good q4 false false q11) => Tropic.Step.cmp_z _ _ _ _ q7 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q11 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)) q75)
   have q81 := @Iff.mp _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 (Slot.t s) (loft z)) (@And.left _ _ hs)
   have q82 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q4 q19 13 q15 33 rfl rfl) q81
   have q86 := fun (q79 : ¬Tropic.Promo q4 true (Slot.t s) (loft z)) => have q80 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q19 1 (loft z) 33 rfl rfl) q79 :); have q83 := (Tropic.Lin.plus q4 q19 true (Slot.t s)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q19 _ _ _ (@Tropic.Lin.radd q4 q19 q15 _
     (@Tropic.spot_intro q4 q19 13 q15 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 (loft z) 33 rfl rfl) _ _ q41 (@Tropic.Op.subRow q4 _ _))) _ q83 :);
     (Tropic.Lin.finish q4 q19 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 14)) q41 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))) q84 0 (@Tropic.checked q4 q19 _ 33 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q4 q35 (Slot.t s)) (Slot.t_pos s)) :)
   have q87 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q86)
   have q88 := Tropic.Mag.weak _ _ _ q8 _ _ q41 _ _ (Tropic.spot_intro q4 q19 1 (loft z) 33 rfl rfl) q87 q44 (Tropic.Mag.twoMark q4 q5)
   have q92 := fun (q40 : Tropic.Cmp q4 q8 q11 (Slot.t s * Slot.ell s)) => have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) _ _ q25 q40 q77 (Tropic.Mag.twoMark q4 q5) :);
     have q89 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.plus _ _ _ _ q78 _ q88) :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q72 _ q73) _ q89 :); have q91 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 1 (loft z) 33 rfl rfl) q7 q10 _ q90 (@Tropic.checked q4 q19 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q91 :)
   have q93 := Tropic.Lin.plus _ _ _ _ _ q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q25 q92)
   have q94 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q33) _ q93
   have q100 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 11)) (@Tropic.Lin.ofGood q4 q19 _ q11 _ _ _ (@Tropic.spot_intro q4 q19 11 _ 33 rfl rfl) (Classical.byContradiction q57)) 2
   have q105 := fun (q103 : Tropic.Good q4 true true q11) => Tropic.Step.cmp_z _ _ _ _ q7 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q4 _ q11 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)) (@Tropic.Step.sign_zero q4 q11
     (@Tropic.Step.pow_even q4 _ q11 1 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)) q103))
   have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q19 _ (@Tropic.Lin.radd q4 q19 q11 _ (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 2 33 rfl rfl) _ _
     (@Tropic.spot_intro q4 q19 19 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd q4 q19 q18 _ (@Tropic.spot_intro q4 q19 20 q18 33 rfl rfl) q2 _ (@Tropic.spot_intro q4 q19 7 q2 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 19 _ 33 rfl rfl)
     (@Tropic.Op.subRow q4 _ q2))
   have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q19 q11 _ (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) q6 _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 9 _ 33 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q4 q19 _ (@Tropic.Lin.radd q4 q19 _ _ (@Tropic.spot_intro q4 q19 9 _ 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 8 2 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 10 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q4 q19 q13 _
     (Tropic.spot_intro q4 q19 3 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q4 q19 10 _ 33 rfl rfl) q2 _ (@Tropic.spot_intro q4 q19 7 q2 33 rfl rfl) (@Tropic.Op.subRow q4 q2 _)))
   have q112 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q110 _ q111)
   have q114 := @Iff.mp _ (Tropic.Good q4 true true q18) (@Tropic.Op.leSub q4 _ q2) (@And.left _ _ (@ports_bounds z))
   have q115 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q19 20 q18 33 rfl rfl) q114
   have q127 := fun (q1 : ¬Slot.mu s + 1 ≤ q2) => have q97 := (fun (q95 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.mu s + 1) q2)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) (@Tropic.Step.sign_cover q4 _ q95)) :);
     have q98 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q4 q19 6 _ 33 rfl rfl) (Classical.byContradiction q97) :); have q107 := (fun (q24 : ¬Tropic.Cmp q4 q8 q11 q13) => have q99 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q4 q19 3 q13 33 rfl rfl) q24 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 3)) q99 _ q100 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 6)) q98 _ q101 :);
     (Tropic.Lin.finish q4 q19 true q11 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
     (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 33 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 12)) 2) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 33 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 11)) 2))))
     (Tropic.Lin.plus _ _ _ _ _ q94 _ q102) 0 (@Tropic.checked q4 q19 _ 33 rfl rfl) q105 :) :); have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q19 2 q11 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 3 q13 33 rfl rfl)
     (Classical.byContradiction q107) q77 (Tropic.Mag.twoMark q4 q5) :); have q120 := (fun (q117 : Tropic.Good q4 true false q13) => have q118 := (Tropic.Step.sign_zero _ _ q117 (@Iff.mp _ _ (@Tropic.Op.leSub q4 q2 _) (@And.right _ _
     (@ports_bounds z))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) q77 q118 :) :); have q122 := (fun (q109 : ¬Tropic.Cmp q4 q8 q13 q6) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) q109 :); have q116 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20))) q115 :);
     (Tropic.Lin.finish q4 q19 true q13 false (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.spot_intro q4 q19 3 q13 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 20)) (Tropic.Pack.spot (Nat.pow 33 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 20)))))
     (Tropic.Lin.plus _ _ _ _ _ q112 _ q116) 0 (@Tropic.checked q4 q19 _ 33 rfl rfl) q120 :) :); have q123 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q107) q77 :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q19 3 q13 33 rfl rfl) _ _ (Tropic.spot_intro q4 q19 0 q6 33 rfl rfl) (Classical.byContradiction q122) q123 (Tropic.Mag.twoMark q4 q5) :); have q125 := (Tropic.Mag.plus _ _ _ _ q23 _
     (Tropic.Mag.plus _ _ _ _ q108 _ q124) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) q7 q10 _ (Tropic.Mag.plus _ _ _ _ q22 _ q125)
     (@Tropic.checked q4 q19 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q126 :)
   exact Classical.byContradiction q127)

end Params

variable {z : Plates true} {s t : Slot} {x y : ℝˢ} {m : Marquee z} {U : (z.V 1).Sub}

namespace Marquee
include m in
lemma matinee (hs : z.Extra s) : z.Width s.mu := by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := z.toParams
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     let q6 := Scale.v (Params.d q2)
                                                     let q7 := Slot.t s * Slot.ell s
                                                     let q8 := Tropic.Step.one q5
                                                     let q10 := Tropic.Step.zero q5
                                                     have q12 := fun (q9 : ¬Tropic.Good q5 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q10 (Slot.t s)) (Slot.t_pos s)
                                                       (Tropic.Step.sign_cover _ _ q9)
                                                     let q14 := HB.ell (Slot.I s)
                                                     have q16 := fun (q13 : ¬Tropic.Good q5 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q10 q14) (HB.ell_pos (Slot.I s))
                                                       (Tropic.Step.sign_cover _ _ q13)
                                                     have q17 := Tropic.Step.prod_sign q5 (Slot.t s) q14 q7 rfl false false (Classical.byContradiction q12) (Classical.byContradiction q16)
                                                     let q20 := Tropic.Step.two q5
                                                     let q21 := q2.toSettings
                                                     let q22 := Scale.v q21.G
                                                     have q23 := @Iff.mp _ (¬Tropic.Cmp q5 q20 q22 q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                     have q24 := Tropic.Step.cmp_link q5 (Scale.v q21.sharp) q22 q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                     let q26 : (Hy ℝ) := hnatCast (Params.ports q2)
                                                     let q27 := Tropic.Op.sub q5 (Slot.mu s + 1) q26
                                                     let q28 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => q7) (Tropic.fork q5 2 (fun h => q26) (Tropic.fork q5 3 (fun h =>
                                                       Slot.mu s + 1) fun h => q27)) }
                                                     have q29 := Tropic.spot_intro q5 q28 3 (Slot.mu s + 1) 11 rfl rfl
                                                     have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q28 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q28 0 q8 11 rfl rfl) _ _ q29 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.mu s + 1))
                                                     have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q28 4 q27 11 rfl rfl) _ _ (Tropic.spot_intro q5 q28 2 q26 11 rfl rfl) _ _ q29 (Tropic.Op.subRow q5 (Slot.mu s + 1) q26)
                                                     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ q31
                                                     have q35 := fun (q33 : ¬Tropic.Good q5 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q33)
                                                     have q36 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q28 0 q8 11 rfl rfl) (Classical.byContradiction q35)
                                                     have q37 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q32) (Tropic.Pack.spot (Nat.pow 11 0)) q36
                                                     have q39 := @Iff.mp _ (Tropic.Good q5 true true q27) (Tropic.Op.leSub q5 (Slot.mu s + 1) q26) (Params.Extra.ports hs)
                                                     have q40 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q28 4 q27 11 rfl rfl) q39
                                                     have q45 := fun (q43 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q10 (Slot.t s)) (Slot.t_pos s)
                                                       (Tropic.Step.of_zero q5 (Slot.t s) true q43)
                                                     have q48 := fun (q46 : Tropic.Good q5 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q5 true true q14) (Tropic.Op.ltNot q5 q10 q14) (HB.ell_pos (Slot.I s))
                                                       (Tropic.Step.of_zero q5 q14 true q46)
                                                     have q50 := fun (q42 : Tropic.Good q5 true true q7) => Tropic.Step.prod_nz q5 (Slot.t s) q14 q7 rfl q45 q48 (Tropic.Step.sign_zero _ _ q17 q42)
                                                     have q52 := fun (q25 : ¬Tropic.Cmp q5 q20 q7 q26) => have q38 := (Tropic.Lin.ofSmall q5 q28 true q7 true q26 (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.spot_intro q5 q28 2 q26 11 rfl rfl) q25 :); have q41 := (Tropic.Lin.plus q5 q28 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q38 (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 4))) q40 :); (Tropic.Lin.finish q5 q28 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q5 _ 1 q7 11 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))))
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q41) 0 (@Tropic.checked q5 q28 _ 11 rfl rfl) q50 :)
                                                     have q53 := Tropic.Step.prod_nz q5 (Slot.t s) q14 q7 rfl q45 q48
                                                     have q54 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q52) q53
                                                     have q55 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 2 q26 11 rfl rfl) _ _ (Tropic.spot_intro q5 q28 0 q8 11 rfl rfl) (And.right (@stage z m)) q54 (Tropic.Mag.rootMark q5 q6)
                                                     have q56 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q28 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q28 2 q26 11 rfl rfl) (Classical.byContradiction q52) q53
                                                       (Tropic.Mag.twoMark q5 q6)
                                                     have q58 := fun (q1 : ¬Params.Width q2 (Slot.mu s)) => have q19 := (fun (q3 : Tropic.Cmp q5 q6 q7 q8) => have q18 := (@And.intro (0 ≤ Slot.mu s) (Scale.Mod (Params.d q2)
                                                       (Slot.mu s)) q17 q3 :); (q1 q18 :) :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q19 q24 _
                                                       (Tropic.Mag.plus _ _ _ _ q55 _ q56) (@Tropic.checked q5 q28 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q57 :)
                                                     exact Classical.byContradiction q58)

include m in
lemma session (hs : z.Extra s) : z.Pass s.mu z.ports 1 :=
  (m.matinee hs).pass m.stage (by (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := z.toSettings
                                   let q3 := Scale.v q2.sharp
                                   let q4 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                   let q7 := Slot.mu s - q4
                                   let q8 := max q7 0
                                   let q9 := Tropic.Op.sub q6 q8 q7
                                   let q10 := Tropic.Step.one q6
                                   let q11 := HB.ell (Slot.I s)
                                   let q12 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4) fun h => Slot.t s * Slot.ell s)) (Tropic.fork q6 3
                                                                      (fun h => q9) (Tropic.fork q6 4 (fun h => q8) fun h => Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => Tropic.Step.zero q6)
                                     (Tropic.fork q6 7 (fun h => q10) fun h => Slot.mu s + 1)) (Tropic.fork q6 9 (fun h => Tropic.Op.sub q6 (Slot.mu s + 1) q4) (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q10 q11) fun h => q11))) }
                                   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 3 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 4 q8 25 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
                                   have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 6 _ 25 rfl rfl) q8 _ (Tropic.spot_intro q6 q12 4 q8 25 rfl rfl)
                                     (@Tropic.Op.subRow q6 q8 _))
                                   have q15 := Tropic.spot_intro q6 q12 2 (Slot.t s * Slot.ell s) 25 rfl rfl
                                   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q4 25 rfl rfl) _ _ q15 (Tropic.Op.subRow q6 (Slot.t s * Slot.ell s) q4)
                                   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 9 _ 25 rfl rfl) q4 _ (Tropic.spot_intro q6 q12 1 q4 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q12 8 _ 25 rfl rfl)
                                     (@Tropic.Op.subRow q6 _ q4)) _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 10 _ 25 rfl rfl) q11 _ (@Tropic.spot_intro q6 q12 11 q11 25 rfl rfl) q10 _
                                     (@Tropic.spot_intro q6 q12 7 q10 25 rfl rfl) (@Tropic.Op.subRow q6 q10 q11)))
                                   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q12 _ (@Tropic.Lin.radd q6 q12 _ _ q15 q10 _ (@Tropic.spot_intro q6 q12 7 q10 25 rfl rfl) _ _
                                     (@Tropic.spot_intro q6 q12 8 _ 25 rfl rfl) rfl)) _ q18
                                   have q20 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                   have q21 := Tropic.spot_intro q6 q12 6 (Tropic.Step.zero q6) 25 rfl rfl
                                   have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                   have q23 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 (Tropic.Step.of_zero _ _ false q22)
                                   have q27 := fun (q25 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.ell_pos (Slot.I s))
                                     (Tropic.Step.of_zero q6 q11 true q25)
                                   have q35 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Params.d z.toParams)) q2.bar q10) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                   have q36 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q2.bar q10 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                   have q46 := fun (q44 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q10 q11)) => @Iff.mp (q11 < 1) _ (Tropic.Op.ltNot q6 q11 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q10 q11)
                                     (@Tropic.Step.sign_cover q6 _ q44))
                                   have q47 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q6 q12 10 _ 25 rfl rfl) (Classical.byContradiction q46)
                                   have q48 := Tropic.spot_intro q6 q12 9 (Tropic.Op.sub q6 (Slot.mu s + 1) q4) 25 rfl rfl
                                   have q49 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.mu s + 1) q4)) (Tropic.Op.leSub q6 (Slot.mu s + 1) q4) (Params.Extra.ports hs)
                                   have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q48 q49) (Tropic.Pack.spot (Nat.pow 25 10)) q47
                                   have q51 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q6 q12 5 _ 25 rfl rfl) (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6))
                                   have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q51 _ q50
                                   have q55 := fun (q1 : ¬AlmostLE q3 (Slot.mu s) q4) => have q34 := (fun (q33 : ¬Tropic.Cmp q6 q3 q10 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _
                                     (Classical.byContradiction q34) q36 :); have q39 := (fun (q28 : ¬Tropic.Good q6 false false q9) => have q29 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q28 :);
                                     have q30 := (Tropic.Lin.ofGood _ _ false q8 true _ _ (@Tropic.spot_intro q6 q12 5 _ 25 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
                                     (Tropic.Lin.ofGood _ _ false q8 true _ _ q21 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q12 _ q8 _
                                     (@Tropic.Lin.radd q6 q12 _ _ (@Tropic.spot_intro q6 q12 5 _ 25 rfl rfl) _ _ q21 q8 _ (Tropic.spot_intro q6 q12 4 q8 25 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q31 :);
                                     (Tropic.Lin.finish q6 q12 false q8 true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q6 q12 4 q8 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 25 5))))) q32 0 (@Tropic.checked q6 q12 _ 25 rfl rfl) q37 :) :); have q41 := (fun (q24 : Tropic.Cmp q6 (Tropic.Step.two q6) q11 q9) => Tropic.Step.cmp_link _ _ _ _ q24 q27
                                     (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q12 3 q9 25 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                     (Nat.pow 25 6)) q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q42 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q20 _ q43) _ q52 :);
                                     (Tropic.Lin.finish q6 q12 true q11 true (Tropic.Pack.spot (Nat.pow 25 11)) (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.spot (Nat.pow 25 10))))) q53 0
                                        (@Tropic.checked q6 q12 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (HB.ell_pos (Slot.I s))) :)
                                   exact Classical.byContradiction q55))

end Marquee

namespace Plates
variable (z : Plates true)

/-- Input digit. -/
def jingle (i : z.Ports) := z.vx 1 z.ports (z.parcelNo (hval i))

/-- Column of slot-valued map (return output included in port width). -/
def voice (s : Slot) (f : z.V z.ports ⟶ₕ z.X s) (i : z.Ports) :=
  (z.vx s.mu z.ports 1).comp (f.comp (z.jingle i))

lemma legal_jingle : Legal z.jingle := by unfold jingle; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_vx z J) (legal_auto 1 J)) (legal_auto (↑(Params.ports z.toParams)) J)) (Transfer.Prog.plot_read
  ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
  ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
  (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J)
  (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
  (fixed ℕ) Transfer.Prog.empty (Params.ports z.toParams)) J) ‹Plot x›))))))) (legal_auto 1 J)))
lemma legal_voice : Legal z.voice := by unfold voice; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_2) (legal_auto
                                          (Sheets.V z.toSheets 1) J_2)) (Plot.app (Sheets.legal_V z.toSheets J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
                                          ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ =>
                                          ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
                                          (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                          (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                          (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))))))))) (legal_auto
                                          (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J_2)) (Plot.app (Plot.app (Plot.app (legal_vx z J_2) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                          (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                          (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
                                          (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band)
                                          (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                          (legal_auto Transfer.Prog.empty J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))))))))) (legal_auto
                                          (↑(Params.ports z.toParams)) J_2)) (legal_auto 1 J_2))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_2) (legal_auto (Sheets.V z.toSheets 1) J_2)) (legal_auto
  (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J_2)) (Plot.app (Sheets.legal_X z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2)))) (Plot.app (legal_jingle z J_2) ‹Plot x_2›))

end Plates

namespace Marquee

variable [Pages z]

/-- Success of all column tests implies preservation. -/
lemma listen (hs : z.Extra s) (f)
    (cue : ∀ i, m.Cue U (z.voice s f i)) :
    f.image (m.reach U z.ports) ≤ m.reach U s.mu := by
  rw [← m.parcel_image U m.stage,Plates.parcel,Hom.image_copi_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (Sheets.V z.toSheets 1) J)
    (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plates.legal_vx z J) (legal_auto 1 J)) (legal_auto (↑(Params.ports z.toParams)) J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K)
    (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (Params.ports z.toParams)) J) ‹Plot x›))))))) (legal_auto 1 J)))) (hU := by exact fun I => plot_fun fun J r x a => legal_auto U J),Hom.image_join
    (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J)) (Plot.app (Plot.app
                (Plot.app (Plates.legal_vx z J) (legal_auto 1 J)) (legal_auto (↑(Params.ports z.toParams)) J)) (Transfer.Prog.plot_read
                ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
                ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ =>
                ρ.1.1.2.K) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
                (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ =>
                ρ.1.2.K) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J)
                (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                (fixed ℕ) Transfer.Prog.empty (base z.n)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (Params.ports z.toParams)) J) ‹Plot x›))))))) (legal_auto 1 J))))) (legal_auto U J)) f]
  refine Sub.join_le (hU := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J)) (legal_auto (Sheets.X z.toSheets s) J))
                                 (legal_auto f J)) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J) (legal_auto (Sheets.V z.toSheets 1) J)) (legal_auto (Sheets.V z.toSheets ↑(Params.ports z.toParams)) J)) (Plot.app (Plot.app
    (Plot.app (Plates.legal_vx z J) (legal_auto 1 J)) (legal_auto (↑(Params.ports z.toParams)) J)) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ => ρ.1.2 • ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K)
    (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × StationField) × ℕ) (fun ρ => ρ.1.2.K) (fun ρ => ↑ρ.2)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × StationField) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) J) (Transfer.Prog.plot_read
    ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (base z.n)) J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty (Params.ports z.toParams)) J) ‹Plot x›))))))) (legal_auto 1 J))))) (legal_auto U J))) fun i => ?_
  rw [← Hom.image_comp,Hom.image_le_iff]; intro a ha
  apply (m.enter_reach U (m.session hs) _).mp
  rw [← Hom.comp_apply]; exact (cue i).play (Hom.mem_image_of_mem (z.voice ..) ha)

/-- Evaluation preserves cuts at port width. -/
def Hear (m : Marquee z) (U : (z.V 1).Sub) (s : Slot) :=
  (z.ev s z.ports).image (m.reach U z.ports) ≤ m.reach U s.mu

lemma listen_br (h : m.Full U) (hs : z.Live s) (A)
    (cue : ∀ i, m.Cue U (z.voice s ((z.br s A).comp (z.ev s z.ports)) i)) :
    (z.br s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  refine le_trans ?_ (listen hs.offstage _ cue)
  have p := m.session hs.offstage
  apply le_trans _ (Hom.image_mono _ (h.vx p))
  rw [Hom.image_comp,← Hom.image_comp (f := z.vx ..),z.ev_vx hs p,z.ev_self hs,
    z.ver_one hs]
  rw [Hom.comp_id,← Hom.image_comp,Hom.comp_id]

variable [PlusPage z]

lemma Hear.low (heard : m.Hear U s) (h : m.Full U) (hs : z.Extra s)
    (wx : z.Width x) (e : x ≤ z.ports) :
    (z.ev s x).image (m.reach U x) ≤ m.reach U s.mu := by
  have p := wx.pass m.stage (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toSettings
                                 let q3 := Scale.v q2.sharp
                                 let q4 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                 let q8 := Tropic.Step.two q7
                                 let q9 := x - q4
                                 let q10 := max q9 0
                                 let q11 := Tropic.Op.sub q7 q10 q9
                                 let q12 : (Tropic.Basis q7) := { base := 11, env := Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => q9) (Tropic.fork q7 2 (fun h => q10) (Tropic.fork q7 3 (fun h => Tropic.Op.sub q7 q10
                                   (Tropic.Step.zero q7)) fun h => Tropic.Step.zero q7)) }
                                 have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q9 11 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (Tropic.Op.subRow q7 q10 q9)
                                 have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 4 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl)
                                   (@Tropic.Op.subRow q7 q10 _))
                                 have q15 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                                 have q16 := Tropic.spot_intro q7 q12 4 (Tropic.Step.zero q7) 11 rfl rfl
                                 have q17 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                 have q18 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q16 (Tropic.Step.of_zero _ _ false q17)
                                 have q19 := Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.spot (Nat.pow 11 4)) q18
                                 have q21 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) (Tropic.Op.maxY q7 q9 (Tropic.Step.zero q7))
                                 let q28 := Tropic.Step.one q7
                                 have q30 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q2.bar q28) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                 have q31 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q2.bar q28 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q30)
                                 have q54 := fun (q1 : ¬AlmostLE q3 x q4) => have q29 := (fun (q27 : ¬Tropic.Cmp q7 q3 q28 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q29) q31 :); have q39 := (fun (q33 : ¬Tropic.Good q7 false false q11) => have q34 := (Tropic.Op.maxComp q7 q9 (Tropic.Step.zero q7) q33 :);
                                   have q35 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                   (Tropic.Lin.ofGood _ _ false q10 true _ _ q16 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _
                                   (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 11 rfl rfl) _ _ q16 q10 _ (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (@Tropic.Op.subRow q7 q10 _))) _ q36 :);
                                   (Tropic.Lin.finish q7 q12 false q10 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 11 3))))) q37 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q32 :) :); have q41 := (fun (q26 : Tropic.Cmp q7 q8 q10 q11) => Tropic.Step.cmp_link _ _ _ _ q26 q32
                                   (Classical.byContradiction q39) :); have q42 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) q41 :); have q46 := (fun (q24 : ¬Tropic.Cmp q7 q8 q10 q9) =>
                                   have q25 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q12 1 q9 11 rfl rfl) q24 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q25
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q42 :); have q44 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q12 _ q10 _ q13) _ q43 :); (Tropic.Lin.finish _ _ _ _ true _
                                   (Tropic.spot_intro q7 q12 2 q10 11 rfl rfl) _ q44 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q32 :) :); have q49 := (fun (q23 : Tropic.Good q7 true false q9) => have q47 := (Tropic.Step.sign_zero _ _ q23
                                   (@Iff.mp _ _ (@Tropic.Op.leSub q7 x q4) e) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 q47 :) :); have q51 := (fun (q5 : ¬Tropic.Cmp q7 q8 q9 q11) =>
                                   have q20 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 0 q11 11 rfl rfl) q5 :); have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q20
                                   (Tropic.Pack.spot (Nat.pow 11 3)) q21 :); (Tropic.Lin.finish q7 q12 true q9 false (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.spot (Nat.pow 11 4)))
                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q7 q12 _ 11 rfl rfl) q49 :) :);
                                   have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q46) q32 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q51) q52 (Classical.byContradiction q39) :)
                                 exact Classical.byContradiction q54))
  rw [← z.plus_ev_one hs p,Hom.image_comp]
  exact (Hom.image_mono _ (h.vx p)).trans heard

omit [PlusPage z] in
lemma Hear.shift (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s) :
    (z.ver s (z.natMat (z.cursor 1))).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  have p := z.pass_cursor zero_le_one hs.mu m.stage (by (set_option backward.isDefEq.respectTransparency false in
                                                         let q2 := z.toParams
                                                         let q3 := q2.toSettings
                                                         let q4 := Scale.v q3.sharp
                                                         let q5 := 1 + Slot.mu s
                                                         let q6 : (Hy ℝ) := hnatCast (Params.ports q2)
                                                         have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                         let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                         let q9 := Tropic.Step.one q8
                                                         let q10 := q5 - q6
                                                         let q11 := max q10 0
                                                         let q12 := Tropic.Step.zero q8
                                                         let q13 := Tropic.Op.sub q8 q11 q12
                                                         let q14 := Tropic.Op.sub q8 (Slot.mu s + 1) q6
                                                         let q15 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => Slot.t s * Slot.ell s) (Tropic.fork q8 2 (fun h => q5)
                                                                                            (Tropic.fork q8 3 (fun h => q10) fun h => q6))) (Tropic.fork q8 7 (Tropic.fork q8 5 (fun h => Tropic.Op.sub q8 q11 q10) (Tropic.fork q8 6 (fun h =>
                                                           q11) fun h => q13)) (Tropic.fork q8 8 (fun h => q12) (Tropic.fork q8 9 (fun h => Slot.mu s + 1) fun h => q14))) }
                                                         have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q6 23 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q5 23 rfl rfl)
                                                           (Tropic.Op.subRow q8 q5 q6)
                                                         have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q15 5 _ 23 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q10 23 rfl rfl) _ _ (Tropic.spot_intro q8 q15 6 q11 23 rfl rfl)
                                                           (Tropic.Op.subRow q8 q11 q10)
                                                         have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
                                                         have q19 := Tropic.spot_intro q8 q15 1 (Slot.t s * Slot.ell s) 23 rfl rfl
                                                         have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 23 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q8 q15 2 q5 23 rfl rfl) rfl
                                                         have q21 := Tropic.spot_intro q8 q15 9 (Slot.mu s + 1) 23 rfl rfl
                                                         have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 10 q14 23 rfl rfl) _ _ (Tropic.spot_intro q8 q15 4 q6 23 rfl rfl) _ _ q21 (Tropic.Op.subRow q8 (Slot.mu s + 1) q6)
                                                         have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 _ _ q19 q9 _ (Tropic.spot_intro q8 q15 0 q9 23 rfl rfl) _ _
                                                           (@Tropic.spot_intro q8 q15 9 _ 23 rfl rfl) rfl)) _ q22
                                                         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q13 _ (@Tropic.spot_intro q8 q15 7 q13 23 rfl rfl) q12 _
                                                           (@Tropic.spot_intro q8 q15 8 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q15 6 q11 23 rfl rfl) (@Tropic.Op.subRow q8 q11 q12))) _ q23
                                                         have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q18) _ q24
                                                         have q26 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12)
                                                         have q27 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q15 8 q12 23 rfl rfl) q26
                                                         have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q25) (Tropic.Pack.spot (Nat.pow 23 8)) q27
                                                         have q30 := Tropic.Lin.ofZero _ _ false q11 _ (@Tropic.Lin.rzNeg q8 q15 _ (@Tropic.Lin.radd q8 q15 q13 _ (@Tropic.spot_intro q8 q15 7 q13 23 rfl rfl) q12 _
                                                           (Tropic.spot_intro q8 q15 8 q12 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q15 6 q11 23 rfl rfl) (@Tropic.Op.subRow q8 q11 q12)))
                                                         have q31 := Tropic.Lin.ofGood _ _ false q11 false _ _ (Tropic.spot_intro q8 q15 8 q12 23 rfl rfl) rfl
                                                         let q36 := q3.bar
                                                         have q37 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d q2)) q36 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                                         have q38 := Tropic.Step.cmp_link q8 (Scale.v q3.r) q36 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q37)
                                                         have q44 := @Iff.mp _ (Tropic.Good q8 true true q14) (Tropic.Op.leSub q8 (Slot.mu s + 1) q6) (Params.Extra.ports (Params.Live.offstage hs))
                                                         have q45 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q8 q15 10 q14 23 rfl rfl) q44
                                                         have q54 := fun (q1 : ¬AlmostLE q4 q5 q6) => have q35 := (fun (q34 : ¬Tropic.Cmp q8 q4 q9 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q34) :); have q39 := (Tropic.Step.cmp_link _ _ _ _
                                                           (Classical.byContradiction q35) q38 :); have q41 := (fun (q29 : ¬Tropic.Good q8 false false (Tropic.Op.sub q8 q11 q10)) => have q32 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                                           (Tropic.spot_intro q8 q15 7 q13 23 rfl rfl) (Tropic.Op.maxComp q8 q10 q12 q29) :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q31 (Tropic.Pack.spot
                                                           (Nat.pow 23 7)) q32 :); (Tropic.Lin.finish q8 q15 false q11 false (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q8 q15 6 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q33) 0 (@Tropic.checked q8 q15 _ 23 rfl rfl) q39 :) :);
                                                           have q42 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q41) :); have q43 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q8 q15 5 _ 23 rfl rfl) q42 :);
                                                           have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q45 :); have q52 := (fun
                                                           (q47 : Tropic.Good q8 true true q13) => have q48 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxY q8 q10 q12) q47 :); have q49 := (Tropic.Lin.ofGood _ _ false q11 false _ _
                                                           (Tropic.spot_intro q8 q15 7 q13 23 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q31 (Tropic.Pack.spot (Nat.pow 23 7)) q49 :);
                                                           (Tropic.Lin.finish q8 q15 false q11 false (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q8 q15 6 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q50) 0 (@Tropic.checked q8 q15 _ 23 rfl rfl) q39 :) :);
                                                           (Tropic.Lin.finish q8 q15 true q13 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q46) 0 (@Tropic.checked q8 q15 _ 23 rfl rfl) q52 :)
                                                         exact Classical.byContradiction q54))
  apply le_trans _ heard
  apply le_trans _ (Hom.image_mono _ (h.vx p))
  rw [← Hom.image_comp,z.ev_vx hs p,z.ev_self hs,Hom.comp_id]

/-- Evaluation leakage. -/
def noise (m : Marquee z) (U : (z.V 1).Sub) (s : Slot) (x : ℝˢ) :=
  ((z.ev s x).image (m.reach U x)).leak (m.reach U s.mu)

/-- Nonincrease by digit split. -/
lemma Hear.step (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s) (wx : z.Width x) :
    m.noise U s (x+1) ≤ m.noise U s x := by
  have w1 : z.Width 1 := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toParams
                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                             let q5 := Tropic.Step.one q4
                             have q6 := Tropic.spot_intro q4 ({ base := 3, env := fun h => q5 }) 0 q5 3 rfl rfl
                             have q10 := fun (q8 : ¬Tropic.Good q4 true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q8)
                             let q13 := q2.toSettings
                             have q14 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q13.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                             have q15 := Tropic.Step.cmp_link q4 (Scale.v q13.sharp) (Scale.v q13.G) q5 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                             have q16 := Tropic.Mag.zero q4 ({ base := 3, env := fun h => q5 }) (Scale.v (Params.d q2))
                             have q17 := Tropic.checked q4 ({ base := 3, env := fun h => q5 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 3 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 3 0)))) Tropic.Pack.zero) 3 rfl rfl
                             have q19 := fun (q1 : ¬Params.Width q2 1) => have q12 := (fun (q7 : Tropic.Cmp q4 (Scale.v (Params.d q2)) q5 q5) => have q11 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod (Params.d q2) 1)
                               (Classical.byContradiction q10) q7 :); (q1 q11 :) :); have q18 := (Tropic.Mag.forceOut _ _ _ _ _ _ q6 _ _ q6 q12 q15 _ q16 q17 :); (Tropic.Mag.finish _ _ q18 :)
                             exact Classical.byContradiction q19)
  have ws : z.Width (x+1) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toParams
                                 let q3 := x + 1
                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                 let q7 := Tropic.Step.one q6
                                 let q10 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q3) fun h => x) }
                                 have q11 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                 have q12 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzNeg _ _ _ q11)
                                 have q13 := Tropic.Lin.ofGood _ _ true q7 false _ _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) (@And.left _ _ wx)
                                 let q17 := Tropic.Step.two q6
                                 let q18 := q2.toSettings
                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q6 q17 (Scale.v q18.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                 have q22 := fun (q16 : Tropic.Good q6 true true q7) => have q20 := (Tropic.Step.sign_zero q6 q7 (@And.left _ _ w1) q16 :);
                                   (Tropic.Step.cmp_link q6 (Scale.v q18.sharp) (Scale.v q18.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q19) q20 :)
                                 have q24 := fun (q9 : ¬Tropic.Promo q6 true q7 q3) => have q14 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) q9 :); have q15 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                   (Nat.pow 7 2)) q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))) q14 :);
                                   (Tropic.Lin.finish q6 q10 true q7 true (Tropic.Pack.spot (Nat.pow 7 0)) (@Tropic.spot_intro q6 _ 0 q7 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 7 1))))) (Tropic.Lin.plus _ _ _ _ _ q12 _ q15) 0 (@Tropic.checked q6 q10 _ 7 rfl rfl) q22 :)
                                 have q26 := fun (q8 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q24) (Tropic.Step.sign_cover _ _ q8)
                                 have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q24)
                                 have q32 := Tropic.Step.cmp_link _ q17 _ _ q31 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _ (@Settings.on_sharp q18)) (Tropic.Step.cmp_z _ _ _ _ q19))
                                 have q40 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q24)
                                 have q47 := fun (q1 : ¬Params.Width q2 q3) => have q28 := (fun (q4 : Tropic.Cmp q6 (Scale.v (Params.d q2)) q3 q7) => have q27 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                   (Classical.byContradiction q26) q4 :); (q1 q27 :) :); have q35 := (fun (q30 : Tropic.Cmp q6 q17 q3 q7) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) q30 q32 (Tropic.Mag.twoMark q6 (Scale.v (Params.d q2))) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) _ _
                                   (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) q28 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _ (@Settings.on_sharp q18)) (Tropic.Step.cmp_z _ _ _ _ q19)) _ q33 (@Tropic.checked q6 q10 _ 7 rfl rfl) :);
                                   (Tropic.Mag.finish _ _ q34 :) :); have q36 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) q35 :); have q42 := (fun (q29 : ¬Tropic.Cmp q6 q17 q3 x) =>
                                   have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) q29 :); have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q36
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q37 :); have q39 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q10 _ q3 _ q11) _ q38 :); (Tropic.Lin.finish q6 q10 true q3 true (Tropic.Pack.spot
                                   (Nat.pow 7 1)) (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q39 0
                                   (@Tropic.checked q6 q10 _ 7 rfl rfl) q40 :) :); have q43 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q32 :); have q44 := (Tropic.Mag.weak _ _ _ _ _ _
                                   (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q10 0 q7 7 rfl rfl) (@And.right _ _ wx) q43 (@Tropic.Mag.rootMark q6 _) :); have q45 := (Tropic.Mag.plus _ _ _ _ q44 _
                                   (@Tropic.Mag.weak q6 q10 _ q17 q3 _ (Tropic.spot_intro q6 q10 1 q3 7 rfl rfl) x _ (Tropic.spot_intro q6 q10 2 x 7 rfl rfl) (Classical.byContradiction q42) q32 (Tropic.Mag.twoMark q6 (Scale.v
                                   (Params.d q2)))) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 7 rfl rfl) q28 (@Tropic.Step.cmp_link q6 _ _ q7 (@And.right _ _
                                   (@Settings.on_sharp q18)) (Tropic.Step.cmp_z _ _ _ _ q19)) _ q45 (@Tropic.checked q6 q10 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q46 :)
                                 exact Classical.byContradiction q47)
  let f := z.ver s (z.natMat (z.cursor 1))
  let W := m.reach U s.mu
  let S := (z.ev s x).image (m.reach U x)
  change ((z.ev s _).image _).leak W ≤ S.leak W
  refine le_trans (Sub.leak_mono_left (V := f.image S ⊔ W) ?_ _) ?_
  · rw [← h.splice w1 wx ws (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 := z.toSettings
                                 let q3 := Scale.v q2.sharp
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := Tropic.Step.one q5
                                 let q7 := 1 + x - (x + 1)
                                 have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => x) (Tropic.fork q5 2 (fun h => 1 + x) (Tropic.fork q5 3 (fun h => x + 1) fun h =>
                                   q7)) }) 1 x 11 rfl rfl
                                 have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => x) (Tropic.fork q5 2 (fun h => 1 + x) (Tropic.fork q5 3 (fun h => x + 1) fun h =>
                                   q7)) }) 0 q6 11 rfl rfl
                                 have q10 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => x) (Tropic.fork q5 2 (fun h => 1 + x) (Tropic.fork q5 3 (fun h => x + 1) fun h => q7)) }) 3
                                   (x + 1) 11 rfl rfl
                                 have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (x + 1))
                                 have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ q7 _ (@Tropic.spot_intro q5 _ 4 q7 11 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) (@Tropic.Op.subRow q5 _ _))
                                 have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                 have q14 := Tropic.Lin.radd _ _ _ _ q9 _ _ q8 _ _ (@Tropic.spot_intro q5 _ 2 _ 11 rfl rfl) rfl
                                 have q15 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q13)
                                 let q18 := q2.bar
                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.u) q18 q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                 have q20 := Tropic.Step.cmp_link q5 (Scale.v q2.r) q18 q6 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q19)
                                 have q23 := fun (q1 : ¬AlmostEq q3 (1 + x) (x + 1)) => have q17 := (fun (q16 : ¬Tropic.Cmp q5 q3 q6 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q17) q20 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => x) (Tropic.fork q5 2 (fun h => 1 + x) (Tropic.fork q5 3
                                                                              (fun h => x + 1) fun h => q7)) }) false q7 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 11 2))))))) q15 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q21 :)
                                 exact Classical.byContradiction q23)), ← Hom.image_comp,Hom.image_le_iff]
    intro a ha
    obtain ⟨hl,hr⟩ := Sub.mem_prod.mp ha
    rw [Plates.linkUp,Hom.comp_apply,Hom.copair_apply,Hom.apply_add,
      ← Hom.comp_apply, z.plus_ev_one hs.offstage (w1.pass ws (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := z.toSettings
                                                                   let q3 := Scale.v q2.sharp
                                                                   let q4 := x + 1
                                                                   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                   let q8 := Tropic.Step.two q7
                                                                   let q9 := 1 - q4
                                                                   let q10 := max q9 0
                                                                   let q11 := Tropic.Op.sub q7 q10 q9
                                                                   let q12 := Tropic.Step.one q7
                                                                   let q13 := Tropic.Step.zero q7
                                                                   let q14 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => x) fun h => q12) (Tropic.fork q7 2 (fun h => q4) fun h =>
                                                                                                      q9)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q11) fun h => q10) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q10 q13) fun h =>
                                                                     q13)) }
                                                                   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 0 x 17 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q12 17 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q4 17 rfl rfl)
                                                                     (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                                                   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q7 q14 2 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q14 1 q12 17 rfl rfl)
                                                                     (Tropic.Op.subRow q7 q12 q4)
                                                                   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                                   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q14 4 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q14 3 q9 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro q7 q14 5 q10 17 rfl rfl) (Tropic.Op.subRow q7 q10 q9)
                                                                   have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.rzNeg q7 q14 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 6 _ 17 rfl rfl) q13 _
                                                                     (@Tropic.spot_intro q7 q14 7 q13 17 rfl rfl) q10 _ (Tropic.spot_intro q7 q14 5 q10 17 rfl rfl) (@Tropic.Op.subRow q7 q10 q13)))
                                                                   have q20 := Tropic.Lin.ofZero _ _ true x _ (Tropic.Lin.rzPlus _ _ _ q17 _ q19)
                                                                   have q21 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                                   have q22 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q7 q14 7 q13 17 rfl rfl) q21
                                                                   have q23 := Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 17 7)) q22
                                                                   have q25 := Tropic.Lin.ofGood _ _ true x false _ _ (@Tropic.spot_intro q7 q14 6 _ 17 rfl rfl) (Tropic.Op.maxY q7 q9 q13)
                                                                   let q33 := q2.bar
                                                                   have q34 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q33 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                   have q35 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q33 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                                                   have q38 := Tropic.Lin.ofGood _ _ false q10 true _ _ (Tropic.spot_intro q7 q14 7 q13 17 rfl rfl) rfl
                                                                   have q58 := fun (q1 : ¬AlmostLE q3 1 q4) => have q32 := (fun (q31 : ¬Tropic.Cmp q7 q3 q12 q10) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :);
                                                                     have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q35 :); have q43 := (fun (q37 : ¬Tropic.Good q7 false false q11) =>
                                                                     have q39 := (Tropic.Lin.ofGood _ _ false q10 true _ _ (@Tropic.spot_intro q7 q14 6 _ 17 rfl rfl) (Tropic.Op.maxComp q7 q9 q13 q37) :); have q40 := (Tropic.Lin.plus _ _ _ _
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _
                                                                     (@Tropic.Lin.ofZero q7 q14 _ q10 _ (@Tropic.Lin.radd q7 q14 _ _ (@Tropic.spot_intro q7 q14 6 _ 17 rfl rfl) q13 _ (Tropic.spot_intro q7 q14 7 q13 17 rfl rfl) q10 _
                                                                     (Tropic.spot_intro q7 q14 5 q10 17 rfl rfl) (@Tropic.Op.subRow q7 q10 q13))) _ q40 :); (Tropic.Lin.finish q7 q14 false q10 true (Tropic.Pack.spot (Nat.pow 17 5))
                                                                     (Tropic.spot_intro q7 q14 5 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 17 6))))) q41 0 (@Tropic.checked q7 q14 _ 17 rfl rfl) q36 :) :); have q45 := (fun (q30 : Tropic.Cmp q7 q8 q10 q11) => Tropic.Step.cmp_link _ _ _ _ q30 q36
                                                                     (Classical.byContradiction q43) :); have q46 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q14 4 q11 17 rfl rfl) q45 :); have q50 := (fun
                                                                     (q28 : ¬Tropic.Cmp q7 q8 q10 x) => have q29 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q14 0 x 17 rfl rfl) q28 :);
                                                                     have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q46 :);
                                                                     have q48 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q14 _ q10 _ (@Tropic.Lin.rzPlus q7 q14 _ (Tropic.Lin.rzNeg _ _ _ q15) _ (@Tropic.Lin.rzPlus q7 q14 _
                                                                     (Tropic.Lin.rzNeg _ _ _ q16) _ q18))) _ q47 :); (Tropic.Lin.finish q7 q14 false q10 true (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q14 5 q10 17 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                                     (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                                                                     (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 4))))) q48 0 (@Tropic.checked q7 q14 _ 17 rfl rfl) q36 :) :); have q53 := (fun (q27 : Tropic.Good q7 true true x) =>
                                                                     have q51 := (Tropic.Step.sign_zero q7 x (@And.left _ _ wx) q27 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q36 q51 :) :); have q55 := (fun
                                                                     (q5 : ¬Tropic.Cmp q7 q8 x q11) => have q24 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q14 4 q11 17 rfl rfl) q5 :);
                                                                     have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q24 (Tropic.Pack.spot (Nat.pow 17 6)) q25 :);
                                                                     (Tropic.Lin.finish q7 q14 true x true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro q7 _ 0 x 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
                                                                     (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                                                                     (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))))) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q7 q14 _ 17 rfl rfl) q53 :) :);
                                                                     have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) q36 :);
                                                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q55) q56 (Classical.byContradiction q43) :)
                                                                   exact Classical.byContradiction q58))),
      ← Hom.comp_apply, z.ev_vx hs (z.pass_cursor zero_le_one wx ws (by (set_option backward.isDefEq.respectTransparency false in
                                                                         let q2 := z.toSettings
                                                                         let q3 := Scale.v q2.sharp
                                                                         let q4 := 1 + x
                                                                         let q5 := x + 1
                                                                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                         let q8 := Tropic.Step.one q7
                                                                         let q9 := max (q4 - q5) 0
                                                                         let q10 := Tropic.Op.sub q7 q9 (q4 - q5)
                                                                         let q11 := Tropic.Step.zero q7
                                                                         let q12 := Tropic.Op.sub q7 q9 q11
                                                                         let q13 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => x) (Tropic.fork q7 2 (fun h => q4)
                                                                                                            fun h => q5)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4 - q5) fun h => q10) (Tropic.fork q7 6 (fun h => q9) (Tropic.fork q7 7
                                                                           (fun h => q12) fun h => q11))) }
                                                                         have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 1 x 19 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q13 2 q4 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                                                                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 1 x 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 0 q8 19 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q13 3 q5 19 rfl rfl) rfl
                                                                         have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                         have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 4 _ 19 rfl rfl) q5 _
                                                                           (Tropic.spot_intro q7 q13 3 q5 19 rfl rfl) q4 _ (Tropic.spot_intro q7 q13 2 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 q5))) _ (@Tropic.Lin.radd q7 q13 q10 _
                                                                           (@Tropic.spot_intro q7 q13 5 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q13 4 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q7 q13 6 q9 19 rfl rfl)
                                                                           (@Tropic.Op.subRow q7 q9 _))
                                                                         have q18 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                         let q22 := q2.bar
                                                                         have q23 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2.u) q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                         have q24 := Tropic.Step.cmp_link q7 (Scale.v q2.r) q22 q8 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                                         have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q13 7 q12 19 rfl rfl) _ _ (Tropic.spot_intro q7 q13 8 q11 19 rfl rfl) _ _
                                                                           (Tropic.spot_intro q7 q13 6 q9 19 rfl rfl) (Tropic.Op.subRow q7 q9 q11)
                                                                         have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q13 _ (@Tropic.Lin.radd q7 q13 q10 _ (Tropic.spot_intro q7 q13 5 q10 19 rfl rfl) _ _
                                                                           (@Tropic.spot_intro q7 q13 4 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q7 q13 6 q9 19 rfl rfl) (@Tropic.Op.subRow q7 q9 _))) _ q27
                                                                         have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q13 _ _ (@Tropic.spot_intro q7 q13 4 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q13 3 q5 19 rfl rfl) q4 _
                                                                           (Tropic.spot_intro q7 q13 2 q4 19 rfl rfl) (@Tropic.Op.subRow q7 q4 q5)) _ q28
                                                                         have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q13 _ (@Tropic.Lin.rzNeg q7 q13 _ q14) _ q15) _ q29
                                                                         have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
                                                                         have q32 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q7 q13 8 q11 19 rfl rfl) q31
                                                                         have q41 := fun (q26 : ¬Tropic.Good q7 false false q10) => have q33 := (Tropic.Step.of_zero _ q12 true (@Tropic.Op.maxComp q7 _ q11 q26) :);
                                                                           have q34 := (Tropic.Lin.ofGood q7 q13 true q10 true q12 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q7 q13 7 q12 19 rfl rfl) q33 :);
                                                                           have q35 := (Tropic.Lin.plus q7 q13 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q34 :);
                                                                           have q36 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q30) _ q35 :); have q39 := (fun (q37 : Tropic.Good q7 true true q10) =>
                                                                           have q38 := (Tropic.Step.sign_zero _ q10 (@Tropic.Op.maxX q7 _ q11) q37 :); (q26 q38 :) :);
                                                                           (Tropic.Lin.finish q7 q13 true q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q7 q13 5 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5))
                                                                              (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                              (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) q36 0 (@Tropic.checked q7 q13 _ 19 rfl rfl) q39 :)
                                                                         have q47 := fun (q1 : ¬AlmostLE q3 q4 q5) => have q21 := (fun (q20 : ¬Tropic.Cmp q7 q3 q8 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q20) :);
                                                                           have q25 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :); have q43 := (fun (q19 : Tropic.Cmp q7 (Tropic.Step.two q7) q9 q10) =>
                                                                           Tropic.Step.cmp_link _ _ _ _ q19 q25 (Classical.byContradiction q41) :); have q44 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                           (Tropic.spot_intro q7 q13 5 q10 19 rfl rfl) q43 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q44 :);
                                                                           (Tropic.Lin.finish q7 q13 false q9 true (Tropic.Pack.spot (Nat.pow 19 6)) (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                                              (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot
                                                                              (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) q45 0
                                                                              (@Tropic.checked q7 q13 _ 19 rfl rfl) q25 :)
                                                                         exact Classical.byContradiction q47))),Hom.comp_apply]
    have L : f.image S ≤ f.image S ⊔ W := le_sup_left
    have R : W ≤ f.image S ⊔ W := le_sup_right
    refine Sub.add_mem _ (R ?_) (L ?_)
    · exact heard.low h hs.offstage w1 (by (set_option backward.isDefEq.respectTransparency false in
                                            let q2 : (Hy ℝ) := hnatCast (Params.ports z.toParams)
                                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                            let q5 := Tropic.Step.one q4
                                            let q6 := Tropic.Op.sub q4 q5 q2
                                            let q7 := Slot.mu s + 1
                                            let q8 := Tropic.Op.sub q4 q7 q2
                                            let q9 : (Tropic.Basis q4) := { base := 13, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q2) fun h => q5)) (Tropic.fork q4 3 (fun h => Slot.t s * Slot.ell s)
                                              (Tropic.fork q4 4 (fun h => q7) fun h => q8)) }
                                            have q10 := Tropic.spot_intro q4 q9 3 (Slot.t s * Slot.ell s) 13 rfl rfl
                                            have q11 := Tropic.Lin.radd _ _ _ _ q10 _ _ (Tropic.spot_intro q4 q9 2 q5 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q7 13 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
                                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 4 q7 13 rfl rfl)
                                              (Tropic.Op.subRow q4 q7 q2)
                                            have q13 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ q12
                                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q9 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 1 q2 13 rfl rfl) _ _ (Tropic.spot_intro q4 q9 2 q5 13 rfl rfl)
                                              (Tropic.Op.subRow q4 q5 q2)
                                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q13
                                            let q17 := Tropic.Step.zero q4
                                            have q19 := fun (q16 : ¬Tropic.Good q4 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q17 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.sign_cover _ _ q16)
                                            have q22 := fun (q20 : ¬Tropic.Good q4 true false (HB.ell (Slot.I s))) => @Iff.mp (0 < HB.ell (Slot.I s)) (¬Tropic.Good q4 true true (HB.ell (Slot.I s))) (Tropic.Op.ltNot q4 q17 (HB.ell
                                              (Slot.I s))) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q20)
                                            have q23 := Tropic.Step.prod_sign q4 (Slot.t s) (HB.ell (Slot.I s)) (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q19) (Classical.byContradiction q22)
                                            have q24 := @Iff.mp _ (Tropic.Good q4 true true q8) (Tropic.Op.leSub q4 q7 q2) (Params.Extra.ports (Params.Live.offstage hs))
                                            have q25 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q4 q9 5 q8 13 rfl rfl) q24
                                            have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Lin.ofGood _ _ _ q6 false _ _ q10 q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q25
                                            have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q26
                                            have q32 := fun (q1 : ¬1 ≤ q2) => have q30 := (fun (q28 : Tropic.Good q4 true true q6) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q5 q2) q28) :);
                                              (Tropic.Lin.finish q4 q9 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q27 0 (@Tropic.checked q4 q9 _ 13 rfl rfl) q30 :)
                                            exact Classical.byContradiction q32)) (Hom.mem_image_of_mem _ hl)
    · exact Hom.mem_image_of_mem _ (Hom.mem_image_of_mem _ hr)
  · rw [Sub.sup_leak,sup_idem,Sub.leak_self,add_zero]
    exact (Sub.leak_anti_right _ (heard.shift h hs)).trans (f.leak_image_le S W)

set_option maxHeartbeats 4000000 in
/-- Hence evaluation preserves cuts at all widths. -/
lemma Hear.ev (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s) (wx : z.Width x) :
    (z.ev s x).image (m.reach U x) ≤ m.reach U s.mu := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   have q26 := @Nat.cast_one ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q31 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q41 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ 0) :); have q39 := (fun (q2 : ShelfModel.Sample → ℝ)
     (q3 : Rep q1 x q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ x _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q37 := (fun (q7 : Reidx q1)
     (q8 : ∀ (i : ShelfModel.Sample), 0 ≤ q2 (q7.run i)) => have q22 := (fun (q9 : NSA.Obj.El (fixed ℕ)) (q10 : Reidx q7.stage) (q11 : ShelfModel.Sample → ℕ) (q12 : Rep q10.stage q9 q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ =>
     ℝ) (fixed ℝ) _ x _ (fun i => q2 (q7.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q7) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ q11
     (@Transfer.Prog.models_empty q10.stage) q12 :); have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q9) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q9) _
     (fun i => Nat.cast (q11 i)) q13 q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q9) _ (fun i => Nat.cast (q11 i))
     (@Transfer.Prog.models_empty q10.stage) q15 :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd x 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q13 (@Transfer.tr_std _ ℝ _)) :);
     have q20 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (x + 1) _ (fun i => q2 (q7.run (q10.run i)) + 1) q18 q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q20 :);
     (Transfer.tr_and _ _ _ _ q17 q21 :) :); have q23 := (@Transfer.tr_ex q7.stage (fixed ℕ) (fun i => ℕ) (fun n => x < hnatCast n ∧ hnatCast n ≤ x + 1) (fun i n => q2 (q7.run i) < Nat.cast n ∧ Nat.cast n ≤ q2 (q7.run i) + 1)
     (@Transfer.tr_std q7.stage Type ℕ) q22 :); have q35 := (fun (q24 : ShelfModel.Sample) => have q25 := (@Nat.cast_add ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne (⌊q2 (q7.run q24)⌋₊) 1 :); have q27 := (@congrArg _ ℝ _ _
     (HAdd.hAdd (Nat.cast ⌊q2 (q7.run q24)⌋₊)) q26 :); have q28 := (@congrArg _ Prop _ _ (LT.lt (q2 (q7.run q24))) (Eq.trans q25 q27) :); have q29 := (@Nat.lt_floor_add_one ℝ Real.semiring Real.linearOrder FloorRing.toFloorSemiring (q2
     (q7.run q24)) :); have q30 := (congrFun' (@congrArg ℝ _ _ _ LE.le (Eq.trans q25 q27)) (q2 (q7.run q24) + 1) :); have q32 := (@add_le_add _ _ _ q31 (@covariant_swap_add_of_covariant_add _ _ _ q31) _ _ _ _ (Nat.floor_le (q8 q24))
     (@le_rfl ℝ Real.instPreorder 1) :); have q33 := (And.intro (Eq.mpr (id q28) q29) (Eq.mpr (id q30) q32) :); (@Exists.intro ℕ (fun n => q2 (q7.run q24) < Nat.cast n ∧ Nat.cast n ≤ q2 (q7.run q24) + 1) (⌊q2 (q7.run q24)⌋₊ + 1) q33 :) :);
     (Transfer.doneBase q7.stage _ (Transfer.finish _ _ q23 q35) :) :); (Transfer.dischargeProof _ _ _ (@And.left _ _ wx) _ q6 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q39 :)
   have q48 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   have q50 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (Scale.v z.G) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q51 := Tropic.Step.cmp_link ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.sharp) (Scale.v z.G)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q50)
   have q75 := Tropic.Mag.rootMark ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v (Params.d z.toParams))
   have q98 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
   have q109 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.u) z.bar
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps _)))
   have q110 := Tropic.Step.cmp_link ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.r) z.bar
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q109)
   have q163 := fun (q139 : Probe) => have q161 := (fun (q140 : Probe) (q141 : NSA.Obj.El (Arr q140.obj q139.obj)) (q142 : NSA.Obj.El q140.obj → NSA.Obj.El (fixed ℕ)) (q143 : Plot q142) => have q144 := (@Sub.legal_leak z.G
     (Chassis.sigX z.toChassis) (Chassis.C z.toChassis) q140 :); have q145 := (@legal_auto _ _ _ (@Obj.instAllLegal _ _ _) (Sheets.X z.toSheets s) q140 :); have q146 := (@Hom.legal_image z.G (Chassis.sigX z.toChassis)
     (Chassis.C z.toChassis) q140 :); have q149 := (fun (q147 : NSA.Obj.El q140.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (q142 q147) :); have q150 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
     (Option Unit))) Transfer.Prog.empty q140 :); have q151 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q149 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q150 q143) :); have q152 := (@Plot.app _ _ _ _ _ _ _ _ (@Sheets.legal_V true z.toSheets q140)
     (fun i => hnatCast (q142 i)) q151 :); have q153 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed Stamp)) s q140 :); have q154 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Plates.legal_ev true z q140) q153) (fun i => hnatCast
     (q142 i)) q151 :); have q155 := (Plot.app (Plot.app (Plot.app q146 q152) q145) q154 :); have q156 := (@legal_auto _ _ _ (@Sub.instAllLegal _ _ _ _) U q140 :); have q157 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
     (@legal_reach z m q140) q156) (fun i => hnatCast (q142 i)) q151 :); have q158 := (Plot.app (Plot.app q144 q145) (Plot.app q155 q157) :); have q159 := (@legal_auto _ _ _ (@Sub.instAllLegal _ _ _ _) (reach m U (Slot.mu s)) q140 :);
     (Plot.app (@Scale.legal_neg z.G q140) (Plot.app q158 q159) :) :); (@plot_fun q139 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Scale.R z.G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn
                                                                          (fixed ℕ)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn z.G) (fun i i_1 => -Sub.leak (Hom.image (Plates.ev z s (hnatCast i_1)) (reach m U (hnatCast i_1)))
                                                                          (reach m U (Slot.mu s))) q161 :)
   have q164 := @id (Legal fun i => -noise m U s (hnatCast i)) q163
   have q196 := @Nat.cast_zero ℝ Real.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q198 := @FloorSemiring.instCharZero ℝ Real.instRing.toSemiring Real.partialOrder FloorRing.toFloorSemiring
   have q230 := Tropic.Mag.rootMark ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)
     (Scale.v (Params.d z.toParams))) (Scale.v z.r)) (Scale.v z.h))
   have q231 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q230)
   have q238 := And.right (And.right (Settings.gaps z.toSettings))
   have q239 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.r) (Scale.v z.h)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (@Iff.refl _) (And.left (And.right (And.right q238)))
   have q245 := Tropic.Step.cost_lb ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G)
   have q246 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h) (Scale.v z.G)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (@Iff.refl _) (@And.right _ _ (And.right (And.right q238)))
   have q247 := Tropic.Mag.twoMark ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)
     (Scale.v (Params.d z.toParams))) (Scale.v z.r)) (Scale.v z.h))
   have q262 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.u) z.bar (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps z.toSettings)))
   have q263 := Tropic.Step.cmp_link ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.r) z.bar (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (And.right (Settings.on_r z.toSettings)) (Tropic.Step.cmp_z _ _ _ _ q262)
   have q291 := Tropic.Mag.twoMark ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G)
   have q308 := Tropic.Mag.rootMark ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)
     (Scale.v (Params.d z.toParams))) (Scale.v z.r)) (Scale.v z.h))
   have q309 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q308)
   have q316 := Tropic.Step.cost_lb ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.h)
   have q317 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.r) (Scale.v z.h)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (@Iff.refl _) (And.left (And.right (And.right q238)))
   have q318 := Tropic.Mag.twoMark ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Mag.join { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)
     (Scale.v (Params.d z.toParams))) (Scale.v z.r)) (Scale.v z.h))
   have q326 := Tropic.Step.cost_lb ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G)
   have q327 := @Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h) (Scale.v z.G)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (@Iff.refl _) (@And.right _ _ (And.right (And.right q238)))
   have q345 := Tropic.Op.negRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s 0))
   have q359 := fun (q358 : ¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v (Params.d z.toParams))
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) =>
     Tropic.Step.cmp_z _ _ _ _ q358 rfl
   have q360 := @And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 0) (Scale.Mod (Params.d z.toParams) 0) (Tropic.Step.of_zero _ _ true q98) (Classical.byContradiction q359)
   have q361 := fun (q357 : ¬Params.Width z.toParams 0) => q357 q360
   have q363 := fun (q362 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (Params.ports z.toParams)))) => q362 (@trop_hnatCast _)
   have q364 := @low _ _ _ _ _ qi1 qi2 heard h (Params.Live.offstage hs) (Classical.byContradiction q361) (Classical.byContradiction q363)
   have q365 := @Iff.mp _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false (Scale.R.val (noise m U s 0))) (@RTrop.eq _ _ _) (Iff.mpr (@Sub.leak_eq_zero _ _ _ _ _ _) q364)
   have q366 := Tropic.Step.of_zero ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s 0)) true q365
   have q375 := @congrArg _ (Scale.R z.G) _ _ (noise m U s) (@hnatCast_zero ℝ Real.semiring)
   have q420 := Tropic.Mag.twoMark ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v (Params.d z.toParams))
   have q513 := Tropic.Mag.rootMark ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G)
   have q548 := fun (q42 : NSA.Obj.El (fixed ℕ)) (q43 : x < hnatCast q42 ∧ hnatCast q42 ≤ x + 1) => have q53 := (Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) }) 2 x 11 rfl rfl :); have q54 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) }) 0
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 11 rfl rfl :); have q55 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) }) 3 (x + 1) 11 rfl rfl :); have q56 := (Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 (@Eq.refl
     (NSA.Obj.El (fixed ℝ)) (x + 1)) :); have q57 := (Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (x + 1) :); have q58 := (Tropic.Lin.radd _ _ _ _
     (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) _ _ q55 _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q57 :); have q59 := (Tropic.Lin.ofZero _ _ true (hnatCast q42) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q58) :); have q64 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) }) 4
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) 11 rfl rfl :); have q65 := (Tropic.Op.leSub
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (x + 1) :); have q81 := (Tropic.Op.subRow
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) x (hnatCast q42) :); have q82 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 0 (x - hnatCast q42) 17 rfl rfl :); have q83 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 1 (hnatCast q42) 17 rfl rfl :); have q84 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 2 x 17 rfl rfl :); have q85 := (Tropic.Lin.rzNeg _ _ _
     (Tropic.Lin.radd _ _ _ _ q82 _ _ q83 _ _ q84 q81) :); have q86 := (Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (max (x - hnatCast q42) 0) (x - hnatCast q42) :);
     have q87 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _ q82 _ _ (@Tropic.spot_intro _ _ 4 _ 17 rfl rfl) q86 :); have q88 := (Tropic.Op.subRow
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) :); have q89 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 5
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) 17 rfl rfl :); have q90 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 6
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 rfl rfl :); have q91 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 4 (max (x - hnatCast q42) 0) 17 rfl rfl :); have q92 := (Tropic.Lin.rzNeg _ _ _
     (Tropic.Lin.radd _ _ _ _ q89 _ _ q90 _ _ q91 q88) :); have q93 := (Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) x :);
     have q94 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) _ _ q84 _ _ q83 q93 :); have q95 := (Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzNeg _ _ _ q94) :); have q96 := (Tropic.Lin.rzPlus _ _ _
     (Tropic.Lin.rzPlus _ _ _ q85 _ q87) _ q95 :); have q97 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) _ q96 :); have q99 := (Tropic.Lin.ofGood _ _ _
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) _ _ _ q90 (Tropic.Step.of_zero _ _ false q98) :); have q100 := (Tropic.Lin.plus _ _ _ _ _ q97 (Tropic.Pack.spot
     (Nat.pow 17 6)) q99 :); have q102 := (Tropic.Lin.ofZero ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) false (max (x - hnatCast q42) 0) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
     (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Lin.radd _ _ _ _ q89 _ _ q90 _ _ q91 q88) :); have q103 := (Tropic.Lin.ofGood
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) false (max (x - hnatCast q42) 0) true
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.Pack.spot (Nat.pow 17 6)) q90 q98 :); have q115 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 3
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)) 17 rfl rfl :); have q118 := (Tropic.Op.ltNot
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) x (hnatCast q42) :); have q119 := (Tropic.Op.leSub
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) x :); have q122 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) 7
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) 17 rfl rfl :); have q126 := (Tropic.Op.maxY
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (x - hnatCast q42) (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) :);
     have q137 := (@Hom.image_comp z.G (Chassis.sigX z.toChassis) (Chassis.C z.toChassis) (Sheets.V z.toSheets x) (Sheets.V z.toSheets (hnatCast q42)) (Sheets.X z.toSheets s) (Plates.ev z s (hnatCast q42)) (Plates.vx z x (hnatCast q42) 1)
     (reach m U x) :); have q138 := (@congrArg _ Prop _ _ (fun _a => _a ≤ reach m U (Slot.mu s)) q137 :); have q169 := (Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => x) fun h => hnatCast q42) }) 0
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) 7 rfl rfl :); have q170 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => x) fun h => hnatCast q42) }) 1 x 7 rfl rfl :); have q171 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => x) fun h => hnatCast q42) }) 2 (hnatCast q42) 7 rfl rfl :);
     have q172 := (Tropic.Lin.radd _ _ _ _ q169 _ _ q170 _ _ q171 q93 :); have q173 := (Tropic.Lin.ofZero _ _ true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) _ (Tropic.Lin.rzNeg _ _ _ q172) :); have q175 := (Tropic.Op.ltNot
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) :);
     have q179 := (Tropic.Lin.ofGood _ _ true (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) false _ _ q170 (@And.left _ _ wx) :);
     have q209 := (Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 2 x 11 rfl rfl :); have q210 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 0
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 11 rfl rfl :); have q211 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 8 (x + 1) 11 rfl rfl :); have q212 := (Tropic.Lin.radd _ _ _ _ q209 _ _ q210 _ _ q211 (@Eq.refl
     (NSA.Obj.El (fixed ℝ)) (x + 1)) :); have q213 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 11 rfl rfl) _ _ q211 _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q57 :); have q214 := (Tropic.Lin.ofZero _ _ true (hnatCast q42) _
     (Tropic.Lin.rzPlus _ _ _ q212 _ q213) :); have q219 := (Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 9
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) 11 rfl rfl :); have q234 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 1 (hnatCast q42) 11 rfl rfl :); have q235 := (Tropic.checked
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl :); have q237 := (Tropic.Mag.forceOut _ _ _ _ _ _ q210 _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q110 _
     (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 11 rfl rfl) _ _ q210 (@And.right _ _ (@Settings.on_r _)) (Tropic.Step.cmp_z _ _ _ _ q109) (@Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q230)))
     (@Tropic.checked _ _ _ 11 rfl rfl) :); have q240 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit _ _ _ _ (@Tropic.Mag.ofOne _ _ _ q210)) _ (@Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 11 rfl rfl)
     (@Tropic.Mag.rightMark _ _ _ _ q230)) _ (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 11 rfl rfl) (@Tropic.Step.cost_lb _ _) (@Tropic.Step.cmp_z _ _ _ _ q239)
     (@Tropic.Mag.twoMark _ _))) :); have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ q210 _ _ (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) q239 q110 _ q240 (@Tropic.checked _ _ _ 11 rfl rfl) :); have q243 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 6 (Scale.v z.G) 11 rfl rfl :); have q244 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) 7
     (Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) 11 rfl rfl :); have q248 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) _ _ q243 _ _ q244 q245 (Tropic.Step.cmp_z _ _ _ _ q246) q247 :); have q249 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark _ _ _ _ q231)) _ q248 :); have q250 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit _ _ _ _ (@Tropic.Mag.ofOne _ _ _ q210)) _ q249 :);
     have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _ q210 _ _ (@Tropic.spot_intro _ _ 6 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right (And.right q238)))) q110 _ q250 (@Tropic.checked _ _ _ 11 rfl rfl) :);
     have q269 := (Tropic.Op.subRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (x + 1) :); have q274 := (Tropic.Op.subRow
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) x :); have q281 := (Tropic.Op.ltNot ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) x (hnatCast q42) :);
     have q282 := (Tropic.Op.leSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) x :); have q297 := (Tropic.Op.leSub
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (x + 1) :); have q340 := (Tropic.Op.negRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val
     (noise m U s (hnatCast q42))) :); have q348 := (Tropic.Op.subRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (-Scale.R.val (noise m U s (hnatCast q42))) (-Scale.R.val (noise m U s 0)) :);
     have q376 := (@congrArg _ (Scale.R z.G) _ _ (HSub.hSub (-noise m U s (hnatCast q42))) (@congrArg _ (Scale.R z.G) _ _ Neg.neg q375) :); have q488 := (Tropic.Op.subRow
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (Scale.R.val (Scale.res z.G (hnatCast q42))) :); have q500 := (Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (Scale.R.val (noise m U s
     (hnatCast q42))) (@Scale.R.val z.G 0))) :); have q522 := (Tropic.Op.subRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s (hnatCast q42)))
     (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) :); have q546 := (fun (q44 : x < hnatCast q42) (q45 : hnatCast q42 ≤ x + 1) => have q66 := (@Iff.mp _
     (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) q65 q45 :); have q67 := (Tropic.Lin.ofGood _ _ _ (hnatCast q42) _ _ _ q64 q66 :); have q79 := (fun
     (q46 : ¬Params.Width z.toParams (hnatCast q42)) => have q49 := (fun (q47 : Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v (Params.d z.toParams)) (hnatCast q42)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => q46 (@And.intro _ _ (@trop_hnatCast q42) q47) :); have q62 := (fun
     (q60 : Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (hnatCast q42) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q49 q51 _ (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ q54 q60 (@Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.twoMark _ _)) (@Tropic.checked _ _ _ 11 rfl rfl)) :);
     have q63 := (Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q54 q62) :); have q71 := (fun
     (q69 : Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (hnatCast q42)) => have q70 := (Tropic.Step.sign_zero
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (trop_hnatCast q42) q69 :); (Tropic.Step.cmp_z _ _ _ _ q49 q70 :) :); have q73 := (fun
     (q52 : ¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (hnatCast q42) x) => have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q67 :);
     (Tropic.Lin.finish ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) }) true (hnatCast q42) true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q68) 0 (@Tropic.checked _ _ _ 11 rfl rfl) q71 :) :); have q74 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q73) (@Tropic.Step.cmp_z _ _ _ _ q49) :); have q76 := (Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (And.right wx) q74 q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) x _ q53 (Classical.byContradiction q73) (@Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.twoMark _ _)) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q49 q51 _ q77 (@Tropic.checked _ _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q121 := (fun
     (q117 : ¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true false
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) => have q120 := (@Iff.mpr _
     (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) q119 (Tropic.Step.sign_cover _ _ q117) :); (Iff.mp q118 q44 q120 :) :);
     have q123 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) _ _ _ q122 (Classical.byContradiction q121) :); have q133 := (fun (q80 : ¬AlmostLE (Scale.v z.sharp) x
     (hnatCast q42)) => have q108 := (fun (q107 : ¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.sharp)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (max (x - hnatCast q42) 0)) => q80 (@Iff.mpr _ _ (@Iff.refl _) q107) :); have q111 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q108) q110 :); have q113 := (fun (q101 : ¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42))) => have q104 := (Tropic.Op.maxComp _ _
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) q101 :); have q105 := (Tropic.Lin.ofGood
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) false (max (x - hnatCast q42) 0) true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.Pack.spot (Nat.pow 17 5)) q89 q104 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q105 :); (Tropic.Lin.finish ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) false (max (x - hnatCast q42) 0) true (Tropic.Pack.spot (Nat.pow 17 4)) q91 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q106) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q111 :) :); have q114 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q113) :);
     have q116 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) _ _ _ q115 q114 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q116
     (Tropic.Pack.spot (Nat.pow 17 7)) q123 :); have q131 := (fun (q125 : Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) => have q127 := (Tropic.Step.sign_zero _
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) q126 q125 :); have q128 := (Tropic.Lin.ofGood
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) false (max (x - hnatCast q42) 0) true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.Pack.spot (Nat.pow 17 5)) q89 q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 6))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q128 :); (Tropic.Lin.finish ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) false (max (x - hnatCast q42) 0) true (Tropic.Pack.spot (Nat.pow 17 4)) q91 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q129) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q111 :) :); (Tropic.Lin.finish
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 17, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          x - hnatCast q42) fun h => hnatCast q42) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x) fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0) (x - hnatCast q42)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4 (fun h =>
     max (x - hnatCast q42) 0) fun h => Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (fun h =>
     Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) }) true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (max (x - hnatCast q42) 0)
     (Tropic.Step.zero { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 7))))
     (Tropic.Lin.plus _ _ _ _ _ q100 _ q124) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q131 :) :); have q134 := (Params.Width.pass wx (Classical.byContradiction q79) (Classical.byContradiction q133) :);
     have q135 := (@PlusPage.plus_ev_one _ qi2 _ _ _ (Params.Live.offstage hs) q134 :); have q136 := (@congrArg _ Prop _ _ (fun _a => Hom.image _a (reach m U x) ≤ reach m U (Slot.mu s)) (Eq.symm q135) :); have q182 := (fun
     (q181 : Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) => Iff.mp q118 q44 (@Iff.mpr _ _ q119 q181) :); have q184 := (fun (q168 : @Not (@LT.lt (NSA.Obj.El
     (fixed ℝ)) _ 0 (hnatCast q42))) => have q177 := (fun (q174 : ¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (hnatCast q42)) => have q176 := (@Iff.mpr (@LT.lt
     (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast q42)) (¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (hnatCast q42)) q175 q174 :); (q168 q176 :) :);
     have q178 := (Tropic.Lin.ofGood _ _ _ (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) _ _ _ q171 (Classical.byContradiction q177) :);
     have q180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q178 (Tropic.Pack.spot (Nat.pow 7 1)) q179 :); (Tropic.Lin.finish
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 7, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => x) fun h => hnatCast q42) }) true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) true (Tropic.Pack.spot (Nat.pow 7 0)) (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Lin.plus _ _ _ _ _ q173 _ q180) 0 (@Tropic.checked _ _ _ 7 rfl rfl) q182 :) :); have q206 := (fun (q165 : ShelfModel.Stage) => have q185 := (Transfer.Prog.models_push _
     (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q165) (@Transfer.tr_std q165 ℝ 0) :); have q204 := (fun (q166 : ShelfModel.Sample → ℕ) (q167 : Rep q165 q42 q166) => have q186 := (Transfer.Prog.models_push _
     (fun ρ => ℕ) (fixed ℕ) _ q42 _ q166 (@Transfer.Prog.models_empty q165) q167 :); have q187 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q42) _ q186 :); have q188 := (Transfer.Prog.models_push _ (fun ρ =>
     ℝ) (fixed ℝ) _ (hnatCast q42) _ (fun i => Nat.cast (q166 i)) q185 q187 :); have q189 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q188 :); have q202 := (fun (q190 : Reidx q165)
     (q191 : ∀ (i : ShelfModel.Sample), @LT.lt ℝ _ 0 (Nat.cast (q166 (q190.run i)))) => have q192 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q190.stage)
     (@Transfer.tr_std q190.stage ℕ 0) :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => q166 (q190.run i)) q192 (Rep.reidx q167 q190) :); have q194 := (Transfer.Prog.tr_readProp _ (fun ρ =>
     ρ.1.2 < ρ.2) _ _ q193 :); have q200 := (fun (q195 : ShelfModel.Sample) => have q197 := (congrFun' (@congrArg _ (ℝ → Prop) _ _ LT.lt (Eq.symm q196)) (Nat.cast (q166 (q190.run q195))) :);
     have q199 := (@Nat.cast_lt _ _ _ q31 Real.instZeroLEOneClass q198 0 (q166 (q190.run q195)) :); (cast (Eq.trans q197 (propext q199)) (q191 q195) :) :); (Transfer.doneBase q190.stage _ (Transfer.finish _ _ q194 q200) :) :);
     (Transfer.dischargeProof _ _ _ (Classical.byContradiction q184) _ q189 q202 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q165 Type ℕ) q204 :) :); have q220 := (Tropic.Lin.ofGood _ _ _ (hnatCast q42) _ _ _ q219 q66 :);
     have q253 := (fun (q207 : ¬Scale.Mod z.G (hnatCast q42)) => have q217 := (fun
     (q215 : Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (hnatCast q42) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut _ _ _ _ _ _ q210 _ _
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) q207 q110 _ (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) _ _ q210 q215 (@Tropic.Step.cmp_z _ _ _ _ q207) (@Tropic.Mag.twoMark _ _))
     (@Tropic.checked _ _ _ 11 rfl rfl)) :); have q218 := (Tropic.Lin.plus _ _ _ _ _ q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q210 q217) :); have q225 := (fun
     (q222 : Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (hnatCast q42)) => have q223 := (Tropic.Step.sign_zero
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (trop_hnatCast q42) q222 :); (Tropic.Step.cmp_z
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G) (hnatCast q42)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) q207 q223 :) :); have q227 := (fun
     (q208 : ¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (hnatCast q42) x) => have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q209 q208) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) q220 :);
     (Tropic.Lin.finish ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 11, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) fun h => hnatCast q42)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2 (fun h => x)
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => z.bar) fun h => Scale.v z.h)))
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 6 (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h => Scale.v z.G)
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h =>
     Tropic.Step.cost { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)))) }) true (hnatCast q42) true (Tropic.Pack.spot (Nat.pow 11 1))
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q218 _ q221) 0 (@Tropic.checked _ _ _ 11 rfl rfl) q225 :) :);
     have q228 := (Tropic.Step.cmp_z ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G) (hnatCast q42)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) q207 :); have q229 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q227) q228 :);
     have q232 := (Tropic.Mag.weak _ _ _ _ _ _ q209 _ _ q210 (And.right wx) q229 (Tropic.Mag.rightMark _ _ _ _ q231) :); have q233 := (Tropic.Mag.plus _ _ _ _ q232 _ (@Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) x _ q209 (Classical.byContradiction q227) q228 (@Tropic.Mag.twoMark _ _)) :); have q236 := (Tropic.Mag.forceOut _ _ _ _ _ _ q210 _ _ q234 q207 q110 _ q233 q235 :);
     have q242 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q236 q237) q241 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q242 q251) :) :); have q254 := (Legal.nat_step q164 (Transfer.doneClose _ _ q206)
     (Classical.byContradiction q253) :); have q284 := (fun (q280 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) => have q283 := (@Iff.mpr _
     (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) q282 q280 :);
     (Iff.mp q281 q44 q283 :) :); have q289 := (fun (q287 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) => have q288 := (@Iff.mpr _
     (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) q282
     (Tropic.Step.of_zero _ _ true q287) :); (Iff.mp q281 q44 q288 :) :); have q298 := (@Iff.mp _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))) q297 q45 :); have q541 := (fun (q255 : NSA.Obj.El (fixed ℕ)) (q256 : q255 < q42 ∧ Scale.res z.G
     (hnatCast q42) * (-noise m U s (hnatCast (q255 + 1)) - -noise m U s (hnatCast q255)) ≤ -noise m U s (hnatCast q42) - -noise m U s (hnatCast 0)) => have q265 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 10 x 17 rfl rfl :); have q266 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 6 (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 rfl rfl :); have q267 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 11 (x + 1) 17 rfl rfl :); have q268 := (Tropic.Lin.radd _ _ _ _ q265 _ _ q266 _ _ q267 (@Eq.refl (Hy ℝ) (x + 1)) :); have q270 := (Tropic.Lin.radd _ _ _ _
     (@Tropic.spot_intro _ _ 12 _ 17 rfl rfl) _ _ q267 _ _ (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) q269 :); have q271 := (Tropic.Lin.ofZero _ _ true (hnatCast q42) _ (Tropic.Lin.rzPlus _ _ _ q268 _ q270) :);
     have q275 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 17 rfl rfl) _ _ q265 _ _ (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) q274 :); have q276 := (Tropic.Lin.ofZero _ _ true
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) _ (Tropic.Lin.rzNeg _ _ _ q275) :); have q277 := (Tropic.Lin.ofGood _ _ true
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) false _ _ q265 (@And.left _ _ wx) :); have q278 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 2 (hnatCast q42) 17 rfl rfl :); have q286 := (fun
     (q273 : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) (hnatCast q42)) => have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 10)) q277 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q278 q273) :); (Tropic.Lin.finish ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x) true (Tropic.Pack.spot (Nat.pow 17 9))
     (@Tropic.spot_intro _ _ 9 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Lin.plus _ _ _ _ _ q276 _ q279) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q284 :) :);
     have q290 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q286) q289 :); have q296 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 12 (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) 17 rfl rfl :);
     have q299 := (Tropic.Lin.ofGood _ _ _ (hnatCast q42) _ _ _ q296 q298 :); have q304 := (fun (q301 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (hnatCast q42)) =>
     have q302 := (Tropic.Step.sign_zero ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (trop_hnatCast q42) q301 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q286) q289 q302 :) :); have q313 := (Tropic.Mag.forceOut _ _ _ _ _ _ q266 _ _ (@Tropic.spot_intro _ _ 13 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q263 _
     (@Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 13 _ 17 rfl rfl) _ _ q266 (And.right (Settings.on_r z.toSettings)) (Tropic.Step.cmp_z _ _ _ _ q262) (@Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q308)))
     (@Tropic.checked _ _ _ 17 rfl rfl) :); have q314 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 14 (Scale.v z.h) 17 rfl rfl :); have q315 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 15 (Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) 17 rfl rfl :); have q319 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) _ _ q314 _ _ q315 q316 (Tropic.Step.cmp_z _ _ _ _ q317) q318 :); have q320 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked _ _ _ _ _
     (@Tropic.spot_intro _ _ 15 _ 17 rfl rfl) (@Tropic.Mag.rightMark _ _ _ _ q308)) _ q319 :); have q321 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit _ _ _ _ (@Tropic.Mag.ofOne _ _ _ q266)) _ q320 :);
     have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ q266 _ _ (@Tropic.spot_intro _ _ 14 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (And.left (And.right (And.right q238)))) q263 _ q321 (@Tropic.checked _ _ _ 17 rfl rfl) :);
     have q324 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 16 (Scale.v z.G) 17 rfl rfl :); have q325 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 17 (Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) 17 rfl rfl :); have q328 := (Tropic.Mag.weak _ _ _
     (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) _ _ q324 _ _ q325 q326 (Tropic.Step.cmp_z _ _ _ _ q327) q318 :); have q329 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked _ _ _ _ _
     (@Tropic.spot_intro _ _ 17 _ 17 rfl rfl) (@Tropic.Mag.leftMark _ _ _ _ q309)) _ q328 :); have q330 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit _ _ _ _ (@Tropic.Mag.ofOne _ _ _ q266)) _ q329 :);
     have q331 := (Tropic.Mag.forceOut _ _ _ _ _ _ q266 _ _ (@Tropic.spot_intro _ _ 16 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right (And.right q238)))) q263 _ q330 (@Tropic.checked _ _ _ 17 rfl rfl) :);
     have q333 := (fun (q261 : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G) (hnatCast q42)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => have q294 := (fun
     (q272 : Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => have q292 := (Tropic.Mag.weak _ _ _ _ _ _ q278 _ _ q266 q272 q290 q291 :); have q293 := (Tropic.Mag.forceOut _ _ _ _ _ _ q266 _ _
     (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) q261 q263 _ q292 (@Tropic.checked _ _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q293 :) :); have q295 := (Tropic.Lin.plus _ _ _ _ _ q271 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q266 q294) :); have q306 := (fun
     (q264 : ¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) x) =>
     have q300 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q265 q264) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q299 :); (Tropic.Lin.finish
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) true (hnatCast q42) true (Tropic.Pack.spot (Nat.pow 17 2)) (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12))
     (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Lin.plus _ _ _ _ _ q295 _ q300) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q304 :) :); have q307 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q306) q290 :);
     have q310 := (Tropic.Mag.weak _ _ _ _ _ _ q265 _ _ q266 (And.right wx) q307 (Tropic.Mag.rightMark _ _ _ _ q309) :); have q311 := (Tropic.Mag.plus _ _ _ _ q310 _ (@Tropic.Mag.weak _ _ _ _ _ _ q278 x _ q265
     (Classical.byContradiction q306) q290 (@Tropic.Mag.twoMark _ _)) :); have q312 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 17 rfl rfl) q261 q263 _ q311
     (@Tropic.checked _ _ _ 17 rfl rfl) :); have q323 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q312 q313) q322 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q323 q331) :) :); have q334 := (Tropic.Op.impApp _ _
     (@Scale.res_approx _ _) (Classical.byContradiction q333) :); have q335 := (@Iff.mp _ (¬Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)
     (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))) (@Iff.refl _) q334 :); have q341 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 23 (-Scale.R.val (noise m U s (hnatCast q42))) 17 rfl rfl :); have q342 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 5 (Scale.R.val (noise m U s (hnatCast q42))) 17 rfl rfl :); have q343 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 4 (Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 rfl rfl :);
     have q344 := (Tropic.Lin.radd _ _ _ _ q341 _ _ q342 _ _ q343 q340 :); have q346 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 24 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 25 _ 17 rfl rfl) _ _ q343 q345 :);
     have q347 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q344) _ q346 :); have q349 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 26 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 24 _ 17 rfl rfl) _ _ q341 q348 :);
     have q350 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 27 (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val
     (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0))) 17 rfl rfl :); have q351 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 26 (Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) 17 rfl rfl :); have q352 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 8 (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) 17 rfl rfl :);
     have q353 := (Tropic.Op.subRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s
     (hnatCast q255))) (Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) :); have q354 := (Tropic.Lin.radd _ _ _ _ q350 _ _ q351 _ _ q352 q353 :); have q355 := (Tropic.Lin.rzPlus _ _ _
     (Tropic.Lin.rzNeg _ _ _ q349) _ q354 :); have q356 := (Tropic.Lin.ofZero _ _ true (Scale.R.val (noise m U s (hnatCast q42))) _ (Tropic.Lin.rzPlus _ _ _ q347 _ q355) :); have q367 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 25 (Scale.R.val (noise m U s 0)) 17 rfl rfl :); have q368 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val (noise m U s (hnatCast q42))) _ _ _ q367 q366 :);
     have q369 := (Tropic.Lin.plus _ _ _ _ _ q356 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25))) q368 :); have q370 := (@congrArg _ (Hy ℝ) _ _ (HAdd.hAdd (hnatCast q255)) (@hnatCast_one ℝ Real.semiring) :); have q371 := (Eq.trans
     (@hnatCast_add ℝ Real.semiring q255 1) q370 :); have q372 := (@congrArg _ (Scale.R z.G) _ _ Neg.neg (@congrArg _ (Scale.R z.G) _ _ (noise m U s) q371) :); have q373 := (@congrArg _ (Scale.R z.G → Scale.R z.G) _ _ HSub.hSub q372 :);
     have q374 := (@congrArg _ (Scale.R z.G) _ _ (HMul.hMul (Scale.res z.G (hnatCast q42))) (congrFun' q373 (-noise m U s (hnatCast q255))) :); have q377 := (congr (@congrArg _ (Scale.R z.G → Prop) _ _ LE.le q374) q376 :);
     have q378 := (Tropic.Op.leSub ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     (Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) :); have q387 := (Tropic.Op.negRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s
     (hnatCast q255))) :); have q388 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 22 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 19 _ 17 rfl rfl) _ _ q343 q387 :); have q389 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 7 (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255))) 17 rfl rfl :); have q390 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 22 (-Scale.R.val (noise m U s (hnatCast q255))) 17 rfl rfl :); have q391 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 21 (-Scale.R.val (noise m U s (hnatCast q255 + 1))) 17 rfl rfl :); have q392 := (Tropic.Op.subRow
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (-Scale.R.val (noise m U s (hnatCast q255 + 1))) (-Scale.R.val (noise m U s (hnatCast q255))) :);
     have q393 := (Tropic.Lin.radd _ _ _ _ q389 _ _ q390 _ _ q391 q392 :); have q394 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q388) _ q393 :); have q395 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 18 (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (noise m U s (hnatCast q255 + 1))) (Scale.R.val
     (noise m U s (hnatCast q255)))) 17 rfl rfl :); have q396 := (Tropic.spot_intro ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 19 (Scale.R.val (noise m U s (hnatCast q255))) 17 rfl rfl :); have q397 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 20 (Scale.R.val (noise m U s (hnatCast q255 + 1))) 17 rfl rfl :); have q398 := (Tropic.Op.subRow
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255))) :);
     have q399 := (Tropic.Lin.radd _ _ _ _ q395 _ _ q396 _ _ q397 q398 :); have q400 := (Tropic.Op.negRow ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s (hnatCast q255 + 1))) :);
     have q401 := (Tropic.Lin.radd _ _ _ _ q391 _ _ q397 _ _ q343 q400 :); have q402 := (Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q399 _ q401) _ q394 :); have q403 := (Tropic.Lin.ofZero _ _ true (Scale.R.val (-noise m U s
     (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255))) _ q402 :); have q408 := (Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 4
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) 15 rfl rfl :); have q409 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 3 (x + 1) 15 rfl rfl :); have q410 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 5 (hnatCast q42) 15 rfl rfl :);
     have q411 := (Tropic.Lin.radd _ _ _ _ q408 _ _ q409 _ _ q410 q57 :); have q412 := (Tropic.Op.subRow ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (hnatCast q255) :);
     have q413 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) _ _ q410 q412 :); have q414 := (Tropic.Lin.rzPlus _ _ _ q411 _ (Tropic.Lin.rzNeg _ _ _ q413) :);
     have q415 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 2 x 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ q409 rfl :); have q416 := (Tropic.Lin.ofZero _ _ true (hnatCast q255) _
     (Tropic.Lin.rzPlus _ _ _ q415 _ q414) :); have q418 := (Tropic.spot_intro ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 0
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 15 rfl rfl :); have q419 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 1 (hnatCast q255) 15 rfl rfl :); have q422 := (Tropic.checked
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) 15 rfl rfl :); have q427 := (Tropic.Op.ltNot
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q255) (hnatCast q42) :); have q455 := (Tropic.Op.leSub
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q42) (hnatCast q255) :); have q458 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 6
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255)) 15 rfl rfl :); have q461 := (Tropic.spot_intro
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) 2 x 15 rfl rfl :); have q474 := (Tropic.Op.leSub
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255))) :); have q485 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 1 (Scale.R.val (Scale.res z.G (hnatCast q42))) 17 rfl rfl :); have q486 := (Tropic.spot_intro
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) 0 (hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42))) 17 rfl rfl :); have q489 := (Tropic.Lin.radd _ _ _ _ q486 _ _ q485 _ _ q278 q488 :);
     have q512 := (@Scale.R.mod z.G (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)) :); have q523 := (Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _ q343 _ _ q342 q522 :);
     have q524 := (Tropic.Lin.ofZero _ _ false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) _ (Tropic.Lin.rzNeg _ _ _ q523) :);
     have q525 := (Tropic.Lin.ofGood _ _ false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) false _ _ q343 rfl :);
     have q534 := (Tropic.Lin.ofGood _ _ true (Scale.R.val (Scale.res z.G (hnatCast q42))) false _ _ q278 (trop_hnatCast q42) :); have q536 := (Tropic.Lin.ofZero _ _ true (Scale.R.val (Scale.res z.G (hnatCast q42))) _ q489 :);
     have q539 := (fun (q257 : q255 < q42) (q258 : Scale.res z.G (hnatCast q42) * (-noise m U s (hnatCast (q255 + 1)) - -noise m U s (hnatCast q255)) ≤ -noise m U s (hnatCast q42) - -noise m U s (hnatCast 0)) => have q379 := (@Iff.mp
     (Scale.R.val (Scale.res z.G (hnatCast q42) * (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) ≤ Scale.R.val (-noise m U s (hnatCast q42) - -noise m U s 0))
     (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G
     (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))) q378 (Iff.mp (@RTrop.le _ _ _) (Eq.mp q377 q258)) :);
     have q380 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val (noise m U s (hnatCast q42))) _ _ _ q350 q379 :); have q454 := (fun (q428 : ShelfModel.Stage) => have q452 := (fun (q429 : ShelfModel.Sample → ℕ) (q430 : Rep q428 q255 q429) =>
     have q433 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q255 _ q429 (@Transfer.Prog.models_empty q428) q430 :); have q450 := (fun (q431 : ShelfModel.Sample → ℕ) (q432 : Rep q428 q42 q431) =>
     have q434 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ q431 q433 q432 :); have q435 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q434 :); have q449 := (fun (q436 : Reidx q428)
     (q437 : ∀ (i : ShelfModel.Sample), q429 (q436.run i) < q431 (q436.run i)) => have q438 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q255 _ (fun i => q429 (q436.run i)) (@Transfer.Prog.models_empty q436.stage)
     (Rep.reidx q430 q436) :); have q439 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q255) _ q438 :); have q440 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q255) _ (fun i => Nat.cast
     (q429 (q436.run i))) (@Transfer.Prog.models_empty q436.stage) q439 :); have q441 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => q431 (q436.run i)) (@Transfer.Prog.models_empty q436.stage)
     (Rep.reidx q432 q436) :); have q442 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q42) _ q441 :); have q443 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast q42) _ (fun i => Nat.cast
     (q431 (q436.run i))) q440 q442 :); have q444 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q443 :); have q447 := (fun (q445 : ShelfModel.Sample) => have q446 := (@Nat.cast_lt _ _ _ q31 Real.instZeroLEOneClass q198 (q429
     (q436.run q445)) (q431 (q436.run q445)) :); (cast (Eq.symm (propext q446)) (q437 q445) :) :); (Transfer.doneBase q436.stage _ (Transfer.finish _ _ q444 q447) :) :); (Transfer.dischargeProof _ _ _ q257 _ q435 q449 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q428 Type ℕ) q450 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q428 Type ℕ) q452 :) :); have q457 := (fun
     (q426 : ¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true false
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) => have q456 := (@Iff.mpr _
     (Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) q455 (@Tropic.Step.sign_cover _ _ q426) :); (Iff.mp q427
     (Transfer.doneClose _ _ q454) q456 :) :); have q459 := (Tropic.Lin.ofGood _ _ _ (hnatCast q255) _ _ _ q458 (Classical.byContradiction q457) :); have q460 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
     (@Tropic.Lin.ofGood _ _ _ _ _ _ _ q408 q66) (Tropic.Pack.spot (Nat.pow 15 6)) q459 :); have q472 := (fun (q404 : ¬Params.Width z.toParams (hnatCast q255)) => have q406 := (fun
     (q405 : Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v (Params.d z.toParams)) (hnatCast q255)
     (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => q404 (@And.intro _ _ (@trop_hnatCast q255) q405) :); have q424 := (fun
     (q417 : Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (hnatCast q255) (Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })) => have q421 := (Tropic.Mag.weak _ _ _ _ _ _ q419 _ _ q418 q417 (Tropic.Step.cmp_z _ _ _ _ q406) q420 :);
     have q423 := (Tropic.Mag.forceOut _ _ _ _ _ _ q418 _ _ q419 q406 q51 _ q421 q422 :); (Tropic.Mag.finish _ _ q423 :) :); have q425 := (Tropic.Lin.plus _ _ _ _ _ q416 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q418 q424) :); have q465 := (fun (q463 : Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (hnatCast q255)) =>
     have q464 := (Tropic.Step.sign_zero ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (hnatCast q255) (trop_hnatCast q255) q463 :); (Tropic.Step.cmp_z _ _ _ _ q406 q464 :) :);
     have q467 := (fun (q407 : ¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     (hnatCast q255) x) => have q462 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q461 q407) _ q460 :); (Tropic.Lin.finish
     ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 })
     ({ base := 15, env := Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 2
          (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h =>
          Tropic.Step.one { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1
          (fun h => hnatCast q255) fun h => x)) (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 4
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 3 (fun h => x + 1) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1))
     (Tropic.fork { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => hnatCast q42) fun h =>
     Tropic.Op.sub { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (hnatCast q255))) }) true (hnatCast q255) true (Tropic.Pack.spot (Nat.pow 15 1))
     (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q425 _ q462) 0 (@Tropic.checked _ _ _ 15 rfl rfl) q465 :) :);
     have q468 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q467) (Tropic.Step.cmp_z _ _ _ _ q406) :); have q469 := (Tropic.Mag.weak _ _ _ _ _ _ q461 _ _ q418 (And.right wx) q468 q75 :);
     have q470 := (Tropic.Mag.plus _ _ _ _ q469 _ (@Tropic.Mag.weak _ _ _ _ _ _ q419 x _ q461 (Classical.byContradiction q467) (Tropic.Step.cmp_z _ _ _ _ q406) q420) :); have q471 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q406 q51 _ q470 (@Tropic.checked _ _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q471 :) :); have q473 := (@step _ _ _ _ _ qi1 qi2 heard h hs
     (Classical.byContradiction q472) :); have q475 := (@Iff.mp _ (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true
     (Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255))))) q474 (Iff.mp (@RTrop.le _ _ _) q473) :);
     have q476 := (Tropic.Lin.ofGood _ _ _ (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255))) _ _ _ q395 q475 :); have q477 := (Tropic.Lin.plus _ _ _ _ _ q403 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 18))) q476 :); have q479 := (fun (q386 : ¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true false (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s
     (hnatCast q255)))) => Tropic.Lin.finish ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17
     (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) true (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255))) false (Tropic.Pack.spot (Nat.pow 17 7))
     (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.Pack.spot (Nat.pow 17 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.Pack.spot (Nat.pow 17 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7))
     (Tropic.Pack.spot (Nat.pow 17 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 18)))) q477 0 (@Tropic.checked _ _ _ 17 rfl rfl) q386 :); have q538 := (fun
     (q259 : ¬noise m U s (hnatCast q42) ≤ 0) => have q383 := (fun (q382 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (Scale.R.val (noise m U s (hnatCast q42)))) => q259
     (@Iff.mpr _ _ (@RTrop.le _ _ _) q382) :); have q385 := (fun (q339 : ¬Tropic.Promo { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false (Scale.R.val (noise m U s (hnatCast q42))) (Scale.R.val
     (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))) => have q381 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) (@Tropic.Lin.ofNotPromo _ _ _ _ _ _ q352 q339)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 27))) q380 :); (Tropic.Lin.finish ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) true (Scale.R.val (noise m U s (hnatCast q42))) true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 23)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 24)) (Tropic.Pack.spot (Nat.pow 17 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 26)) (Tropic.Pack.spot (Nat.pow 17 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 27)) (Tropic.Pack.spot (Nat.pow 17 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 27)))))
     (Tropic.Lin.plus _ _ _ _ _ q369 _ q381) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q383 :) :); have q482 := (fun (q338 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true false (Scale.R.val
     (Scale.res z.G (hnatCast q42)))) => have q480 := (Tropic.Step.prod_sign ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (Scale.res z.G (hnatCast q42))) (Scale.R.val (-noise m U s
     (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255))) (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) rfl false false q338
     (Classical.byContradiction q479) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q385) q480 :) :); have q484 := (fun
     (q337 : Tropic.Promo { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true (hnatCast q42) (Scale.R.val (Scale.res z.G (hnatCast q42)))) => Tropic.Step.promo_sign _ _ _ _ q337
     (Tropic.Step.sign_cover _ _ q482) :); have q492 := (fun (q336 : ¬Tropic.Promo { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true (hnatCast q42) (hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42)))) => have q487 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q485 q484) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q486 q336) :); have q490 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (hnatCast q42) _ q489) _ q487 :); (Tropic.Lin.finish
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) true (hnatCast q42) true (Tropic.Pack.spot (Nat.pow 17 2)) q278 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
     (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q490 0
     (@Tropic.checked _ _ _ 17 rfl rfl) q304 :) :); have q493 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q492) :); have q494 := (Tropic.Step.cmp_link _
     (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) _ _ q493 q290 :); have q499 := (fun
     (q496 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false (Scale.R.val (noise m U s (hnatCast q42)))) => have q497 := (Tropic.Step.of_zero
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (noise m U s (hnatCast q42))) true q496 :); have q498 := (@Iff.mpr _
     (Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } true true (Scale.R.val (noise m U s (hnatCast q42)))) (@RTrop.le z.G (noise m U s (hnatCast q42)) 0) q497 :); (q259 q498 :) :);
     have q501 := (@Iff.mpr _ (¬Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false (Scale.R.val (noise m U s (hnatCast q42)))) q500 q499 :); have q503 := (fun (q495 : @Not (@Tropic.Cmp
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.v z.G) (Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)))) => @Iff.mp _ (@Not (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v z.G) 1 (@HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0))))) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) q501) (@Iff.mpr _ _ (@Iff.refl _) q495) :);
     have q504 := (Tropic.Mag.weak _ _ _ _ _ _ q266 _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Classical.byContradiction q503) q263 (@Tropic.Mag.rootMark _ _) :); have q505 := (Tropic.Mag.ofUnit _ _ (Scale.v z.G) _
     (@Tropic.Mag.ofMul _ _ _ _ q485 _ _ q389 _ _ q352 rfl (@Tropic.Step.cmp_link _ _ _ _ (@Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q385)) q499)) :); have q506 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit _ _ _ _
     (@Tropic.Mag.negUnit _ _ _ (@Tropic.Mag.ofOne _ _ _ q266))) _ (Tropic.Mag.plus _ _ _ _ q504 _ q505) :); have q508 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q385) :); have q511 := (fun
     (q507 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))) =>
     have q509 := (Tropic.Step.prod_right ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (Scale.res z.G (hnatCast q42))) (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val
     (-noise m U s (hnatCast q255))) (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) rfl q507 :); (Tropic.Step.cmp_link _
     (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) _ _ q508 q499 q509 :) :); have q514 := (Tropic.Mag.weak _ _ _ _ _ _ q389 _ _ q266 q512 q511 q513 :);
     have q515 := (Tropic.Mag.plus _ _ _ _ q514 _ (@Tropic.Mag.weak _ _ _ _ _ _ q342 _ _ q352 q508 q499 q291) :); have q519 := (fun
     (q516 : Tropic.Good { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } false false (Scale.R.val (Scale.res z.G (hnatCast q42)))) => have q517 := (Tropic.Step.prod_left
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (Scale.res z.G (hnatCast q42))) (Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255))) (Scale.R.val
     (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) rfl q516 :); (Tropic.Step.cmp_link _
     (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) _ _ q508 q499 q517 :) :); have q529 := (fun (q521 : @Not (@Tropic.Cmp
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (Scale.R.val (noise m U s (hnatCast q42))))) => have q526 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q342 q521 :);
     have q527 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) q525 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q526 :); (Tropic.Lin.finish
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G
     (hnatCast q42))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) false (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) true
     (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q524 _ q527) 0 (@Tropic.checked _ _ _ 17 rfl rfl)
     (@Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q503) q263) :) :); have q530 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _ q342 (Classical.byContradiction q529) (@Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q503) q263) q291 :); have q533 := (fun
     (q260 : Tropic.Cmp { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Tropic.Step.two { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (Scale.R.val (Scale.res z.G
     (hnatCast q42))) (hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))) => have q520 := (Tropic.Mag.weak _ _ _ _ _ _ q485 _ _ q486 q260 q519 q291 :); have q531 := (Tropic.Mag.plus _ _ _ _ q515 _
     (Tropic.Mag.plus _ _ _ _ q520 _ q530) :); have q532 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) q335 q494 _ (Tropic.Mag.plus _ _ _ _ q506 _ q531)
     (@Tropic.checked _ _ _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q532 :) :); have q535 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 2)) q534 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Lin.ofSmall _ _ true _ true _ _ q486 q533) :); (Tropic.Lin.finish ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) (@Tropic.Basis.mk
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 17 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 13 (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 6 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 2
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 0 (fun h => hnatCast q42 - Scale.R.val (Scale.res z.G (hnatCast q42)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 1 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42))) fun h => hnatCast q42)) (@Tropic.fork
     ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 4 (@Tropic.fork ({ K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }) 3 (fun (x118 : ℕ) => @HSub.hSub (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (noise m U s (hnatCast q42))) (@Scale.R.val z.G 0)) (fun h => Tropic.Step.zero { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 5 (fun h => Scale.R.val (noise m U s (hnatCast q42))) fun h =>
     Tropic.Step.one { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 }))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 9
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 7 (fun h => Scale.R.val (-noise m U s (hnatCast q255 + 1)) - Scale.R.val (-noise m U s (hnatCast q255)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 8 (fun h => Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255)))
     fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) x)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 11
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 10 (fun h => x) fun h => x + 1) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 12 (fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (hnatCast q42) (x + 1)) fun h => z.bar)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 20
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 16 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 14 (fun h => Scale.v z.h)
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 15 (fun h => Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.h)) fun h =>
     Scale.v z.G)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 18 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 17 (fun h =>
     Tropic.Step.cost { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.v z.G)) fun h => Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val
     (noise m U s (hnatCast q255 + 1))) (Scale.R.val (noise m U s (hnatCast q255)))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 19 (fun h => Scale.R.val (noise m U s (hnatCast q255)))
     fun h => Scale.R.val (noise m U s (hnatCast q255 + 1))))) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 23
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 21 (fun h => -Scale.R.val (noise m U s (hnatCast q255 + 1)))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 22 (fun h => -Scale.R.val (noise m U s (hnatCast q255))) fun h => -Scale.R.val (noise m U s (hnatCast q42))))
     (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 25 (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 24 (fun h => -Scale.R.val (noise m U s 0))
     fun h => Scale.R.val (noise m U s 0)) (Tropic.fork { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } 26 (fun h => Scale.R.val (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)) fun h =>
     Tropic.Op.sub { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q48 } (Scale.R.val (Scale.res z.G (hnatCast q42)) * Scale.R.val (-noise m U s (hnatCast q255 + 1) - -noise m U s (hnatCast q255))) (Scale.R.val
     (-noise m U s (hnatCast q42)) - Scale.R.val (-noise m U s 0)))))))) true (Scale.R.val (Scale.res z.G (hnatCast q42))) false (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 0))))) (Tropic.Lin.plus _ _ _ _ _ q536 _ q535) 0 (@Tropic.checked _ _ _ 17 rfl rfl) q482 :) :); (Classical.byContradiction q538 :) :); (@And.casesOn _ _ (fun x => noise m U s (hnatCast q42) ≤ 0) q256 q539 :) :);
     have q542 := (@Exists.casesOn _ _ (fun x => noise m U s (hnatCast q42) ≤ 0) q254 q541 :); have q543 := (@id (Sub.leak (Hom.image (Plates.ev z s (hnatCast q42)) (reach m U (hnatCast q42))) (reach m U (Slot.mu s)) ≤ 0) q542 :);
     have q544 := (Iff.mp (@Sub.leak_eq_zero _ _ _ _ _ _) (le_antisymm q543 (@Sub.leak_nonneg _ _ _ _ _ _)) :); have q545 := (le_trans (@Hom.image_mono _ _ _ _ _ _ _ _ (@Full.vx z m x _ U (@Pages.toSectionPage _ z qi1) h _ q134)) q544 :);
     (Eq.mpr (id q136) (Eq.mpr (id q138) q545) :) :); (@And.casesOn _ _ (fun x_1 => Hom.image (Plates.ev z s x) (reach m U x) ≤ reach m U (Slot.mu s)) q43 q546 :)
   exact @Exists.casesOn _ _ (fun x_1 => Hom.image (Plates.ev z s x) (reach m U x) ≤ reach m U (Slot.mu s)) (Transfer.doneClose _ _ q41) q548)

/-- Integral vertical stability via evaluation at enlarged width. -/
lemma Hear.ver (heard : m.Hear U s) (h : m.Full U) (hs : z.Live s)
    {A} (ok : z.OK A) (cheap : z.d.Mod (z.ht A)) :
    (z.ver s A).image (m.reach U s.mu) ≤ m.reach U s.mu := by
  have p : z.Pass s.mu (s.mu + z.ht A) A := ⟨hs.mu,by (set_option backward.isDefEq.respectTransparency false in
                                                       let q2 := z.toParams
                                                       let q3 := Slot.mu s + Params.ht q2 A
                                                       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                       let q7 := Scale.v (Params.d q2)
                                                       let q8 := Tropic.Step.one q6
                                                       let q11 := Slot.t s * Slot.ell s
                                                       let q12 := Params.slotCap q2
                                                       let q13 := HB.ell (Slot.I s)
                                                       let q14 := Params.floorWide q2
                                                       have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q16 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h =>
                                                                                          Params.ht q2 A) fun h => q11)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Op.sub q6 (Slot.t s) q12) fun h => q12) (Tropic.fork q6 6
                                                                                          (fun h => Slot.t s) (Tropic.fork q6 7 (fun h => q13) fun h => Tropic.Step.cost q6 q12)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9
                                                         (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => q14) (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q14) (Tropic.fork q6 12 (fun h => q7) fun h =>
                                                         Tropic.Step.cost q6 q7))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 q8 q13) fun h => 2) (Tropic.fork q6 16 (fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2)
                                                         (Tropic.fork q6 17 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) }
                                                       have q17 := Tropic.spot_intro q6 q16 2 (Params.ht q2 A) 23 rfl rfl
                                                       have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q16 3 q11 23 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro q6 q16 1 q3 23 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                                                       have q19 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                       have q21 := Tropic.Lin.ofGood _ _ true q11 false _ _ q17 (Params.ht_nonneg q2 A)
                                                       let q25 := Tropic.Step.zero q6
                                                       have q27 := fun (q24 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q25 (Slot.t s)) (Slot.t_pos s)
                                                         (Tropic.Step.of_zero q6 (Slot.t s) true q24)
                                                       have q30 := fun (q28 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q25 q13) (HB.ell_pos (Slot.I s))
                                                         (Tropic.Step.of_zero q6 q13 true q28)
                                                       have q33 := fun (q31 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q25 (Slot.t s)) (Slot.t_pos s)
                                                         (Tropic.Step.sign_cover _ _ q31)
                                                       have q36 := fun (q34 : ¬Tropic.Good q6 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q25 q13) (HB.ell_pos (Slot.I s))
                                                         (Tropic.Step.sign_cover _ _ q34)
                                                       have q37 := Tropic.Step.prod_sign q6 (Slot.t s) q13 q11 rfl false false (Classical.byContradiction q33) (Classical.byContradiction q36)
                                                       have q39 := fun (q23 : Tropic.Good q6 true true q11) => Tropic.Step.prod_nz q6 (Slot.t s) q13 q11 rfl q27 q30 (Tropic.Step.sign_zero _ _ q37 q23)
                                                       have q41 := fun (q10 : ¬Tropic.Promo q6 true q11 q3) => have q20 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q3 23 rfl rfl) q10 :);
                                                         have q22 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q20 :);
                                                         (Tropic.Lin.finish q6 q16 true q11 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro q6 _ 3 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                            (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q22) 0 (@Tropic.checked q6 q16 _ 23 rfl rfl) q39 :)
                                                       have q43 := fun (q9 : ¬Tropic.Good q6 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q41) (Tropic.Step.sign_cover _ _ q9)
                                                       let q46 := Tropic.Step.two q6
                                                       let q47 := q2.toSettings
                                                       have q48 := @Iff.mp _ (¬Tropic.Cmp q6 q46 (Scale.v q47.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                       have q49 := Tropic.Step.cmp_link q6 (Scale.v q47.sharp) (Scale.v q47.G) q8 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q48)
                                                       have q52 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 8 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ q7 q12 (@Tropic.Mag.leftMark q6 _ _ q14 (@Tropic.Mag.rootMark q6 _)))
                                                       let q53 := Scale.v q47.u
                                                       have q54 := @Iff.mp _ (¬Tropic.Cmp q6 q53 q12 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                       have q55 := Tropic.spot_intro q6 q16 8 (Tropic.Step.cost q6 q12) 23 rfl rfl
                                                       have q56 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q12) q14)
                                                       have q57 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q16 5 q12 23 rfl rfl) _ _ q55 (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q54) q56
                                                       have q58 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofMul q6 q16 _ _ (@Tropic.spot_intro q6 q16 6 _ 23 rfl rfl) q13 _
                                                         (@Tropic.spot_intro q6 q16 7 q13 23 rfl rfl) q11 _ (Tropic.spot_intro q6 q16 3 q11 23 rfl rfl) rfl (@Tropic.Step.prod_nz q6 _ q13 q11 rfl q27 q30))) _
                                                         (Tropic.Mag.plus _ _ _ _ q52 _ q57)
                                                       have q59 := Tropic.spot_intro q6 q16 9 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                       have q61 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 14 _ 23 rfl rfl) q13 _
                                                         (Tropic.spot_intro q6 q16 7 q13 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q13))) 2
                                                       have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 15 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                                       have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 16 _ 23 rfl rfl) _ _
                                                         (Tropic.spot_intro q6 q16 15 2 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 17 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q16 _ _
                                                         (@Tropic.spot_intro q6 q16 18 _ 23 rfl rfl) _ _ q59 _ _ (@Tropic.spot_intro q6 q16 17 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))
                                                       have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62) _ q63
                                                       have q67 := fun (q65 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q13)) => @Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q6 q13 q8) (Slot.ell_lt s) (@Iff.mpr _ _
                                                         (@Tropic.Op.leSub q6 q8 q13) (@Tropic.Step.sign_cover q6 _ q65))
                                                       have q68 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q6 q16 14 _ 23 rfl rfl) (Classical.byContradiction q67)
                                                       have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q68 2
                                                       have q70 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q64) _ q69
                                                       have q71 := Tropic.spot_intro q6 q16 16 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                                                       have q72 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                                       have q73 := Tropic.spot_intro q6 q16 18 (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                       have q74 := Tropic.Op.eqSub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                       have q75 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q74 rfl
                                                       have q76 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q73 (Tropic.Step.of_zero _ _ true q75)
                                                       have q80 := fun (q60 : ¬Tropic.Promo q6 true q13 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q59 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                         (Nat.pow 23 16)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q71 q72) _ q77 :);
                                                         (Tropic.Lin.finish q6 q16 true q13 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q6 q16 7 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 23 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 15)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 23 17)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q78) 1
                                                            (@Tropic.checked q6 q16 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q25 q13) (HB.ell_pos (Slot.I s))) :)
                                                       have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
                                                       have q82 := Tropic.Mag.weak _ _ _ q46 _ _ q59 _ _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                         (Tropic.Step.cmp_link _ q46 _ _ q81 q30) q56
                                                       have q83 := Tropic.Mag.plus _ _ _ _ q82 _ (@Tropic.Mag.weak q6 q16 _ q46 q13 _ (Tropic.spot_intro q6 q16 7 q13 23 rfl rfl) _ _ q59 q81 q30 q56)
                                                       have q86 := Tropic.spot_intro q6 q16 4 (Tropic.Op.sub q6 (Slot.t s) q12) 23 rfl rfl
                                                       have q87 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q12)) (Tropic.Op.leSub q6 (Slot.t s) q12) (@And.right _ _ (@And.right _ _ hs))
                                                       have q91 := fun (q84 : ¬Tropic.Promo q6 true (Slot.t s) q12) => have q85 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 5 q12 23 rfl rfl) q84 :);
                                                         have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _
                                                         (Slot.t s) _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ _ _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 4 _ 23 rfl rfl) q12 _
                                                         (Tropic.spot_intro q6 q16 5 q12 23 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q12))) _ q88 :);
                                                         (Tropic.Lin.finish q6 q16 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q16 6 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) q89 0 (@Tropic.checked q6 q16 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q25
                                                         (Slot.t s)) (Slot.t_pos s)) :)
                                                       have q92 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q91)
                                                       have q93 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q16 6 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q16 5 q12 23 rfl rfl) q92 q27 q56
                                                       have q97 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q14 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                       have q98 := @Iff.mp _ (¬Tropic.Cmp q6 q53 q14 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                       have q99 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q16 10 q14 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 11 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q14)
                                                         (Tropic.Step.cmp_z _ _ _ _ q98) q56
                                                       have q100 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q16 _ q14 _ (@Tropic.spot_intro q6 q16 11 _ 23 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ q14 (@Tropic.Mag.rootMark q6 _))) _ q99
                                                       have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl))) _ q100
                                                       have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 q14 23 rfl rfl) q97 q49 _ q101
                                                         (@Tropic.checked q6 q16 _ 23 rfl rfl)
                                                       have q103 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                       have q104 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q16 13 _ 23 rfl rfl) (@Tropic.Mag.leftMark q6 _ q7 q12 (@Tropic.Mag.leftMark q6 _ _ q14 (@Tropic.Mag.rootMark q6 _)))
                                                       have q105 := Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.weak q6 q16 _ q46 q7 _ (Tropic.spot_intro q6 q16 12 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 13 _ 23 rfl rfl)
                                                         (@Tropic.Step.cost_lb q6 q7) (@Tropic.Step.cmp_z q6 q14 q7 q8 q103) q56)
                                                       have q106 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl))) _ q105
                                                       have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q16 12 q7 23 rfl rfl) q103 q49 _ q106
                                                         (@Tropic.checked q6 q16 _ 23 rfl rfl)
                                                       have q113 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q41)
                                                       have q116 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41)
                                                       have q117 := Tropic.Step.prod_nz q6 (Slot.t s) q13 q11 rfl q27 q30
                                                       have q122 := fun (q1 : ¬Params.Width q2 q3) => have q45 := (fun (q4 : Tropic.Cmp q6 q7 q3 q8) => have q44 := (@And.intro (0 ≤ q3) (Scale.Mod (Params.d q2) q3)
                                                         (Classical.byContradiction q43) q4 :); (q1 q44 :) :); have q109 := (fun (q51 : Tropic.Cmp q6 q46 q3 q11) => have q94 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q16 _ q46 q3 _
                                                         (Tropic.spot_intro q6 q16 1 q3 23 rfl rfl) q11 _ (Tropic.spot_intro q6 q16 3 q11 23 rfl rfl) q51 (@Tropic.Step.cmp_link q6 q46 q11 q3 (@Tropic.Step.promo_cmp q6 q11 q3 _
                                                         (Classical.byContradiction q41)) (@Tropic.Step.prod_nz q6 _ q13 q11 rfl q27 q30)) q56) _ q93 :); have q95 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q83 _ q94) :);
                                                         have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q3 23 rfl rfl) q45 q49 _ q95
                                                         (@Tropic.checked q6 q16 _ 23 rfl rfl) :); have q108 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q102) q107 :); (Tropic.Mag.finish _ _ q108 :) :);
                                                         have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q16 3 q11 23 rfl rfl) q109 :); have q115 := (fun (q50 : ¬Tropic.Cmp q6 q46 q3 (Params.ht q2 A)) =>
                                                         have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))
                                                         (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q50) :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q3 _ q18) _ q111 :); (Tropic.Lin.finish q6 q16 true q3 true
                                                         (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q16 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
                                                         (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 23 2))))) q112 0 (@Tropic.checked q6 q16 _ 23 rfl rfl) q113 :) :); have q118 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q115)
                                                         (Tropic.Step.cmp_link _ q46 _ _ q116 q117) :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q6 q16 0 q8 23 rfl rfl) cheap q118 (Tropic.Mag.rootMark q6 q7) :);
                                                         have q120 := (Tropic.Mag.plus _ _ _ _ q119 _ (@Tropic.Mag.weak q6 q16 q7 q46 q3 _ (Tropic.spot_intro q6 q16 1 q3 23 rfl rfl) _ _ q17 (Classical.byContradiction q115)
                                                         (Tropic.Step.cmp_link _ q46 _ _ q116 q117) (@Tropic.Mag.twoMark q6 q7)) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _
                                                         (@Tropic.spot_intro _ _ 1 q3 23 rfl rfl) q45 q49 _ q120 (@Tropic.checked q6 q16 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q121 :)
                                                       exact Classical.byContradiction q122),ok,by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    let q2 := z.toSettings
                                                                                                    let q3 := Scale.v q2.sharp
                                                                                                    let q4 := Slot.mu s + Params.ht z.toParams A
                                                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                    let q7 := q4 - q4
                                                                                                    let q8 := max q7 0
                                                                                                    let q9 := Tropic.Op.sub q6 q8 q7
                                                                                                    let q10 := Tropic.Step.zero q6
                                                                                                    let q11 := Tropic.Op.sub q6 q8 q10
                                                                                                    let q12 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q4)
                                                                                                                                       fun h => q9)) (Tropic.fork q6 3 (fun h => q8) (Tropic.fork q6 4 (fun h => q11) fun h => q10)) }
                                                                                                    have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 1 q4 13 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q6 q12 1 q4 13 rfl rfl) (Tropic.Op.subRow q6 q4 q4)
                                                                                                    have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q12 2 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q12 0 q7 13 rfl rfl) _ _
                                                                                                      (Tropic.spot_intro q6 q12 3 q8 13 rfl rfl) (Tropic.Op.subRow q6 q8 q7)
                                                                                                    have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                                                    let q18 := Tropic.Step.one q6
                                                                                                    let q20 := q2.bar
                                                                                                    have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q20 q18) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                                                    have q22 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q20 q18 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q21)
                                                                                                    have q25 := Tropic.Lin.rzPlus _ _ _ q13 _ (@Tropic.Lin.rzPlus q6 q12 _ (@Tropic.Lin.rzNeg q6 q12 _ q14) _ (@Tropic.Lin.radd q6 q12 q11 _
                                                                                                      (@Tropic.spot_intro q6 q12 4 q11 13 rfl rfl) q10 _ (@Tropic.spot_intro q6 q12 5 q10 13 rfl rfl) q8 _
                                                                                                      (Tropic.spot_intro q6 q12 3 q8 13 rfl rfl) (@Tropic.Op.subRow q6 q8 q10)))
                                                                                                    have q26 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q10)
                                                                                                    have q27 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q6 q12 5 q10 13 rfl rfl) q26
                                                                                                    have q36 := fun (q24 : ¬Tropic.Good q6 false false q9) => have q28 := (Tropic.Step.of_zero _ q11 true (Tropic.Op.maxComp q6 q7 q10 q24) :);
                                                                                                      have q29 := (Tropic.Lin.ofGood q6 q12 true q9 true q11 (Tropic.Pack.spot (Nat.pow 13 4))
                                                                                                      (Tropic.spot_intro q6 q12 4 q11 13 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus q6 q12 true q9 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 13 5))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q29 :); have q31 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                      (Tropic.Lin.ofZero _ _ true q9 _ q25) _ q30 :); have q34 := (fun (q32 : Tropic.Good q6 true true q9) =>
                                                                                                      have q33 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxX q6 q7 q10) q32 :); (q24 q33 :) :);
                                                                                                      (Tropic.Lin.finish q6 q12 true q9 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q12 2 q9 13 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1)))
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 4))))) q31 0 (@Tropic.checked q6 q12 _ 13 rfl rfl) q34 :)
                                                                                                    have q42 := fun (q1 : ¬AlmostLE q3 q4 q4) => have q19 := (fun (q17 : ¬Tropic.Cmp q6 q3 q18 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :);
                                                                                                      have q23 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q19) q22 :); have q38 := (fun (q16 : Tropic.Cmp q6
                                                                                                      (Tropic.Step.two q6) q8 q9) => Tropic.Step.cmp_link _ _ _ _ q16 q23 (Classical.byContradiction q36) :);
                                                                                                      have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q12 2 q9 13 rfl rfl) q38 :);
                                                                                                      have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q8 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q39 :);
                                                                                                      (Tropic.Lin.finish q6 q12 false q8 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                         (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap
                                                                                                         (Tropic.Pack.spot (Nat.pow 13 2)))) q40 0 (@Tropic.checked q6 q12 _ 13 rfl rfl) q23 :)
                                                                                                    exact Classical.byContradiction q42)⟩
  have e := z.ev_vx hs p
  rw [z.ev_self hs,Hom.comp_id] at e
  rw [← e,Hom.image_comp]
  exact (Hom.image_mono _ (h.vx p)).trans (heard.ev h hs p.right)

end Marquee
end OAI.NumberTheory.RankCircuits.Square
