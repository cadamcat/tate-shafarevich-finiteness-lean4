-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Inlet
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake

@[expose] public section
noncomputable section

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
variable (hp : z.Has p) (hs : z.Live s)

include hp hs

lemma extra_plain {x j} (hx : z.Width x) (m : z.Digits p j x)
    (l : z.G.res (s.t*p.log) < z.G.res x) :
    ∃ h, 0 < h ∧ ∃ d : z.Pulse p, z.Plays d h ∧
      z.ballast j ◃ z.plain s ≤ z.gust d ◃ z.plain s := by
  let a := (x - s.t*p.log) / s.b
  have pos : 0 < z.G.res a := by unfold a; (set_option backward.isDefEq.respectTransparency false in
                                            rename_i qi1 _
                                            let q2 := z.toParams
                                            let q3 := q2.toSettings
                                            let q4 := q3.G
                                            let q5 := Slot.t s * HPrime.log p
                                            let q6 := x - q5
                                            let q7 := q6 / Slot.b s
                                            let q8 := Scale.res q4 q7
                                            have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                            let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                            let q12 := Scale.v q4
                                            let q13 := Tropic.Step.one q11
                                            let q15 := Scale.R.val (Scale.res q4 q5)
                                            let q16 := q5 - q15
                                            let q18 := Scale.R.val (Scale.res q4 x)
                                            let q19 := Tropic.Op.sub q11 q15 q18
                                            let q21 := slotCap q2
                                            let q22 := floorWide q2
                                            let q23 := Scale.v (d q2)
                                            let q24 := q3.bar
                                            let q25 := Scale.v q3.h
                                            let q26 := HB.b (Slot.I s)
                                            let q27 := Tropic.Op.sub q11 q26 q21
                                            let q28 := HB.a (Slot.I s)
                                            let q29 := Tropic.Op.sub q11 q18 q15
                                            let q30 := x - q18
                                            let q31 := Scale.R.val q8
                                            let q32 := q7 - q31
                                            let q33 := Tropic.Op.inv q11 q26
                                            have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                            let q35 := Tropic.Op.inv q11 2
                                            let q36 := (Slot.a s)⁻¹
                                            let q37 : (Tropic.Basis q11) := { base := 31, env := Tropic.fork q11 18 (Tropic.fork q11 8 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q5) (Tropic.fork q11 2
                                                                                (fun h => Slot.t s) fun h => HPrime.log p)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 q21) fun h => q21) (Tropic.fork q11 6 (fun h =>
                                                                                q22) (Tropic.fork q11 7 (fun h => Tropic.Step.cost q11 q22) fun h => q23)))) (Tropic.fork q11 13 (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h =>
                                                                                Tropic.Step.cost q11 q23) fun h => q24) (Tropic.fork q11 11 (fun h => q25) (Tropic.fork q11 12 (fun h => Tropic.Step.cost q11 q25) fun h => q12)))
                                                                                (Tropic.fork q11 15 (Tropic.fork q11 14 (fun h => Tropic.Step.cost q11 q12) fun h => q16) (Tropic.fork q11 16 (fun h => q19) (Tropic.fork q11 17 (fun h => q27)
                                                                                fun h => q26))))) (Tropic.fork q11 28 (Tropic.fork q11 23 (Tropic.fork q11 20 (Tropic.fork q11 19 (fun h => Tropic.Op.sub q11 q26 q28) fun h => q28)
                                              (Tropic.fork q11 21 (fun h => x) (Tropic.fork q11 22 (fun h => q29) fun h => q15))) (Tropic.fork q11 25 (Tropic.fork q11 24 (fun h => q18) fun h => q30) (Tropic.fork q11 26 (fun h => q6)
                                              (Tropic.fork q11 27 (fun h => q32) fun h => q31)))) (Tropic.fork q11 33 (Tropic.fork q11 30 (Tropic.fork q11 29 (fun h => q7) fun h => q33) (Tropic.fork q11 31 (fun h => 2 * Slot.a s)
                                              (Tropic.fork q11 32 (fun h => Tropic.Op.sub q11 q26 (2 * Slot.a s)) fun h => 1 / 2))) (Tropic.fork q11 35 (Tropic.fork q11 34 (fun h => q35) fun h => Tropic.Op.sub q11 (1 / 2) (HPrime.log p))
                                              (Tropic.fork q11 36 (fun h => q36) (Tropic.fork q11 37 (fun h => Tropic.Op.sub q11 q36 q21) fun h => Tropic.Op.sub q11 (Slot.t s) q21))))) }
                                            have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q37 15 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 23 q15 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 1 q5 31 rfl rfl)
                                              (Tropic.Op.subRow q11 q5 q15)
                                            have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 24 q18 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl)
                                              (Tropic.Op.subRow q11 x q18)
                                            have q40 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzNeg _ _ _ q39)
                                            have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 _ _ (@Tropic.Lin.radd q11 _ q19 _ (@Tropic.spot_intro q11 _ 16 q19 31 rfl rfl) q18 _ (@Tropic.spot_intro q11 _ 24 q18 31 rfl rfl) q15 _
                                              (@Tropic.spot_intro q11 _ 23 q15 31 rfl rfl) (@Tropic.Op.subRow q11 q15 q18)) _ (@Tropic.Lin.radd q11 _ q6 _ (@Tropic.spot_intro q11 _ 26 q6 31 rfl rfl) q5 _
                                              (@Tropic.spot_intro q11 _ 1 q5 31 rfl rfl) x _ (@Tropic.spot_intro q11 _ 21 x 31 rfl rfl) (@Tropic.Op.subRow q11 x q5))) _ q40
                                            let q62 := Scale.v q3.u
                                            have q63 := @Iff.mp _ (¬Tropic.Cmp q11 q62 q24 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                            let q64 := Scale.v q3.r
                                            have q65 := Tropic.Step.cmp_link q11 q64 q24 q13 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q63)
                                            have q66 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q23 q64) q25) q12)
                                            have q67 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q66)
                                            have q68 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                              (Tropic.Step.cmp_z _ _ _ _ q63) (Tropic.Mag.rightMark _ _ _ _ q67)
                                            have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d q2))) q65 _ q68 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q70 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                            have q71 := @Iff.mp _ (¬Tropic.Cmp q11 q64 q25 q13) (@Iff.refl _) (And.left (And.right q70))
                                            have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofOne q11 q37 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl))) _ (@Tropic.Mag.plus q11 q37 _ _
                                              (@Tropic.Mag.marked q11 q37 _ q25 _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q25 (Tropic.Mag.leftMark _ _ _ _ q66))) _ (@Tropic.Mag.weak q11 q37 _ _ q25 _
                                              (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q25) (@Tropic.Step.cmp_z q11 q64 q25 q13 q71)
                                              (@Tropic.Mag.twoMark q11 _)))
                                            have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) q71 q65 _ q72 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q74 := @Iff.mp _ (¬Tropic.Cmp q11 q25 q12 q13) (@Iff.refl _) (@And.right _ _ (And.right q70))
                                            let q75 := Tropic.Step.two q11
                                            have q76 := Tropic.spot_intro q11 q37 14 (Tropic.Step.cost q11 q12) 31 rfl rfl
                                            have q77 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q23 q64) q25) q12)
                                            have q78 := Tropic.Mag.weak _ _ _ q75 _ _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q74) q77
                                            have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q37 _ q12 _ (@Tropic.spot_intro q11 q37 14 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q12 q66)) _ q78
                                            have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofOne q11 q37 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl))) _ q79
                                            have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (And.right q70))) q65 _ q80 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q82 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q73) q81
                                            have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q37 _ (@Tropic.Lin.radd q11 q37 q29 _ (Tropic.spot_intro q11 q37 22 q29 31 rfl rfl) q15 _
                                              (Tropic.spot_intro q11 q37 23 q15 31 rfl rfl) q18 _ (Tropic.spot_intro q11 q37 24 q18 31 rfl rfl) (@Tropic.Op.subRow q11 q18 q15))) _ (@Tropic.Lin.rzNeg q11 q37 _ (@Tropic.Lin.radd q11 q37 q19 _
                                              (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) q18 _ (Tropic.spot_intro q11 q37 24 q18 31 rfl rfl) q15 _ (Tropic.spot_intro q11 q37 23 q15 31 rfl rfl) (@Tropic.Op.subRow q11 q15 q18)))
                                            have q93 := fun (q91 : Tropic.Good q11 true true q29) => Iff.mp (Tropic.Op.ltNot q11 q15 q18) (@Iff.mp _ _ (@RTrop.lt q4 _ _) l) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q18 q15) q91)
                                            have q95 := fun (q87 : ¬Tropic.Promo q11 false q29 q19) => have q89 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) q87 :);
                                              have q90 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q88) (Tropic.Pack.spot (Nat.pow 31 16)) q89 :);
                                              (Tropic.Lin.finish q11 q37 true q29 true (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.spot_intro q11 q37 22 q29 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 24))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))))) (Tropic.Pack.spot (Nat.pow 31 16))) q90 0
                                                 (@Tropic.checked q11 q37 _ 31 rfl rfl) q93 :)
                                            have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                                            have q100 := fun (q97 : Tropic.Good q11 false false q29) => have q98 := (@Iff.mpr _ (Tropic.Good q11 true true q29) (Tropic.Op.leSub q11 q18 q15) (Tropic.Step.of_zero _ _ true q97) :);
                                              (Iff.mp (Tropic.Op.ltNot q11 q15 q18) (Iff.mp (@RTrop.lt q4 _ _) l) q98 :)
                                            have q105 := fun (q103 : q15 = q18) => Tropic.Step.cmp_link _ q75 _ _ q96 q100 (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q15 q18) q103)
                                            have q106 := Tropic.Op.impApp _ _ (@Scale.R.gap q4 _ _) (Iff.mpr (@Iff.refl _) q105)
                                            have q108 := fun (q102 : ¬Tropic.Cmp q11 q12 q13 q19) => @Iff.mp _ (¬¬Grow q12 1 (q15 - q18)) (@Iff.refl _) q106 (@Iff.mpr _ _ (@Iff.refl _) q102)
                                            have q109 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) (Classical.byContradiction q108) q65
                                              (Tropic.Mag.rootMark q11 q12)
                                            have q117 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q95)
                                            have q124 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q11 q37 _ (@Tropic.Lin.radd q11 q37 _ _ (@Tropic.spot_intro q11 q37 19 _ 31 rfl rfl) q28 _
                                              (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q26 _ (@Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) (@Tropic.Op.subRow q11 q26 q28)))
                                            have q126 := Tropic.spot_intro q11 q37 19 (Tropic.Op.sub q11 q26 q28) 31 rfl rfl
                                            have q129 := fun (q127 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q26 q28)) => Iff.mp (Tropic.Op.ltNot q11 q28 q26) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q26 q28)
                                              (@Tropic.Step.sign_cover q11 _ q127))
                                            have q130 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ q126 (Classical.byContradiction q129)
                                            have q133 := fun (q123 : ¬Tropic.Promo q11 true q28 q26) => have q125 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) q123 :);
                                              have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))) q125 (Tropic.Pack.spot (Nat.pow 31 19)) q130 :);
                                              (Tropic.Lin.finish q11 q37 true q28 true (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 18))) (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Lin.plus _ _ _ _ _ q124 _ q131) 0 (@Tropic.checked q11 q37 _ 31 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 _ q28)
                                              (@HB.a_pos _)) :)
                                            have q134 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q133)
                                            let q136 := Tropic.Step.zero q11
                                            have q140 := fun (q135 : Tropic.Good q11 false false q28) => have q137 := (Iff.mpr (Tropic.Step.inv_good q11 q28 q36 rfl false false) q135 :); have q138 := (Iff.mp
                                              (Tropic.Step.inv_good q11 q28 q36 rfl true true) (Tropic.Step.of_zero q11 q36 true q137) :);
                                              (@Iff.mp (0 < q28) (¬Tropic.Good q11 true true q28) (Tropic.Op.ltNot q11 q136 q28) (HB.a_pos (Slot.I s)) q138 :)
                                            have q142 := fun (q122 : Tropic.Good q11 false false q33) => Tropic.Step.cmp_link _ q75 _ _ q134 q140 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q26 q33 rfl _ _) q122)
                                            have q148 := fun (q146 : ¬Tropic.Good q11 true false q33) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q133) (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q26 q33 rfl _ _)
                                              (@Tropic.Step.sign_cover q11 q33 q146))
                                            have q156 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q21) q22) q23) q64) q25)
                                            have q157 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q156)
                                            have q158 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q157)
                                            have q159 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) (Classical.byContradiction q108) q65
                                              (Tropic.Mag.leftMark _ _ _ _ q158)
                                            have q160 := Tropic.Mag.plus _ _ _ _ q159 _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofInv q11 q37 q26 _ (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) q33 _
                                              (@Tropic.spot_intro q11 q37 30 q33 31 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q75 q28 q26 q134 q140)))
                                            have q163 := @Iff.mp _ (¬Tropic.Cmp q11 q62 q21 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                            have q164 := Tropic.spot_intro q11 q37 4 (Tropic.Step.cost q11 q21) 31 rfl rfl
                                            have q165 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q21) q22) q23) q64) q25)
                                            have q166 := Tropic.Mag.weak _ _ _ q75 _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q11 q21) (Tropic.Step.cmp_z _ _ _ _ q163) q165
                                            have q169 := Tropic.spot_intro q11 q37 31 (2 * Slot.a s) 31 rfl rfl
                                            have q170 := Tropic.Op.scaleMul q11 2 q28 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q11 2)
                                            have q171 := Tropic.Lin.rscale _ _ _ _ q169 _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) _ _ q170
                                            have q172 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q171) _ (@Tropic.Lin.radd q11 q37 _ _ (@Tropic.spot_intro q11 q37 32 _ 31 rfl rfl) _ _ q169 q26 _
                                              (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) (@Tropic.Op.subRow q11 q26 _))
                                            have q175 := Tropic.spot_intro q11 q37 32 (Tropic.Op.sub q11 q26 (2 * Slot.a s)) 31 rfl rfl
                                            have q176 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q26 (2 * Slot.a s))) (Tropic.Op.leSub q11 q26 (2 * Slot.a s)) (b_le s)
                                            have q179 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q133)
                                            have q181 := fun (q168 : ¬Tropic.Cmp q11 q75 q26 q28) => have q173 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q168 :);
                                              have q174 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) q173 2 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q174 (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 32))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q175 q176) :); have q178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q172) _ q177 :);
                                              (Tropic.Lin.finish q11 q37 true q26 true (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 20)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                 (Nat.pow 31 32)) (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 20))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32))))) q178 0 (@Tropic.checked q11 q37 _ 31 rfl rfl) q179 :)
                                            have q182 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) (Classical.byContradiction q181)
                                              (Tropic.Step.cmp_link _ q75 _ _ q134 q140) q165
                                            have q184 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q37 17 q27 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl)
                                              (Tropic.Op.subRow q11 q26 q21)
                                            have q185 := Tropic.Lin.rzPlus _ _ _ q184 _ (@Tropic.Lin.rzNeg q11 q37 _ (@Tropic.Lin.radd q11 q37 _ _ q126 q28 _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q26 _
                                              (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) (@Tropic.Op.subRow q11 q26 q28)))
                                            have q188 := @Iff.mp _ (Tropic.Good q11 true true q27) (Tropic.Op.leSub q11 q26 q21) (@And.left _ _ hs)
                                            have q189 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q11 q37 17 q27 31 rfl rfl) q188
                                            have q190 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) q189 (Tropic.Pack.spot (Nat.pow 31 19)) q130
                                            have q192 := fun (q183 : ¬Tropic.Promo q11 true q28 q21) => have q186 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) q183 :);
                                              have q187 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q185) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q186 :);
                                              (Tropic.Lin.finish q11 q37 true q28 true (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Lin.plus _ _ _ _ _ q187 _ q190) 0
                                                 (@Tropic.checked q11 q37 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q136 q28) (HB.a_pos (Slot.I s))) :)
                                            have q193 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q192)
                                            have q194 := Tropic.Mag.weak _ _ _ q75 _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) q193 q140 q165
                                            have q199 := @Iff.mp _ (¬Tropic.Cmp q11 q21 q22 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                            have q200 := @Iff.mp _ (¬Tropic.Cmp q11 q62 q22 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                            have q201 := Tropic.Mag.weak _ _ _ q75 _ _ (Tropic.spot_intro q11 q37 6 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 7 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q22)
                                              (Tropic.Step.cmp_z _ _ _ _ q200) q165
                                            have q202 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q37 _ q22 _ (@Tropic.spot_intro q11 q37 7 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q157))) _ q201
                                            have q203 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofOne q11 q37 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl))) _ q202
                                            have q204 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 6 q22 31 rfl rfl) q199 q65 _ q203 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q205 := @Iff.mp _ (¬Tropic.Cmp q11 q22 q23 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                            have q206 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofOne q11 q37 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl))) _ (@Tropic.Mag.plus q11 q37 _ _
                                              (@Tropic.Mag.marked q11 q37 _ q23 _ (@Tropic.spot_intro q11 q37 9 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q23 q157)) _ (@Tropic.Mag.weak q11 q37 _ q75 q23 _
                                              (Tropic.spot_intro q11 q37 8 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 9 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q23) (@Tropic.Step.cmp_z q11 q22 q23 q13 q205) q165))
                                            have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 8 q23 31 rfl rfl) q205 q65 _ q206 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q209 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d q2))) q65 _ (@Tropic.Mag.weak q11 q37 _ q64 q24 _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                              (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.rightMark q11 _ _ q64 (Tropic.Mag.leftMark _ _ _ _ q156))) (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q210 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofOne q11 q37 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl))) _ (@Tropic.Mag.plus q11 q37 _ _
                                              (@Tropic.Mag.marked q11 q37 _ q25 _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 _ _ q25 q156)) _ (@Tropic.Mag.weak q11 q37 _ q75 q25 _
                                              (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q25) (@Tropic.Step.cmp_z q11 q64 q25 q13 q71) q165))
                                            have q211 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) q71 q65 _ q210 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q213 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) q74 q65 _ (@Tropic.Mag.plus q11 q37 _ _
                                              (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofOne q11 q37 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl))) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q12 _ q76
                                              (Tropic.Mag.leftMark _ _ _ _ q158)) _ (@Tropic.Mag.weak q11 q37 _ q75 q12 _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q11 q12)
                                              (Tropic.Step.cmp_z _ _ _ _ q74) q165))) (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            let q218 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q23) q64) q25
                                            have q219 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q218 q21) q22)
                                            have q220 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q219)
                                            have q221 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q220)
                                            have q224 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 30 q33 31 rfl rfl) rfl (Tropic.Step.cmp_link _ q75 _ _ q134 q140)
                                            have q225 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q11 (Tropic.Mag.join q11 q218 q21) q22) _ (Tropic.Mag.negUnit _ _ _ q224)
                                            have q228 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q11 q37 _ (@Tropic.Lin.rzNeg q11 q37 _ q184) _ (@Tropic.Lin.radd q11 q37 _ _ (@Tropic.spot_intro q11 q37 37 _ 31 rfl rfl) q21 _
                                              (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) q36 _ (Tropic.spot_intro q11 q37 36 q36 31 rfl rfl) (@Tropic.Op.subRow q11 q36 q21))) _ q172
                                            have q232 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 36 q36 31 rfl rfl) rfl q140
                                            have q233 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q218 _ q64 (@Tropic.Mag.leftMark q11 q218 _ q25 (@Tropic.Mag.rootMark q11 q218)))
                                            have q240 := fun (q238 : Tropic.Good q11 false false q36) => @Iff.mp (0 < q28) (¬Tropic.Good q11 true true q28) (Tropic.Op.ltNot q11 q136 q28) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                              (Tropic.Step.inv_good q11 q28 q36 rfl true true) (@Tropic.Step.of_zero q11 q36 _ q238))
                                            have q243 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzNeg q11 q37 _ (@Tropic.Lin.radd q11 q37 q6 _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q5 _
                                              (Tropic.spot_intro q11 q37 1 q5 31 rfl rfl) x _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) (@Tropic.Op.subRow q11 x q5)))
                                            have q247 := fun (q245 : ¬Tropic.Good q11 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q11 true true (Slot.t s)) (Tropic.Op.ltNot q11 q136 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.sign_cover _ _ q245)
                                            have q250 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q11 q13 2) (Tropic.Op.oneRow q11)
                                            have q251 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q37 33 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 34 q35 31 rfl rfl) _ _ q250
                                            have q252 := Tropic.Lin.rzPlus _ _ _ q251 _ (@Tropic.Lin.radd q11 q37 _ _ (@Tropic.spot_intro q11 q37 35 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 3 _ 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 33 (1 / 2) 31 rfl rfl) (@Tropic.Op.subRow q11 _ _))
                                            have q253 := Tropic.spot_intro q11 q37 3 (HPrime.log p) 31 rfl rfl
                                            have q254 := Tropic.spot_intro q11 q37 35 (Tropic.Op.sub q11 (1 / 2) (HPrime.log p)) 31 rfl rfl
                                            have q255 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q11 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                            have q258 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                            have q260 := fun (q249 : ¬Tropic.Promo q11 true q35 (HPrime.log p)) => have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))
                                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q253 q249) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35))) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q254 q255) :); have q257 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q35 _ q252) _ q256 :); (Tropic.Lin.finish q11 q37 true q35 true (Tropic.Pack.spot (Nat.pow 31 34)) (Tropic.spot_intro q11 q37 34 q35 31 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                    (Tropic.Pack.spot (Nat.pow 31 34)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 35)) (Tropic.Pack.spot
                                                                                                    (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35))))) q257 0 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                                                                                    (Tropic.Op.scalePos _ _ _ _ q258) :)
                                            have q262 := fun (q248 : ¬Tropic.Good q11 true false (HPrime.log p)) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q260) (Tropic.Step.sign_cover _ _ q248)
                                            have q263 := Tropic.Step.prod_sign q11 (Slot.t s) (HPrime.log p) q5 rfl false false (Classical.byContradiction q247) (Classical.byContradiction q262)
                                            have q264 := Tropic.Lin.ofGood _ _ _ q6 false _ _ (Tropic.spot_intro q11 q37 1 q5 31 rfl rfl) q263
                                            have q274 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                              (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.rightMark q11 q218 _ q64 (@Tropic.Mag.leftMark q11 q218 _ q25 (@Tropic.Mag.rootMark q11 q218)))
                                            have q275 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d q2))) q65 _ q274 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q276 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl)
                                            have q277 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q218 _ q25 (@Tropic.Mag.rootMark q11 q218))
                                            have q278 := Tropic.Mag.plus _ _ _ _ q277 _ (@Tropic.Mag.weak q11 q37 q218 q75 q25 _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl)
                                              (@Tropic.Step.cost_lb q11 q25) (@Tropic.Step.cmp_z q11 q64 q25 q13 q71) (Tropic.Mag.twoMark q11 q218))
                                            have q279 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q218 _ q276) _ q278
                                            have q280 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) q71 q65 _ q279 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q282 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q218 _ q64 (@Tropic.Mag.leftMark q11 q218 _ q25 (@Tropic.Mag.rootMark q11 q218)))
                                            have q283 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q76 q282) _ (@Tropic.Mag.weak q11 q37 q218 q75 q12 _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) _ _ q76
                                              (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q11 q218))
                                            have q284 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q218 _ q276) _ q283
                                            have q285 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) q74 q65 _ q284 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q290 := Tropic.spot_intro q11 q37 37 (Tropic.Op.sub q11 q36 q21) 31 rfl rfl
                                            have q291 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 q36 q21)) (Tropic.Op.leSub q11 q36 q21) (@And.left _ _ (@And.right _ _ hs))
                                            have q292 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 37))) (Tropic.Lin.ofGood _ _ _ q36 _ _ _ q290 q291) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32)))
                                              (@Tropic.Lin.ofGood q11 q37 _ q36 _ _ _ q175 q176)
                                            have q296 := fun (q294 : Tropic.Good q11 true true q36) => @Iff.mp (0 < q28) (¬Tropic.Good q11 true true q28) (Tropic.Op.ltNot q11 q136 q28) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                              (Tropic.Step.inv_good q11 q28 q36 rfl true true) q294)
                                            have q299 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q218 q21) q22)
                                            have q305 := fun (q303 : ¬Tropic.Good q11 true false q36) => @Iff.mp (0 < q28) (¬Tropic.Good q11 true true q28) (Tropic.Op.ltNot q11 q136 q28) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                              (Tropic.Step.inv_good q11 q28 q36 rfl true true) (@Tropic.Step.sign_cover q11 q36 q303))
                                            have q306 := Iff.mp (Tropic.Step.inv_good q11 q28 q36 rfl true false) (Classical.byContradiction q305)
                                            have q307 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q306
                                            have q308 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ q126 (Classical.byContradiction q129)
                                            have q309 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 20)) q307 (Tropic.Pack.spot (Nat.pow 31 19)) q308
                                            have q323 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d q2))) q65 _ (@Tropic.Mag.weak q11 q37 _ q64 q24 _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                              (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.rightMark q11 _ _ q64 (Tropic.Mag.leftMark _ _ _ _ q220))) (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q324 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q25 _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl)
                                              (@Tropic.Mag.rightMark q11 _ _ q25 q220)) _ (@Tropic.Mag.weak q11 q37 _ q75 q25 _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl)
                                              (@Tropic.Step.cost_lb q11 q25) (@Tropic.Step.cmp_z q11 q64 q25 q13 q71) q299))
                                            have q325 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) q71 q65 _ q324 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q327 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q12 _ q76 (@Tropic.Mag.leftMark q11 _ q12 q23 q221)) _
                                              (@Tropic.Mag.weak q11 q37 _ q75 q12 _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q11 q12) (Tropic.Step.cmp_z _ _ _ _ q74) q299))
                                            have q328 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) q74 q65 _ q327 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q329 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q22 _ (@Tropic.spot_intro q11 q37 7 _ 31 rfl rfl)
                                              (@Tropic.Mag.rightMark q11 _ _ q22 q219)) _ (@Tropic.Mag.weak q11 q37 _ q75 q22 _ (Tropic.spot_intro q11 q37 6 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 7 _ 31 rfl rfl)
                                              (Tropic.Step.cost_lb q11 q22) (Tropic.Step.cmp_z _ _ _ _ q200) q299))
                                            have q330 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 6 q22 31 rfl rfl) q199 q65 _ q329 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q332 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q23 _ (@Tropic.spot_intro q11 q37 9 _ 31 rfl rfl)
                                              (Tropic.Mag.rightMark _ _ _ _ q221)) _ (@Tropic.Mag.weak q11 q37 _ q75 q23 _ (Tropic.spot_intro q11 q37 8 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 9 _ 31 rfl rfl)
                                              (@Tropic.Step.cost_lb q11 q23) (@Tropic.Step.cmp_z q11 q22 q23 q13 q205) q299))
                                            have q333 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 8 q23 31 rfl rfl) q205 q65 _ q332 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q365 := Tropic.spot_intro q11 q37 2 (Slot.t s) 31 rfl rfl
                                            have q368 := fun (q366 : Tropic.Good q11 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q11 true true (Slot.t s)) (Tropic.Op.ltNot q11 q136 (Slot.t s)) (Slot.t_pos s)
                                              (Tropic.Step.of_zero q11 (Slot.t s) true q366)
                                            have q369 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q260)
                                            have q372 := fun (q370 : Tropic.Good q11 false false q35) => Tropic.Op.scalePos _ _ _ _ q258 (Tropic.Step.of_zero _ _ true q370)
                                            have q373 := Tropic.Step.prod_nz q11 (Slot.t s) (HPrime.log p) q5 rfl q368 (Tropic.Step.cmp_link _ q75 _ _ q369 q372)
                                            have q374 := Tropic.Mag.ofMul _ _ _ _ q365 _ _ q253 _ _ (Tropic.spot_intro q11 q37 1 q5 31 rfl rfl) rfl q373
                                            have q375 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11
                                              (Tropic.Mag.join q11 q12 q62) q21) q22) q23) q64) q25) _ q374
                                            have q376 := Tropic.Mag.rootMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q62) q21) q22) q23) q64) q25)
                                            have q377 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q376)
                                            have q378 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q377)
                                            have q379 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q378)
                                            have q380 := Tropic.Mag.weak _ _ _ _ _ _ q253 _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q75 _ _ q369 q372) q379
                                            have q383 := Tropic.spot_intro q11 q37 38 (Tropic.Op.sub q11 (Slot.t s) q21) 31 rfl rfl
                                            have q384 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (Slot.t s) q21)) (Tropic.Op.leSub q11 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ hs))
                                            have q385 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q383 q384
                                            have q389 := fun (q381 : ¬Tropic.Cmp q11 q75 (Slot.t s) q21) => have q382 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) q381 :);
                                              have q386 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q382 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 38))) q385 :);
                                              have q387 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q37 _ _ _ (@Tropic.Lin.radd q11 q37 _ _ (@Tropic.spot_intro q11 q37 38 _ 31 rfl rfl) q21 _
                                              (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) _ _ q365 (@Tropic.Op.subRow q11 _ q21))) _ q386 :);
                                              (Tropic.Lin.finish q11 q37 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 31 2)) q365 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 38)) (Tropic.Pack.spot
                                                 (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 31 38))))) q387 0 (@Tropic.checked q11 q37 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q136 (Slot.t s)) (Slot.t_pos s)) :)
                                            have q390 := Tropic.Mag.twoMark q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q62) q21) q22) q23) q64) q25)
                                            have q391 := Tropic.Mag.weak _ _ _ _ _ _ q365 _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) (Classical.byContradiction q389) q368 q390
                                            have q392 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q37 _ q75 q21 _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q11 q21) (Tropic.Step.cmp_z _ _ _ _ q163)
                                              (@Tropic.Mag.twoMark q11 _)) _ q391
                                            have q393 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q11 q37 _ q21 _ q164 (@Tropic.Mag.rightMark q11 _ _ q21 q378)) _ q392
                                            have q394 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q375 _ q380) _ q393
                                            have q396 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q21 _ q164 (@Tropic.Mag.rightMark q11 _ _ q21 q378)) _
                                              (@Tropic.Mag.weak q11 q37 _ q75 q21 _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) _ _ q164 (Tropic.Step.cost_lb q11 q21) (Tropic.Step.cmp_z _ _ _ _ q163) q390))
                                            have q397 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) q163 q65 _ q396 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q398 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q22 _ (@Tropic.spot_intro q11 q37 7 _ 31 rfl rfl)
                                              (@Tropic.Mag.rightMark q11 _ _ q22 (Tropic.Mag.leftMark _ _ _ _ q377))) _ (@Tropic.Mag.weak q11 q37 _ q75 q22 _ (Tropic.spot_intro q11 q37 6 q22 31 rfl rfl) _ _
                                              (@Tropic.spot_intro q11 q37 7 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q22) (Tropic.Step.cmp_z _ _ _ _ q200) q390))
                                            have q399 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 6 q22 31 rfl rfl) q199 q65 _ q398 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q401 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q23 _ (@Tropic.spot_intro q11 q37 9 _ 31 rfl rfl)
                                              (@Tropic.Mag.rightMark q11 _ _ q23 q377)) _ (@Tropic.Mag.weak q11 q37 _ q75 q23 _ (Tropic.spot_intro q11 q37 8 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 9 _ 31 rfl rfl)
                                              (@Tropic.Step.cost_lb q11 q23) (@Tropic.Step.cmp_z q11 q22 q23 q13 q205) q390))
                                            have q402 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 8 q23 31 rfl rfl) q205 q65 _ q401 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q403 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                              (@gaps_d q2))) q65 _ (@Tropic.Mag.weak q11 q37 _ q64 q24 _ (Tropic.spot_intro q11 q37 10 q24 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                              (Tropic.Step.cmp_z _ _ _ _ q63) (@Tropic.Mag.rightMark q11 _ _ q64 (Tropic.Mag.leftMark _ _ _ _ q376))) (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q405 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q25 _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl)
                                              (@Tropic.Mag.rightMark q11 _ _ q25 q376)) _ (@Tropic.Mag.weak q11 q37 _ q75 q25 _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q37 12 _ 31 rfl rfl)
                                              (@Tropic.Step.cost_lb q11 q25) (@Tropic.Step.cmp_z q11 q64 q25 q13 q71) q390))
                                            have q406 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 11 q25 31 rfl rfl) q71 q65 _ q405 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q407 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ q276) _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.marked q11 q37 _ q12 _ q76 (@Tropic.Mag.leftMark q11 _ q12 q62
                                              (Tropic.Mag.leftMark _ _ _ _ q378))) _ (@Tropic.Mag.weak q11 q37 _ q75 q12 _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q11 q12)
                                              (Tropic.Step.cmp_z _ _ _ _ q74) q390))
                                            have q408 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 13 q12 31 rfl rfl) q74 q65 _ q407 (@Tropic.checked q11 q37 _ 31 rfl rfl)
                                            have q410 := fun (q1 : ¬0 < q8) => have q53 := (fun (q51 : ¬Tropic.Good q11 true true q31) => q1 (@Iff.mpr _ _ (@RTrop.lt q4 _ q8) (@Iff.mpr _ _ (@Tropic.Op.ltNot q11 _ q31) q51)) :);
                                              have q54 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q11 q37 28 q31 31 rfl rfl) (Classical.byContradiction q53) :); have q358 := (fun (q17 : ¬Tropic.Promo q11 true q19 q16) =>
                                              have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 15 q16 31 rfl rfl) q17 :); have q335 := (fun (q47 : ¬Tropic.Good q11 false false x) => have q84 := (fun
                                              (q61 : ¬Tropic.Cmp q11 q12 x q13) => have q83 := (Tropic.Mag.joinOut _ _ _ _ q82 (@Tropic.Mag.forceOut q11 q37 _ q12 q13 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) x _
                                              (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) q61 q65 _ (@Tropic.Mag.weak q11 q37 _ q23 x _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) q13 _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl)
                                              (@And.right _ _ hx) q47 (@Tropic.Mag.leftMark q11 _ q23 q64 q67)) (@Tropic.checked q11 q37 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q83 :) :); have q85 := (Tropic.Op.impApp _ _
                                              (@Scale.res_approx q4 x) (Classical.byContradiction q84) :); have q86 := (@Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q30) (@Iff.refl _) q85 :); have q112 := (fun
                                              (q60 : Tropic.Promo q11 false q19 q30) => have q101 := (Tropic.Step.cmp_link _ q75 _ _ (Tropic.Step.promo_cmp _ _ _ _ q60) (Tropic.Step.cmp_link _ q75 _ _ q96 q100) :);
                                              have q110 := (Tropic.Mag.weak _ _ _ q75 _ _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q60)
                                              (Tropic.Step.cmp_link _ q75 _ _ q96 q100) (Tropic.Mag.twoMark q11 q12) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) q86 q101 _ (Tropic.Mag.plus _ _ _ _ q109 _ q110) (@Tropic.checked q11 q37 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q111 :) :);
                                              have q113 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 15))) q44 (Tropic.Pack.spot (Nat.pow 31 25)) q113 :); have q119 := (fun (q59 : ¬Tropic.Promo q11 true q19 q6) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                              (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q59 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) q115 :);
                                              (Tropic.Lin.finish q11 q37 true q19 false (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q114) 0
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) q117 :) :); have q120 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q119) :); have q121 := (Tropic.Step.cmp_link _ q75 _ _ q120
                                              (Tropic.Step.cmp_link _ q75 _ _ q96 q100) :); have q145 := (fun (q143 : ¬Tropic.Good q11 true false q6) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q119)
                                              (Tropic.Step.sign_cover _ _ q143) :); have q149 := (Tropic.Step.prod_sign q11 q6 q33 q7 (Tropic.Op.divRow q11 q6 q26) false false (Classical.byContradiction q145)
                                              (Classical.byContradiction q148) :); have q151 := (fun (q58 : Tropic.Good q11 true true q7) => Tropic.Step.prod_nz _ q6 _ _ (Tropic.Op.divRow q11 q6 q26) q121 q142
                                              (Tropic.Step.sign_zero _ _ q149 q58) :); have q153 := (fun (q50 : ¬Tropic.Promo q11 true q7 q32) => have q55 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                              (Tropic.spot_intro q11 q37 27 q32 31 rfl rfl) q50 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) q54 (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 27))) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q37 _ q7 _ (@Tropic.Lin.radd q11 q37 q32 _ (Tropic.spot_intro q11 q37 27 q32 31 rfl rfl) q31 _
                                              (@Tropic.spot_intro q11 q37 28 q31 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) (@Tropic.Op.subRow q11 q7 q31))) _ q56 :); (Tropic.Lin.finish q11 q37 true q7 true
                                              (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot
                                              (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 27))))) q57 0 (@Tropic.checked q11 q37 _ 31 rfl rfl) q151 :) :); have q154 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q153) :);
                                              have q155 := (Tropic.Step.prod_nz _ q6 _ q7 (Tropic.Op.divRow q11 q6 q26) q121 q142 :); have q161 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11
                                              (Tropic.Mag.join q11 (Tropic.Mag.join q11 q12 q21) q22) q23) q64) q25) _ (@Tropic.Mag.negUnit q11 q37 _ (@Tropic.Mag.ofMul q11 q37 q6 _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q33 _
                                              (@Tropic.spot_intro q11 q37 30 q33 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) (Tropic.Op.divRow q11 q6 q26) q155)) :); have q162 := (Tropic.Mag.plus _ _ _ _ q161 _
                                              (@Tropic.Mag.marked q11 q37 _ q21 _ (@Tropic.spot_intro q11 q37 4 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 _ q12 q21 q158)) :); have q167 := (Tropic.Mag.plus _ _ _ _ q166 _
                                              (@Tropic.Mag.weak q11 q37 _ q75 q7 _ (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) q32 _ (Tropic.spot_intro q11 q37 27 q32 31 rfl rfl) q154 q155 q165) :);
                                              have q195 := (Tropic.Mag.plus _ _ _ _ q194 _ (@Tropic.Mag.weak q11 q37 _ q75 q19 _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) q6 _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q120
                                              (Tropic.Step.cmp_link _ q75 _ _ q96 q100) q165) :); have q196 := (Tropic.Mag.plus _ _ _ _ q167 _ (Tropic.Mag.plus _ _ _ _ q182 _ q195) :); have q197 := (Tropic.Mag.plus _ _ _ _
                                              (Tropic.Mag.plus _ _ _ _ q160 _ q162) _ q196 :); have q215 := (fun (q49 : ¬Tropic.Cmp q11 q12 q13 q32) => have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                              (Tropic.spot_intro q11 q37 27 q32 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) q49 (Tropic.Step.cmp_link _ q75 _ _ q154 q155) _ q197 (@Tropic.checked q11 q37 _ 31 rfl rfl) :);
                                              have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q198 q204) q207 :); have q212 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q209) q211 :);
                                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q212 q213) :) :); have q217 := (fun (q48 : Tropic.Cmp q11 q12 q7 q13) => @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q32) (@Iff.refl _)
                                              (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q7) q48) (Classical.byContradiction q215) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ hx) q47 (Tropic.Mag.rightMark _ _ _ _ q221) :); have q223 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q37 _ _
                                              (@Tropic.Mag.ofInv q11 q37 q28 _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q36 _ (@Tropic.spot_intro q11 q37 36 q36 31 rfl rfl) rfl q140)) _ q222 :);
                                              have q226 := (Tropic.Mag.plus _ _ _ _ q225 _ (@Tropic.Mag.plus q11 q37 _ _ (@Tropic.Mag.ofUnit q11 q37 _ _ (@Tropic.Mag.ofMul q11 q37 q6 _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q33 _
                                              (Tropic.spot_intro q11 q37 30 q33 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) (Tropic.Op.divRow q11 q6 q26) q155)) _ (@Tropic.Mag.marked q11 q37 _ q21 _ q164
                                              (@Tropic.Mag.rightMark q11 _ q218 q21 (Tropic.Mag.leftMark _ _ _ _ q219)))) :); have q234 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) (@And.right _ _ hx) q47 q233 :); have q235 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q218 _ q232) _ (Tropic.Mag.times _ _ _ _ q234 2) :);
                                              have q236 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q37 q218 _ (@Tropic.Mag.ofUnit q11 q37 q218 _ (Tropic.Mag.negUnit _ _ _ q224)) 2) _ (@Tropic.Mag.times q11 q37 q218 _
                                              (@Tropic.Mag.ofUnit q11 q37 q218 _ (@Tropic.Mag.ofMul q11 q37 q6 _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q33 _ (Tropic.spot_intro q11 q37 30 q33 31 rfl rfl) q7 _
                                              (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) (Tropic.Op.divRow q11 q6 q26) q155)) 2) :); have q237 := (Tropic.Mag.strong _ _ q218 _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) q217 q65 :); have q266 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q119) :); have q268 := (fun (q242 : ¬Tropic.Cmp q11 q75 q6 x) =>
                                              have q244 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) q242 :); have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 21))) q244 (Tropic.Pack.spot (Nat.pow 31 1)) q264 :); (Tropic.Lin.finish q11 q37 true q6 true (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl)
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Lin.plus _ _ _ _ _ q243 _ q265) 0
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) q266 :) :); have q269 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl)
                                              (Classical.byContradiction q268) q121 (Tropic.Mag.twoMark q11 q218) :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q37 q218 _ (@Tropic.Mag.weak q11 q37 q218 q75 q28 _
                                              (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q26 _ (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) q134 q140 (Tropic.Mag.twoMark q11 q218)) 2) _ (Tropic.Mag.times _ _ _ _ q269 2) :);
                                              have q287 := (fun (q231 : Tropic.Cmp q11 q75 q36 q28) => have q241 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 36 q36 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q231 q240 (Tropic.Mag.twoMark q11 q218) :); have q271 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q237 _ q241) _ q270 :);
                                              have q272 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q235 _ q236) _ q271 :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) q217 q65 _ q272 (@Tropic.checked q11 q37 _ 31 rfl rfl) :); have q281 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q273 q275) q280 :);
                                              (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q281 q285) :) :); have q288 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q287 :);
                                              have q289 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) q288 2 :); have q298 := (fun (q227 : ¬Tropic.Cmp q11 q75 q36 q27) =>
                                              have q229 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q37 17 q27 31 rfl rfl) q227 :); have q230 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q228)
                                              (Tropic.Pack.spot (Nat.pow 31 17)) q229 :); have q293 := (Tropic.Lin.plus _ _ _ _ _ q230 _ (Tropic.Lin.plus _ _ _ _ _ q289 _ q292) :); (Tropic.Lin.finish q11 q37 true q36 true (Tropic.Pack.spot
                                              (Nat.pow 31 36)) (Tropic.spot_intro q11 q37 36 q36 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 31 37)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 36))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 31 31)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 20)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32))
                                              (Tropic.Pack.spot (Nat.pow 31 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))))) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 31 20))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32)))))) q293 0
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) q296 :) :); have q300 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q37 36 q36 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 17 q27 31 rfl rfl)
                                              (Classical.byContradiction q298) q240 q299 :); have q301 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q37 _ q75 q21 _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) _ _ q164
                                              (Tropic.Step.cost_lb q11 q21) (Tropic.Step.cmp_z _ _ _ _ q163) (@Tropic.Mag.twoMark q11 _)) _ q300 :); have q314 := (fun (q312 : Tropic.Good q11 true false q27) => Tropic.Step.cmp_link _ _ _ _
                                              (Classical.byContradiction q298) q240 (Tropic.Step.sign_zero _ _ q312 q188) :); have q316 := (fun (q302 : ¬Tropic.Cmp q11 q75 q27 q21) => have q310 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                              (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) q302 :); have q311 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q37 _ q27 _ q185) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 5))) q310 :); (Tropic.Lin.finish q11 q37 true q27 false (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.spot_intro q11 q37 17 q27 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Lin.plus _ _ _ _ _ q311 _ q309) 0
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) q314 :) :); have q317 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q298) q240 :); have q318 := (Tropic.Mag.weak _ _ _ _ _ _
                                              (Tropic.spot_intro q11 q37 17 q27 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 5 q21 31 rfl rfl) (Classical.byContradiction q316) q317 q299 :); have q319 := (Tropic.Mag.plus _ _ _ _
                                              (@Tropic.Mag.weak q11 q37 _ q75 q6 _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) x _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) (Classical.byContradiction q268) q121 q299) _ q318 :);
                                              have q320 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q37 _ q75 q28 _ (Tropic.spot_intro q11 q37 20 q28 31 rfl rfl) q26 _
                                              (Tropic.spot_intro q11 q37 18 q26 31 rfl rfl) q134 q140 q299) _ q319 :); have q321 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q223 _ q226) _ (Tropic.Mag.plus _ _ _ _ q301 _ q320) :);
                                              have q322 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) _ _ (Tropic.spot_intro q11 q37 29 q7 31 rfl rfl) q217 q65 _ q321
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) :); have q326 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q322 q323) q325 :); have q331 := (Tropic.Mag.joinOut _ _ _ _
                                              (Tropic.Mag.joinOut _ _ _ _ q326 q328) q330 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q331 q333) :) :); have q337 := (fun (q46 : ¬Tropic.Cmp q11 q12 x q13) =>
                                              Tropic.Step.cmp_z _ _ _ _ q46 (Classical.byContradiction q335) :); have q338 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q337) :); have q339 := (@Iff.mp _
                                              (¬Tropic.Cmp q11 q12 q13 q30) (@Iff.refl _) q338 :); have q342 := (fun (q45 : Tropic.Promo q11 false q19 q30) => have q340 := (Tropic.Step.cmp_link _ q75 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45)
                                              (Tropic.Step.cmp_link _ q75 _ _ q96 q100) :); have q341 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) _ _
                                              (Tropic.spot_intro q11 q37 0 q13 31 rfl rfl) q339 q340 _ (@Tropic.Mag.plus q11 q37 q12 _ q109 _ (@Tropic.Mag.weak q11 q37 q12 q75 q19 _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) q30 _
                                              (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_link _ q75 _ _ q96 q100) (Tropic.Mag.twoMark q11 q12)))
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q341 :) :); have q343 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 25 q30 31 rfl rfl) q342 :);
                                              have q344 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q44 (Tropic.Pack.spot (Nat.pow 31 25)) q343 :); have q346 := (fun
                                              (q20 : ¬Tropic.Promo q11 true q19 q6) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) q20 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                              (Tropic.Lin.ofZero _ _ true q19 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))) q42 :); (Tropic.Lin.finish q11 q37 true q19 false (Tropic.Pack.spot (Nat.pow 31 16))
                                              (@Tropic.spot_intro q11 _ 16 q19 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16))
                                              (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
                                              (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot
                                              (Nat.pow 31 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot
                                              (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 31 15))) (Tropic.Pack.spot (Nat.pow 31 25)))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q344) 0 (@Tropic.checked q11 q37 _ 31 rfl rfl) q117 :) :); have q349 := (Tropic.Step.promo_cmp _ _ _ _
                                              (Classical.byContradiction q346) :); have q350 := (Tropic.Step.cmp_link _ q75 _ _ q349 (Tropic.Step.cmp_link _ q75 _ _ q96 q100) :); have q352 := (fun (q348 : Tropic.Cmp q11 q75 q6 x) =>
                                              Tropic.Step.cmp_link _ _ _ _ q348 q350 (Classical.byContradiction q335) :); have q353 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q37 21 x 31 rfl rfl) q352 :);
                                              have q354 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) q353 (Tropic.Pack.spot (Nat.pow 31 1)) q264 :); have q356 := (fun
                                              (q347 : ¬Tropic.Good q11 true true q6) => Tropic.Lin.finish q11 q37 true q6 true (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.spot_intro q11 q37 26 q6 31 rfl rfl) (Tropic.Pack.plus
                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21)))))
                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Lin.plus _ _ _ _ _ q243 _ q354) 0
                                              (@Tropic.checked q11 q37 _ 31 rfl rfl) q347 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q346) (Classical.byContradiction q356) :) :);
                                              have q359 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q358) :); have q360 := (Tropic.Step.cmp_link _ q75 _ _ q359 (Tropic.Step.cmp_link _ q75 _ _ q96 q100) :); have q362 := (fun
                                              (q14 : ¬Tropic.Cmp q11 q12 q13 q16) => have q361 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 15 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 0 q13 31 rfl rfl) q14 q360 _
                                              (@Tropic.Mag.plus q11 q37 q12 _ q109 _ (@Tropic.Mag.weak q11 q37 q12 q75 q19 _ (Tropic.spot_intro q11 q37 16 q19 31 rfl rfl) q16 _ (Tropic.spot_intro q11 q37 15 q16 31 rfl rfl) q359
                                              (Tropic.Step.cmp_link _ q75 _ _ q96 q100) (Tropic.Mag.twoMark q11 q12))) (@Tropic.checked q11 q37 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q361 :) :); have q364 := (fun
                                              (q9 : Tropic.Cmp q11 q12 q5 q13) => @Iff.mp _ (¬Tropic.Cmp q11 q12 q13 q16) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q5) q9) (Classical.byContradiction q362) :);
                                              have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q5 31 rfl rfl) q364 q65 _ q394 (@Tropic.checked q11 q37 _ 31 rfl rfl) :);
                                              have q400 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q395 q397) q399 :); have q404 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q400 q402) q403 :);
                                              have q409 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q404 q406) q408 :); (Tropic.Mag.finish _ _ q409 :)
                                            exact Classical.byContradiction q410)
  refine ⟨_,pos,z.ballast_le_roll hp hs (by unfold a; (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1 _
                                                       let q2 := z.toParams
                                                       let q3 := q2.toSettings
                                                       let q4 := q3.G
                                                       let q5 := Slot.t s * HPrime.log p
                                                       let q6 := x - q5
                                                       let q7 := q6 / Slot.b s
                                                       have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                       let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                       let q11 := Tropic.Step.two q10
                                                       let q12 := HB.a (Slot.I s)
                                                       let q13 := HB.b (Slot.I s)
                                                       let q14 := Scale.v q3.u
                                                       let q15 := q3.bar
                                                       let q16 := Tropic.Step.one q10
                                                       have q17 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q15 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                       let q18 := Scale.v q3.r
                                                       have q19 := Tropic.Step.cmp_link q10 q18 q15 q16 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                                                       let q21 := Tropic.Step.zero q10
                                                       have q23 := fun (q20 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q21 (Slot.t s)) (Slot.t_pos s)
                                                         (Tropic.Step.of_zero q10 (Slot.t s) true q20)
                                                       have q25 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                       let q26 := Tropic.Op.inv q10 2
                                                       have q27 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q16 2) (Tropic.Op.oneRow q10)
                                                       let q28 := Tropic.Op.sub q10 q13 (2 * Slot.a s)
                                                       let q29 := (Slot.a s)⁻¹
                                                       let q30 := slotCap q2
                                                       let q31 := Scale.v q3.h
                                                       let q32 := Scale.v q4
                                                       let q33 := floorWide q2
                                                       let q34 := Scale.v (d q2)
                                                       let q35 : (Tropic.Basis q10) := { base := 29, env := Tropic.fork q10 14 (Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q13) (Tropic.fork q10 1 (fun h => q12)
                                                                                           fun h => q28)) (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => Tropic.Op.sub q10 q29 q30) fun h => q30) (Tropic.fork q10 5 (fun h => q29) fun h =>
                                                                                           q16))) (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => q7) fun h => Tropic.Op.inv q10 q13) (Tropic.fork q10 9 (fun h => q6)
                                                                                           fun h => x)) (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => Tropic.Step.cost q10 q30) fun h => q15) (Tropic.fork q10 13 (fun h => q31) fun h =>
                                                                                           Tropic.Step.cost q10 q31)))) (Tropic.fork q10 21 (Tropic.fork q10 17 (Tropic.fork q10 15 (fun h => q32) (Tropic.fork q10 16 (fun h =>
                                                         Tropic.Step.cost q10 q32) fun h => q33)) (Tropic.fork q10 19 (Tropic.fork q10 18 (fun h => Tropic.Step.cost q10 q33) fun h => q34) (Tropic.fork q10 20 (fun h =>
                                                         Tropic.Step.cost q10 q34) fun h => q5))) (Tropic.fork q10 25 (Tropic.fork q10 23 (Tropic.fork q10 22 (fun h => Tropic.Op.sub q10 (Slot.t s) q30) fun h => Slot.t s) (Tropic.fork q10 24
                                                         (fun h => HPrime.log p) fun h => 1 / 2)) (Tropic.fork q10 27 (Tropic.fork q10 26 (fun h => q26) fun h => Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) (Tropic.fork q10 28 (fun h =>
                                                         2 * Slot.a s) fun h => Tropic.Op.sub q10 q13 q12)))) }
                                                       have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q35 25 (1 / 2) 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 26 q26 29 rfl rfl) _ _ q27
                                                       have q37 := Tropic.spot_intro q10 q35 24 (HPrime.log p) 29 rfl rfl
                                                       have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 q35 27 _ 29 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro q10 q35 25 (1 / 2) 29 rfl rfl) (Tropic.Op.subRow q10 (1 / 2)
                                                         (HPrime.log p))
                                                       have q39 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
                                                       have q40 := Tropic.spot_intro q10 q35 27 (Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) 29 rfl rfl
                                                       have q41 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q10 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                       have q43 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                                       have q45 := fun (q24 : ¬Tropic.Promo q10 true q26 (HPrime.log p)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24)))
                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q40 q41) :);
                                                         (Tropic.Lin.finish q10 q35 true q26 true (Tropic.Pack.spot (Nat.pow 29 26)) (@Tropic.spot_intro q10 _ 26 q26 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 26)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 29 27)) (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 29 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 27))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q42) 0 (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                            (Tropic.Op.scalePos _ _ _ _ q43) :)
                                                       have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
                                                       have q49 := fun (q47 : Tropic.Good q10 false false q26) => Tropic.Op.scalePos _ _ _ _ q43 (Tropic.Step.of_zero _ _ true q47)
                                                       have q50 := Tropic.Step.prod_nz q10 (Slot.t s) (HPrime.log p) q5 rfl q23 (Tropic.Step.cmp_link _ q11 _ _ q46 q49)
                                                       have q51 := Tropic.spot_intro q10 q35 23 (Slot.t s) 29 rfl rfl
                                                       have q52 := Tropic.Mag.ofMul _ _ _ _ q51 _ _ q37 _ _ (Tropic.spot_intro q10 q35 21 q5 29 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) q50
                                                       let q53 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q32 q14) q30) q33) q34) q18) q31
                                                       have q54 := Tropic.spot_intro q10 q35 8 (Tropic.Op.inv q10 q13) 29 rfl rfl
                                                       have q56 := Tropic.Step.inv_good q10 q13 (Tropic.Op.inv q10 q13) rfl false false
                                                       have q66 := fun (q62 : Tropic.Good q10 false false q12) => have q63 := (Iff.mpr (Tropic.Step.inv_good q10 q12 q29 rfl false false) q62 :); have q64 := (Iff.mp
                                                         (Tropic.Step.inv_good q10 q12 q29 rfl true true) (Tropic.Step.of_zero q10 q29 true q63) :);
                                                         (@Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (HB.a_pos (Slot.I s)) q64 :)
                                                       have q67 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 5 q29 29 rfl rfl) rfl q66
                                                       have q68 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q10 q53 _ q18 (@Tropic.Mag.leftMark q10 q53 _ q31 (@Tropic.Mag.rootMark q10 q53)))
                                                       have q69 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q68)
                                                       have q70 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q11 _ _ q46 q49)
                                                         (Tropic.Mag.rightMark _ _ _ _ q69)
                                                       have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q67) _ q70
                                                       have q73 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q35 11 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 q53 _ q30 (Tropic.Mag.leftMark _ _ _ _ q68))
                                                       have q74 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q30 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                       have q75 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 11 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q30)
                                                         (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q10 q53)
                                                       have q77 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q10 q35 _ (@Tropic.Lin.radd q10 q35 q6 _ (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) q5 _
                                                         (Tropic.spot_intro q10 q35 21 q5 29 rfl rfl) x _ (@Tropic.spot_intro q10 q35 10 x 29 rfl rfl) (@Tropic.Op.subRow q10 x q5)))
                                                       have q85 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q32 q34) q18) q31) q30) q33)
                                                       have q86 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q85)
                                                       have q87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q86)
                                                       have q93 := Tropic.spot_intro q10 q35 3 (Tropic.Op.sub q10 q29 q30) 29 rfl rfl
                                                       have q94 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q29 q30)) (Tropic.Op.leSub q10 q29 q30) (@And.left _ _ (@And.right _ _ hs))
                                                       have q99 := fun (q97 : Tropic.Good q10 true true q29) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                         (Tropic.Step.inv_good q10 q12 q29 rfl true true) q97)
                                                       have q101 := fun (q91 : ¬Tropic.Promo q10 true q29 q30) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) q91 :);
                                                         have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
                                                         (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q93 q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q35 _ q29 _ (@Tropic.Lin.radd q10 q35 _ _
                                                         (@Tropic.spot_intro q10 q35 3 _ 29 rfl rfl) q30 _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) q29 _ (Tropic.spot_intro q10 q35 5 q29 29 rfl rfl)
                                                         (@Tropic.Op.subRow q10 q29 q30))) _ q95 :); (Tropic.Lin.finish q10 q35 true q29 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q10 q35 5 q29 29 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 29 3))))) q96 0 (@Tropic.checked q10 q35 _ 29 rfl rfl) q99 :)
                                                       have q102 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q101)
                                                       have q105 := fun (q103 : Tropic.Good q10 false false q29) => @Iff.mp (0 < q12) (¬Tropic.Good q10 true true q12) (Tropic.Op.ltNot q10 q21 q12) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                         (Tropic.Step.inv_good q10 q12 q29 rfl true true) (@Tropic.Step.of_zero q10 q29 _ q103))
                                                       have q106 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q32 q34) q18) q31) q30) q33)
                                                       have q107 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q35 5 q29 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) q102 q105 q106
                                                       have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 12 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (@gaps_d q2))) q19 _ (@Tropic.Mag.weak q10 q35 _ q18 q15 _ (Tropic.spot_intro q10 q35 12 q15 29 rfl rfl) q16 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) (@And.right _ _
                                                         (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rightMark q10 _ _ q18 (Tropic.Mag.leftMark _ _ _ _ q86))) (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q113 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                       have q114 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q31 q16) (@Iff.refl _) (And.left (And.right q113))
                                                       have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q35 _ _ (@Tropic.Mag.ofOne q10 q35 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl))) _ (@Tropic.Mag.plus q10 q35 _ _
                                                         (@Tropic.Mag.marked q10 q35 _ q31 _ (@Tropic.spot_intro q10 q35 14 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q31 q86)) _ (@Tropic.Mag.weak q10 q35 _ q11 q31 _
                                                         (Tropic.spot_intro q10 q35 13 q31 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 14 _ 29 rfl rfl) (@Tropic.Step.cost_lb q10 q31) (@Tropic.Step.cmp_z q10 q18 q31 q16 q114) q106))
                                                       have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 13 q31 29 rfl rfl) q114 q19 _ q115
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q118 := @Iff.mp _ (¬Tropic.Cmp q10 q31 q32 q16) (@Iff.refl _) (@And.right _ _ (And.right q113))
                                                       have q119 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q35 15 q32 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 16 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q32)
                                                         (Tropic.Step.cmp_z _ _ _ _ q118) q106
                                                       have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q35 _ q32 _ (@Tropic.spot_intro q10 q35 16 _ 29 rfl rfl) (@Tropic.Mag.leftMark q10 _ q32 q34 q87)) _ q119
                                                       have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q35 _ _ (@Tropic.Mag.ofOne q10 q35 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl))) _ q120
                                                       have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 15 q32 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (And.right q113))) q19 _ q121 (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q123 := @Iff.mp _ (¬Tropic.Cmp q10 q30 q33 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                       have q124 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q33 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                       have q125 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q35 17 q33 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 18 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q33)
                                                         (Tropic.Step.cmp_z _ _ _ _ q124) q106
                                                       have q126 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q35 _ q33 _ (@Tropic.spot_intro q10 q35 18 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q33 q85)) _ q125
                                                       have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q35 _ _ (@Tropic.Mag.ofOne q10 q35 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl))) _ q126
                                                       have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 17 q33 29 rfl rfl) q123 q19 _ q127
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q130 := @Iff.mp _ (¬Tropic.Cmp q10 q33 q34 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                       have q131 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q35 _ _ (@Tropic.Mag.ofOne q10 q35 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl))) _ (@Tropic.Mag.plus q10 q35 _ _
                                                         (@Tropic.Mag.marked q10 q35 _ q34 _ (@Tropic.spot_intro q10 q35 20 _ 29 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q87)) _ (@Tropic.Mag.weak q10 q35 _ q11 q34 _
                                                         (Tropic.spot_intro q10 q35 19 q34 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 20 _ 29 rfl rfl) (@Tropic.Step.cost_lb q10 q34) (@Tropic.Step.cmp_z q10 q33 q34 q16 q130) q106))
                                                       have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 19 q34 29 rfl rfl) q130 q19 _ q131
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q144 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q35 5 q29 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) q102 q105 (Tropic.Mag.twoMark q10 q53)
                                                       have q147 := Tropic.spot_intro q10 q35 22 (Tropic.Op.sub q10 (Slot.t s) q30) 29 rfl rfl
                                                       have q148 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q30)) (Tropic.Op.leSub q10 (Slot.t s) q30) (@And.right _ _ (@And.right _ _ hs))
                                                       have q149 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q147 q148
                                                       have q153 := fun (q145 : ¬Tropic.Cmp q10 q11 (Slot.t s) q30) => have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) q145 :);
                                                         have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) q149 :);
                                                         have q151 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q35 _ _ _ (@Tropic.Lin.radd q10 q35 _ _ (@Tropic.spot_intro q10 q35 22 _ 29 rfl rfl) q30 _
                                                         (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) _ _ q51 (@Tropic.Op.subRow q10 _ q30))) _ q150 :);
                                                         (Tropic.Lin.finish q10 q35 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 29 23)) q51 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 22))
                                                            (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 29 22))))) q151 0 (@Tropic.checked q10 q35 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q21 (Slot.t s)) (Slot.t_pos s)) :)
                                                       have q154 := Tropic.Mag.weak _ _ _ _ _ _ q51 _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) (Classical.byContradiction q153) q23 (Tropic.Mag.twoMark q10 q53)
                                                       have q157 := Tropic.checked q10 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 23)) (Tropic.Pack.spot (Nat.pow 29 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 24))))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 23))))))))) 29 rfl rfl
                                                       have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) q74 q19 _ (@Tropic.Mag.plus q10 q35 q53 _
                                                         (@Tropic.Mag.ofUnit q10 q35 q53 _ (@Tropic.Mag.ofOne q10 q35 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl))) _ (@Tropic.Mag.plus q10 q35 q53 _ q73 _ q75))
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q160 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl)
                                                       have q161 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q160) _ (@Tropic.Mag.plus q10 q35 q53 _ (@Tropic.Mag.marked q10 q35 q53 q33 _
                                                         (@Tropic.spot_intro q10 q35 18 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 q53 _ q33 q68)) _ (@Tropic.Mag.weak q10 q35 q53 q11 q33 _ (Tropic.spot_intro q10 q35 17 q33 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q10 q35 18 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q33) (Tropic.Step.cmp_z _ _ _ _ q124) (Tropic.Mag.twoMark q10 q53)))
                                                       have q162 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 17 q33 29 rfl rfl) q123 q19 _ q161
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q164 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q10 q53 _ q18 (@Tropic.Mag.leftMark q10 q53 _ q31 (@Tropic.Mag.rootMark q10 q53)))
                                                       have q165 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q35 20 _ 29 rfl rfl) q164
                                                       have q166 := Tropic.Mag.plus _ _ _ _ q165 _ (@Tropic.Mag.weak q10 q35 q53 q11 q34 _ (Tropic.spot_intro q10 q35 19 q34 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 20 _ 29 rfl rfl)
                                                         (@Tropic.Step.cost_lb q10 q34) (@Tropic.Step.cmp_z q10 q33 q34 q16 q130) (Tropic.Mag.twoMark q10 q53))
                                                       have q167 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q160) _ q166
                                                       have q168 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 19 q34 29 rfl rfl) q130 q19 _ q167
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q169 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q35 12 q15 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                         (Tropic.Step.cmp_z _ _ _ _ q17) (@Tropic.Mag.rightMark q10 q53 _ q18 (@Tropic.Mag.leftMark q10 q53 _ q31 (@Tropic.Mag.rootMark q10 q53)))
                                                       have q170 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 12 q15 29 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                         (@gaps_d q2))) q19 _ q169 (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q172 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q35 14 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 q53 _ q31 (@Tropic.Mag.rootMark q10 q53))
                                                       have q173 := Tropic.Mag.plus _ _ _ _ q172 _ (@Tropic.Mag.weak q10 q35 q53 q11 q31 _ (Tropic.spot_intro q10 q35 13 q31 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 14 _ 29 rfl rfl)
                                                         (@Tropic.Step.cost_lb q10 q31) (@Tropic.Step.cmp_z q10 q18 q31 q16 q114) (Tropic.Mag.twoMark q10 q53))
                                                       have q174 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q160) _ q173
                                                       have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 13 q31 29 rfl rfl) q114 q19 _ q174
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q176 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q160) _ (@Tropic.Mag.plus q10 q35 q53 _ (@Tropic.Mag.marked q10 q35 q53 q32 _
                                                         (@Tropic.spot_intro q10 q35 16 _ 29 rfl rfl) (@Tropic.Mag.leftMark q10 q53 q32 q14 q69)) _ (@Tropic.Mag.weak q10 q35 q53 q11 q32 _ (Tropic.spot_intro q10 q35 15 q32 29 rfl rfl) _ _
                                                         (@Tropic.spot_intro q10 q35 16 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q32) (Tropic.Step.cmp_z _ _ _ _ q118) (Tropic.Mag.twoMark q10 q53)))
                                                       have q177 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 15 q32 29 rfl rfl) q118 q19 _ q176
                                                         (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                       have q181 := Tropic.spot_intro q10 q35 28 (2 * Slot.a s) 29 rfl rfl
                                                       have q182 := Tropic.Op.scaleMul q10 2 q12 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q10 2)
                                                       have q183 := Tropic.Lin.rscale _ _ _ _ q181 _ _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) _ _ q182
                                                       have q184 := Tropic.Lin.rzPlus _ _ _ q183 _ (@Tropic.Lin.rzNeg q10 q35 _ (@Tropic.Lin.radd q10 q35 q28 _ (Tropic.spot_intro q10 q35 2 q28 29 rfl rfl) _ _ q181 q13 _
                                                         (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) (@Tropic.Op.subRow q10 q13 _)))
                                                       have q219 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q35 _ (@Tropic.Lin.radd q10 q35 _ _ (@Tropic.spot_intro q10 q35 29 _ 29 rfl rfl) q12 _
                                                         (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) q13 _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) (@Tropic.Op.subRow q10 q13 q12))) 2
                                                       have q220 := Tropic.Lin.rzPlus _ _ _ q219 _ (@Tropic.Lin.rzPlus q10 q35 _ (@Tropic.Lin.rzNeg q10 q35 _ q183) _ (@Tropic.Lin.radd q10 q35 q28 _
                                                         (Tropic.spot_intro q10 q35 2 q28 29 rfl rfl) _ _ q181 q13 _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) (@Tropic.Op.subRow q10 q13 _)))
                                                       have q224 := fun (q222 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q13 q12)) => Iff.mp (Tropic.Op.ltNot q10 q12 q13) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q13 q12)
                                                         (@Tropic.Step.sign_cover q10 _ q222))
                                                       have q225 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q10 q35 29 _ 29 rfl rfl) (Classical.byContradiction q224)
                                                       have q226 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 29)) q225 2
                                                       have q238 := Tropic.checked q10 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 29 2)))))) 29 rfl rfl
                                                       have q240 := fun (q1 : ¬Scale.Mod q4 q7) => have q58 := (fun (q55 : Tropic.Good q10 false false q13) => have q57 := (Tropic.Step.prod_right _ q6 _ q7 (Tropic.Op.divRow q10 q6 q13)
                                                         (Iff.mpr q56 q55) :); (Tropic.Step.cmp_z q10 q32 q7 q16 q1 q57 :) :); have q59 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) _ _ q54 rfl q58 :);
                                                         have q60 := (Tropic.Mag.ofUnit _ _ q53 _ (Tropic.Mag.negUnit _ _ _ q59) :); have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q53 _ q52) _ q60 :);
                                                         have q72 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q35 q53 _ (@Tropic.Mag.ofMul q10 q35 q6 _ (@Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) _ _ q54 q7 _
                                                         (@Tropic.spot_intro q10 q35 7 q7 29 rfl rfl) (Tropic.Op.divRow q10 q6 q13) (@Tropic.Step.cmp_z q10 q32 q7 q16 q1))) _ q71 :); have q79 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10
                                                         (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q32 q34) q18) q31) q30) q33) _ (Tropic.Mag.negUnit _ _ _ q59) :);
                                                         have q80 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) _ _ q54 _ _ (Tropic.spot_intro q10 q35 7 q7 29 rfl rfl) (Tropic.Op.divRow q10 q6 q13)
                                                         (Tropic.Step.cmp_z q10 q32 q7 q16 q1) :); have q81 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10
                                                         (Tropic.Mag.join q10 q32 q34) q18) q31) q30) q33) _ q80 :); have q84 := (fun (q82 : Tropic.Good q10 false false q6) => have q83 := (Tropic.Step.prod_left q10 q6
                                                         (Tropic.Op.inv q10 q13) q7 (Tropic.Op.divRow q10 q6 q13) q82 :); (Tropic.Step.cmp_z q10 q32 q7 q16 q1 q83 :) :); have q179 := (fun (q8 : Tropic.Cmp q10 q11 q12 q13) =>
                                                         have q108 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q35 _ q11 q12 _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) q13 _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) q8 q66
                                                         (@Tropic.Mag.twoMark q10 _)) _ q107 :); have q134 := (fun (q78 : Tropic.Cmp q10 q11 q6 x) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q35 10 x 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) (@And.right _ _ hx) (Tropic.Step.cmp_link _ _ _ _ q78 q84) (Tropic.Mag.rightMark _ _ _ _ q87) :); have q89 := (Tropic.Mag.plus _ _ _ _
                                                         (@Tropic.Mag.ofUnit q10 q35 _ _ q67) _ q88 :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q81) _ q89 :); have q109 := (Tropic.Mag.plus _ _ _ _
                                                         (@Tropic.Mag.weak q10 q35 _ q11 q6 _ (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) x _ (Tropic.spot_intro q10 q35 10 x 29 rfl rfl) q78 q84 (@Tropic.Mag.twoMark q10 _)) _ q108 :);
                                                         have q110 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q35 _ _ (@Tropic.Mag.marked q10 q35 _ q30 _ (@Tropic.spot_intro q10 q35 11 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q30
                                                         (Tropic.Mag.leftMark _ _ _ _ q85))) _ (@Tropic.Mag.weak q10 q35 _ q11 q30 _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 11 _ 29 rfl rfl)
                                                         (Tropic.Step.cost_lb q10 q30) (Tropic.Step.cmp_z _ _ _ _ q74) (@Tropic.Mag.twoMark q10 _))) _ q109 :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                         (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 7 q7 29 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q90 _ q110) (@Tropic.checked q10 q35 _ 29 rfl rfl) :);
                                                         have q117 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q112) q116 :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q122) q128 :);
                                                         (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q132) :) :); have q135 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q35 10 x 29 rfl rfl) q134 :);
                                                         have q139 := (fun (q76 : ¬Tropic.Cmp q10 q11 q6 q5) => have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q35 21 q5 29 rfl rfl) q76 :);
                                                         have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q135 (Tropic.Pack.spot (Nat.pow 29 21)) q136 :); (Tropic.Lin.finish q10 q35 false q6 true
                                                         (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
                                                         (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot
                                                         (Nat.pow 29 21)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q137) 0 (@Tropic.checked q10 q35 _ 29 rfl rfl) q84 :) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 21 q5 29 rfl rfl) (Classical.byContradiction q139) q84 (Tropic.Mag.twoMark q10 q53) :);
                                                         have q141 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q75 2) _ q140 :); have q142 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q73 2) _ q141 :);
                                                         have q143 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) q8 q66 (Tropic.Mag.twoMark q10 q53) :);
                                                         have q155 := (Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.plus _ _ _ _ q144 _ q154) :); have q156 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q72) _
                                                         (Tropic.Mag.plus _ _ _ _ q142 _ q155) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 7 q7 29 rfl rfl) q1 q19 _ q156 q157 :); have q163 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q159) q162 :);
                                                         have q171 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q168) q170 :); have q178 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q171 q175) q177 :);
                                                         (Tropic.Mag.finish _ _ q178 :) :); have q210 := (fun (q185 : Tropic.Promo q10 true q12 q13) => have q195 := (fun (q187 : Tropic.Cmp q10 q11 q6 x) =>
                                                         have q188 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q81) _ (@Tropic.Mag.plus q10 q35 _ _ (@Tropic.Mag.ofUnit q10 q35 _ _ q67) _ (@Tropic.Mag.weak q10 q35 _ q34 x _
                                                         (Tropic.spot_intro q10 q35 10 x 29 rfl rfl) q16 _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_link q10 q11 q6 x q187 q84)
                                                         (Tropic.Mag.rightMark _ _ _ _ q87))) :); have q189 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q35 _ q11 q6 _ (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) x _
                                                         (Tropic.spot_intro q10 q35 10 x 29 rfl rfl) q187 q84 q106) _ (@Tropic.Mag.plus q10 q35 _ _ (@Tropic.Mag.weak q10 q35 _ q11 q12 _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) q13 _
                                                         (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) (@Tropic.Step.promo_cmp q10 q12 q13 _ q185) q66 q106) _ q107) :); have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q35 _ _
                                                         (@Tropic.Mag.marked q10 q35 _ q30 _ (@Tropic.spot_intro q10 q35 11 _ 29 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q30 (Tropic.Mag.leftMark _ _ _ _ q85))) _
                                                         (@Tropic.Mag.weak q10 q35 _ q11 q30 _ (Tropic.spot_intro q10 q35 4 q30 29 rfl rfl) _ _ (@Tropic.spot_intro q10 q35 11 _ 29 rfl rfl) (Tropic.Step.cost_lb q10 q30)
                                                         (Tropic.Step.cmp_z _ _ _ _ q74) q106)) _ q189 :); have q191 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 7 q7 29 rfl rfl) q1 q19 _ (Tropic.Mag.plus _ _ _ _ q188 _ q190) (@Tropic.checked q10 q35 _ 29 rfl rfl) :); have q192 := (Tropic.Mag.joinOut _ _ _ _
                                                         (Tropic.Mag.joinOut _ _ _ _ q191 q112) q116 :); have q193 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q192 q122) q128 :); (Tropic.Mag.finish _ _
                                                         (Tropic.Mag.joinOut _ _ _ _ q193 q132) :) :); have q196 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q35 10 x 29 rfl rfl) q195 :); have q200 := (fun
                                                         (q186 : ¬Tropic.Cmp q10 q11 q6 q5) => have q197 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q35 21 q5 29 rfl rfl) q186 :);
                                                         have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) q196 (Tropic.Pack.spot (Nat.pow 29 21)) q197 :); (Tropic.Lin.finish q10 q35 false q6 true
                                                         (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
                                                         (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.spot
                                                         (Nat.pow 29 21)))) (Tropic.Lin.plus _ _ _ _ _ q77 _ q198) 0 (@Tropic.checked q10 q35 _ 29 rfl rfl) q84 :) :); have q201 := (Tropic.Mag.weak _ _ _ _ _ _
                                                         (Tropic.spot_intro q10 q35 9 q6 29 rfl rfl) _ _ (Tropic.spot_intro q10 q35 21 q5 29 rfl rfl) (Classical.byContradiction q200) q84 (Tropic.Mag.twoMark q10 q53) :);
                                                         have q202 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q75 2) _ q201 :); have q203 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q73 2) _ q202 :);
                                                         have q204 := (Tropic.Mag.plus _ _ _ _ q203 _ (@Tropic.Mag.plus q10 q35 q53 _ (@Tropic.Mag.weak q10 q35 q53 q11 q12 _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) q13 _
                                                         (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) (@Tropic.Step.promo_cmp q10 q12 q13 _ q185) q66 (Tropic.Mag.twoMark q10 q53)) _ (Tropic.Mag.plus _ _ _ _ q144 _ q154)) :);
                                                         have q205 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q61 _ q72) _ q204 :); have q206 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 6 q16 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 7 q7 29 rfl rfl) q1 q19 _ q205 q157 :); have q207 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q206 q159) q162 :);
                                                         have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q168) q170 :); have q209 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q175) q177 :);
                                                         (Tropic.Mag.finish _ _ q209 :) :); have q211 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) q210 :); have q216 := (fun
                                                         (q180 : ¬Tropic.Cmp q10 q11 q12 q28) => have q212 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q35 2 q28 29 rfl rfl) q180 :);
                                                         have q213 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q211 (Tropic.Pack.spot (Nat.pow 29 2)) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q12 _ q184) _ q213 :); (Tropic.Lin.finish q10 q35 true q12 true (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 29 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.spot (Nat.pow 29 2)))) q214 1 (@Tropic.checked q10 q35 _ 29 rfl rfl)
                                                         (@Iff.mp _ _ (Tropic.Op.ltNot q10 q21 q12) (HB.a_pos (Slot.I s))) :) :); have q217 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 2 q28 29 rfl rfl) (Classical.byContradiction q216) q66 (Tropic.Mag.rootMark q10 q11) :); have q232 := (fun (q229 : Tropic.Good q10 true false q28) =>
                                                         have q230 := (Tropic.Step.sign_zero _ _ q229 (@Iff.mp _ _ (@Tropic.Op.leSub q10 q13 _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) q66 q230 :) :);
                                                         have q234 := (fun (q218 : ¬Tropic.Promo q10 true q28 q13) => have q221 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) q218 :);
                                                         have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) q221 _ q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _
                                                         (Tropic.Lin.ofZero _ _ true q28 _ q220) _ q227 :); (Tropic.Lin.finish q10 q35 true q28 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q10 q35 2 q28 29 rfl rfl)
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 29)) (Tropic.Pack.spot (Nat.pow 29 1)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 28)) 1)
                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot (Nat.pow 29 28)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 29 29)) 2))) q228 0 (@Tropic.checked q10 q35 _ 29 rfl rfl) q232 :) :); have q235 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q234) :);
                                                         have q236 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q216) q66 :); have q237 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q35 2 q28 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) q235 q236 (Tropic.Mag.rootMark q10 q11) :); have q239 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q35 0 q13 29 rfl rfl) _ _
                                                         (Tropic.spot_intro q10 q35 1 q12 29 rfl rfl) q179 q58 _ (Tropic.Mag.plus _ _ _ _ q217 _ q237) q238 :); (Tropic.Mag.finish _ _ q239 :)
                                                       exact Classical.byContradiction q240)) pos ?_⟩
  unfold a; rw [div_mul_cancel₀ _ s.b_pos.ne',flag_canon,mul_one]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _
   let q2 := z.toSettings
   let q3 := Scale.v q2.G
   let q4 := fare z.toParams p (hnatCast j)
   let q5 := q4 - Slot.t s * HPrime.log p
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.two q8
   let q10 := x - Slot.t s * HPrime.log p - q5
   let q11 := max q10 0
   let q12 := Tropic.Step.one q8
   let q13 := Tropic.Op.sub q8 q11 q10
   let q14 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q4 - x) (Tropic.fork q8 1 (fun h => q12) fun h => q11)) (Tropic.fork q8 3 (fun h => x - Slot.t s * HPrime.log p)
                                      (Tropic.fork q8 4 (fun h => Slot.t s * HPrime.log p) fun h => x))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => q5) (Tropic.fork q8 7 (fun h => hintCast (hnatCast j) * HPrime.log p / hnatCast q2.n)
     fun h => q10)) (Tropic.fork q8 9 (fun h => q13) (Tropic.fork q8 10 (fun h => Tropic.Op.sub q8 q11 (Tropic.Step.zero q8)) fun h => Tropic.Step.zero q8))) }
   have q15 := Tropic.spot_intro q8 q14 3 (x - Slot.t s * HPrime.log p) 19 rfl rfl
   have q16 := Tropic.spot_intro q8 q14 4 (Slot.t s * HPrime.log p) 19 rfl rfl
   have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro q8 q14 5 x 19 rfl rfl) (Tropic.Op.subRow q8 x (Slot.t s * HPrime.log p))
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 6 q5 19 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro q8 q14 7 _ 19 rfl rfl) (@Tropic.Op.subRow q8 _ _)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q14 9 q13 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 8 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q11 19 rfl rfl) (Tropic.Op.subRow q8 q11 q10)
   have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 0 _ 19 rfl rfl) x _ (Tropic.spot_intro q8 q14 5 x 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 7 _ 19 rfl rfl)
     (@Tropic.Op.subRow q8 _ x)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q14 _ (@Tropic.Lin.radd q8 q14 q10 _ (@Tropic.spot_intro q8 q14 8 q10 19 rfl rfl) q5 _ (Tropic.spot_intro q8 q14 6 q5 19 rfl rfl) _ _ q15 (@Tropic.Op.subRow q8 _ q5))) _ q21
   have q23 := Tropic.Lin.ofZero _ _ false q11 _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22)
   let q27 := q2.bar
   have q28 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q27 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
   have q29 := Tropic.Step.cmp_link q8 (Scale.v q2.r) q27 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q28)
   have q32 := Tropic.spot_intro q8 q14 11 (Tropic.Step.zero q8) 19 rfl rfl
   have q47 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q12 (q4 - x)) (@Iff.refl _) (@Digits.approx _ p j x m)
   have q50 := Tropic.checked q8 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) 19 rfl rfl
   have q52 := fun (q1 : ¬AlmostLE q3 (x - Slot.t s * HPrime.log p) q5) => have q26 := (fun (q25 : ¬Tropic.Cmp q8 q3 q12 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q29 :); have q38 := (fun (q31 : ¬Tropic.Good q8 false false q13) => have q33 := (Tropic.Op.maxComp q8 q10 (Tropic.Step.zero q8) q31 :); have q34 := (Tropic.Lin.ofGood _ _ false q11 true _ _
     (@Tropic.spot_intro q8 q14 10 _ 19 rfl rfl) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofGood _ _ false q11 true _ _ q32 rfl) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 10))) q34 :); have q36 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q14 _ q11 _ (@Tropic.Lin.radd q8 q14 _ _ (@Tropic.spot_intro q8 q14 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q14 11 _ 19 rfl rfl) q11 _
     (Tropic.spot_intro q8 q14 2 q11 19 rfl rfl) (@Tropic.Op.subRow q8 q11 _))) _ q35 :); (Tropic.Lin.finish q8 q14 false q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro q8 q14 2 q11 19 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q36 0 (@Tropic.checked q8 q14 _ 19 rfl rfl) q30 :) :); have q40 := (fun (q24 : Tropic.Cmp q8 q9 q11 q13) => Tropic.Step.cmp_link _ _ _ _ q24 q30
     (Classical.byContradiction q38) :); have q41 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q14 9 q13 19 rfl rfl) q40 :); have q45 := (fun (q6 : ¬Tropic.Cmp q8 q9 q11 (q4 - x)) =>
     have q42 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q8 q14 0 _ 19 rfl rfl) q6 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) q41 (Tropic.Pack.spot
     (Nat.pow 19 0)) q42 :); (Tropic.Lin.finish q8 q14 false q11 true (Tropic.Pack.spot (Nat.pow 19 2)) (@Tropic.spot_intro q8 _ 2 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot
     (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
     (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q43) 0 (@Tropic.checked q8 q14 _ 19 rfl rfl) q30 :) :); have q46 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q45) q30 :);
     have q48 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q14 1 q12 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 2 q11 19 rfl rfl) (Classical.byContradiction q26) q29 (Tropic.Mag.rootMark q8 q3) :);
     have q49 := (Tropic.Mag.plus _ _ _ _ q48 _ (@Tropic.Mag.weak q8 q14 q3 q9 q11 _ (Tropic.spot_intro q8 q14 2 q11 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 0 (q4 - x) 19 rfl rfl) (Classical.byContradiction q45) q30
     (@Tropic.Mag.twoMark q8 q3)) :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q14 0 (q4 - x) 19 rfl rfl) _ _ (Tropic.spot_intro q8 q14 1 q12 19 rfl rfl) q47 q46 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
   exact Classical.byContradiction q52)

variable {x : ℝˢ}

lemma launch_arc (hx : z.Width x) (l : s.t*p.log ≤ₐ[z.G.v] x) :
    ((z.launch s p x).comp (z.lunar p x s.a s.b)).Surjective :=
  z.floodArc hx (z.model_hull hp hs z.valid_canon)
    (z.plot_launch hp hs hx.strip).paints (z.earth_plain s) (z.plain_roof (z.ghost_for ..))
    (fun _ hc _ => (z.ghost_all hc _).mono (z.ghost_for ..))
    (fun _ _ hy m _ => z.extra_plain hp hs hy m (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _ qi2 _ qi3
                                                     let q2 := z.toParams
                                                     let q3 := q2.toSettings
                                                     let q4 := q3.G
                                                     let q5 := Slot.t s * HPrime.log p
                                                     let q6 := Scale.res q4 q5
                                                     let q7 := Scale.res q4 qi2
                                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                     let q10 := Scale.v q3.u
                                                     let q11 := q3.bar
                                                     let q12 := Tropic.Step.one q9
                                                     have q13 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                     let q14 := Scale.v q3.r
                                                     have q15 := Tropic.Step.cmp_link q9 q14 q11 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                     let q16 := Scale.v (d q2)
                                                     let q17 := Scale.v q3.h
                                                     let q18 := Scale.v q4
                                                     have q19 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 q14) q17) q18)
                                                     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                     let q21 := Scale.R.val (Scale.res q4 x)
                                                     let q22 := x - q21
                                                     let q23 := Scale.R.val q7
                                                     let q24 := Tropic.Op.sub q9 q21 q23
                                                     let q25 := Scale.R.val q6
                                                     let q26 := Tropic.Op.sub q9 q25 q23
                                                     let q27 := q5 - q25
                                                     let q28 := Tropic.Op.sub q9 q23 q21
                                                     let q29 := slotCap q2
                                                     let q30 := floorWide q2
                                                     have q31 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q32 := Tropic.Op.inv q9 2
                                                     let q33 : (Tropic.Basis q9) := { base := 25, env := Tropic.fork q9 15 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11)
                                                                                        (Tropic.fork q9 2 (fun h => q17) fun h => Tropic.Step.cost q9 q17)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q18) fun h => Tropic.Step.cost q9 q18)
                                                                                        (Tropic.fork q9 6 (fun h => x) fun h => q22))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => q24) fun h => q26) (Tropic.fork q9 10
                                                                                        (fun h => q23) fun h => q25)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q5 - x) fun h => q5) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 (max
                                                                                        (q5 - x) 0) (q5 - x)) fun h => max (q5 - x) 0)))) (Tropic.fork q9 23 (Tropic.fork q9 19 (Tropic.fork q9 17 (Tropic.fork q9 16 (fun h => q21) fun h =>
                                                       q27) (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 q23 q25) fun h => q28)) (Tropic.fork q9 21 (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 (Slot.t s) q29) fun h => q29)
                                                       (Tropic.fork q9 22 (fun h => Slot.t s) fun h => HPrime.log p))) (Tropic.fork q9 27 (Tropic.fork q9 25 (Tropic.fork q9 24 (fun h => Tropic.Step.cost q9 q29) fun h => q30)
                                                       (Tropic.fork q9 26 (fun h => Tropic.Step.cost q9 q30) fun h => q16)) (Tropic.fork q9 29 (Tropic.fork q9 28 (fun h => Tropic.Step.cost q9 q16) fun h => 1 / 2) (Tropic.fork q9 30
                                                       (fun h => q32) fun h => Tropic.Op.sub q9 (1 / 2) (HPrime.log p))))) }
                                                     have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 1 q11 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) (And.right (Settings.on_r q3))
                                                       (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q20)
                                                     have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (@gaps_d q2))) q15 _ q34 (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q36 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                     have q37 := @Iff.mp _ (¬Tropic.Cmp q9 q14 q17 q12) (@Iff.refl _) (And.left (And.right q36))
                                                     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ (@Tropic.Mag.plus q9 q33 _ _
                                                       (@Tropic.Mag.marked q9 q33 _ q17 _ (@Tropic.spot_intro q9 q33 3 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q19))) _ (@Tropic.Mag.weak q9 q33 _ _ q17 _
                                                       (Tropic.spot_intro q9 q33 2 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 3 _ 25 rfl rfl) (@Tropic.Step.cost_lb q9 q17) (@Tropic.Step.cmp_z q9 q14 q17 q12 q37)
                                                       (@Tropic.Mag.twoMark q9 _)))
                                                     have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q17 25 rfl rfl) q37 q15 _ q38 (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q40 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q18 q12) (@Iff.refl _) (@And.right _ _ (And.right q36))
                                                     let q41 := Tropic.Step.two q9
                                                     have q42 := Tropic.spot_intro q9 q33 5 (Tropic.Step.cost q9 q18) 25 rfl rfl
                                                     have q43 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 q14) q17) q18)
                                                     have q44 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q9 q33 4 q18 25 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q40) q43
                                                     have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q33 _ q18 _ (@Tropic.spot_intro q9 q33 5 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q18 q19)) _ q44
                                                     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ q45
                                                     have q47 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 4 q18 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (And.right q36))) q15 _ q46 (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q48 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q35 q39) q47
                                                     have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 12 (q5 - x) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 6 x 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 13 q5 25 rfl rfl)
                                                       (Tropic.Op.subRow q9 q5 x)
                                                     have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 14 _ 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 12
                                                       (q5 - x) 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 15 _ 25 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
                                                     have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q26 _ (@Tropic.spot_intro q9 q33 9 q26 25 rfl rfl) q23 _
                                                       (@Tropic.spot_intro q9 q33 10 q23 25 rfl rfl) q25 _ (@Tropic.spot_intro q9 q33 11 q25 25 rfl rfl) (@Tropic.Op.subRow q9 q25 q23))) _ q53
                                                     have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 10 q23 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 16 q21 25 rfl rfl)
                                                       (Tropic.Op.subRow q9 q21 q23)
                                                     have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q33 7 q22 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 16 q21 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 6 x 25 rfl rfl)
                                                       (Tropic.Op.subRow q9 x q21)
                                                     have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q27 _ (@Tropic.spot_intro q9 q33 17 q27 25 rfl rfl) q25 _
                                                       (@Tropic.spot_intro q9 q33 11 q25 25 rfl rfl) q5 _ (Tropic.spot_intro q9 q33 13 q5 25 rfl rfl) (@Tropic.Op.subRow q9 q5 q25))) _ q56
                                                     have q58 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q57)
                                                     have q60 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q9 q33 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 18 _ 25 rfl rfl) q25 _
                                                       (@Tropic.spot_intro q9 q33 11 q25 25 rfl rfl) q23 _ (Tropic.spot_intro q9 q33 10 q23 25 rfl rfl) (@Tropic.Op.subRow q9 q23 q25)) _ (@Tropic.Lin.radd q9 q33 q26 _
                                                       (Tropic.spot_intro q9 q33 9 q26 25 rfl rfl) q23 _ (Tropic.spot_intro q9 q33 10 q23 25 rfl rfl) q25 _ (@Tropic.spot_intro q9 q33 11 q25 25 rfl rfl) (@Tropic.Op.subRow q9 q25 q23)))
                                                     have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q33 _ (@Tropic.Lin.radd q9 q33 q28 _ (Tropic.spot_intro q9 q33 19 q28 25 rfl rfl) q21 _
                                                       (Tropic.spot_intro q9 q33 16 q21 25 rfl rfl) q23 _ (Tropic.spot_intro q9 q33 10 q23 25 rfl rfl) (@Tropic.Op.subRow q9 q23 q21))) _ (@Tropic.Lin.rzNeg q9 q33 _ q55)
                                                     have q77 := fun (q75 : Tropic.Good q9 true true q28) => Iff.mp (Tropic.Op.ltNot q9 q21 q23) (@Iff.mp _ _ (@RTrop.lt q4 _ q7) qi3) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q23 q21) q75)
                                                     have q79 := fun (q71 : ¬Tropic.Promo q9 false q28 q24) => have q73 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl) q71 :);
                                                       have q74 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q72) (Tropic.Pack.spot (Nat.pow 25 8)) q73 :);
                                                       (Tropic.Lin.finish q9 q33 true q28 true (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.spot_intro q9 q33 19 q28 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.swap
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))) (Tropic.Pack.spot
                                                          (Nat.pow 25 8))) q74 0 (@Tropic.checked q9 q33 _ 25 rfl rfl) q77 :)
                                                     have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
                                                     have q84 := fun (q81 : Tropic.Good q9 false false q28) => have q82 := (@Iff.mpr _ (Tropic.Good q9 true true q28) (Tropic.Op.leSub q9 q23 q21) (Tropic.Step.of_zero _ _ true q81) :);
                                                       (Iff.mp (Tropic.Op.ltNot q9 q21 q23) (Iff.mp (@RTrop.lt q4 _ q7) qi3) q82 :)
                                                     have q89 := fun (q87 : q21 = q23) => Tropic.Step.cmp_link _ q41 _ _ q80 q84 (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q21 q23) q87)
                                                     have q90 := Tropic.Op.impApp _ _ (@Scale.R.gap q4 _ q7) (Iff.mpr (@Iff.refl _) q89)
                                                     have q92 := fun (q86 : ¬Tropic.Cmp q9 q18 q12 q24) => @Iff.mp _ (¬¬Grow q18 1 (q21 - q23)) (@Iff.refl _) q90 (@Iff.mpr _ _ (@Iff.refl _) q86)
                                                     have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl) (Classical.byContradiction q92) q15
                                                       (Tropic.Mag.rootMark q9 q18)
                                                     have q96 := fun (q70 : Tropic.Cmp q9 q41 q24 (max (q5 - x) 0)) => have q85 := (Tropic.Step.cmp_link _ _ _ _ q70 (Tropic.Step.cmp_link _ q41 _ _ q80 q84) :);
                                                       have q94 := (Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.weak q9 q33 q18 q41 q24 _ (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 15 _ 25 rfl rfl) q70
                                                       (Tropic.Step.cmp_link _ q41 _ _ q80 q84) (@Tropic.Mag.twoMark q9 q18)) :); have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q33 15 _ 25 rfl rfl) _ _
                                                       (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q85 _ q94 (@Tropic.checked q9 q33 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :)
                                                     have q97 := Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q33 15 _ 25 rfl rfl) q96
                                                     have q102 := Tropic.spot_intro q9 q33 22 (Slot.t s) 25 rfl rfl
                                                     have q103 := Tropic.spot_intro q9 q33 23 (HPrime.log p) 25 rfl rfl
                                                     have q105 := Tropic.Op.ltNot q9 (Tropic.Step.zero q9) (Slot.t s)
                                                     have q107 := fun (q104 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) q105 (Slot.t_pos s) (Tropic.Step.of_zero q9
                                                       (Slot.t s) true q104)
                                                     have q109 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q12 2) (Tropic.Op.oneRow q9)
                                                     have q110 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q33 29 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 30 q32 25 rfl rfl) _ _ q109
                                                     have q111 := Tropic.Lin.rzPlus _ _ _ q110 _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 31 _ 25 rfl rfl) _ _ q103 _ _ (Tropic.spot_intro q9 q33 29 (1 / 2) 25 rfl rfl)
                                                       (@Tropic.Op.subRow q9 _ _))
                                                     have q112 := Tropic.spot_intro q9 q33 31 (Tropic.Op.sub q9 (1 / 2) (HPrime.log p)) 25 rfl rfl
                                                     have q113 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q9 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                     have q116 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                                     have q118 := fun (q108 : ¬Tropic.Cmp q9 q41 q32 (HPrime.log p)) => have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 23)))
                                                       (Tropic.Lin.ofSmall _ _ true _ true _ _ q103 q108) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 31))) (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q112 q113) :);
                                                       have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q111) _ q114 :);
                                                       (Tropic.Lin.finish q9 q33 true q32 true (Tropic.Pack.spot (Nat.pow 25 30)) (Tropic.spot_intro q9 q33 30 q32 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 30)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 25 31)) (Tropic.Pack.spot (Nat.pow 25 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 29))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 25 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 31))))) q115 0 (@Tropic.checked q9 q33 _ 25 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q116) :)
                                                     have q121 := fun (q119 : Tropic.Good q9 false false q32) => Tropic.Op.scalePos _ _ _ _ q116 (Tropic.Step.of_zero _ _ true q119)
                                                     have q122 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q118) q121
                                                     have q123 := Tropic.Step.prod_nz q9 (Slot.t s) (HPrime.log p) q5 rfl q107 q122
                                                     have q124 := Tropic.Mag.ofMul _ _ _ _ q102 _ _ q103 _ _ (Tropic.spot_intro q9 q33 13 q5 25 rfl rfl) rfl q123
                                                     have q125 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9
                                                       (Tropic.Mag.join q9 q18 q10) q29) q30) q16) q14) q17) _ q124
                                                     have q126 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9
                                                       (Tropic.Mag.join q9 q18 q10) q29) q30) q16) q14) q17)
                                                     have q127 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q126)
                                                     have q128 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q127)
                                                     have q129 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q128)
                                                     have q130 := Tropic.Mag.weak _ _ _ _ _ _ q103 _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q122 q129
                                                     have q131 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q29 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                     have q132 := Tropic.spot_intro q9 q33 24 (Tropic.Step.cost q9 q29) 25 rfl rfl
                                                     have q133 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9
                                                       (Tropic.Mag.join q9 q18 q10) q29) q30) q16) q14) q17)
                                                     have q134 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q9 q33 21 q29 25 rfl rfl) _ _ q132 (Tropic.Step.cost_lb q9 q29) (Tropic.Step.cmp_z _ _ _ _ q131) q133
                                                     have q137 := Tropic.spot_intro q9 q33 20 (Tropic.Op.sub q9 (Slot.t s) q29) 25 rfl rfl
                                                     have q138 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t s) q29)) (Tropic.Op.leSub q9 (Slot.t s) q29) (@And.right _ _ (@And.right _ _ hs))
                                                     have q139 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q137 q138
                                                     have q143 := fun (q135 : ¬Tropic.Cmp q9 q41 (Slot.t s) q29) => have q136 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q33 21 q29 25 rfl rfl) q135 :);
                                                       have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) q136 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20))) q139 :);
                                                       have q141 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q33 _ _ _ (@Tropic.Lin.radd q9 q33 _ _ (@Tropic.spot_intro q9 q33 20 _ 25 rfl rfl) q29 _
                                                       (Tropic.spot_intro q9 q33 21 q29 25 rfl rfl) _ _ q102 (@Tropic.Op.subRow q9 _ q29))) _ q140 :);
                                                       (Tropic.Lin.finish q9 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 22)) q102 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 20))
                                                          (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 25 20))))) q141 0 (@Tropic.checked q9 q33 _ 25 rfl rfl) (@Iff.mp _ _ q105 (Slot.t_pos s)) :)
                                                     have q144 := Tropic.Mag.weak _ _ _ _ _ _ q102 _ _ (Tropic.spot_intro q9 q33 21 q29 25 rfl rfl) (Classical.byContradiction q143) q107 q133
                                                     have q145 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q33 _ q29 _ (@Tropic.spot_intro q9 q33 24 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q29 q128)) _
                                                       (Tropic.Mag.plus _ _ _ _ q134 _ q144)
                                                     have q146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q130) _ q145
                                                     have q148 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ (@Tropic.Mag.plus q9 q33 _ _
                                                       (@Tropic.Mag.marked q9 q33 _ q29 _ q132 (@Tropic.Mag.rightMark q9 _ _ q29 q128)) _ q134)
                                                     have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 21 q29 25 rfl rfl) q131 q15 _ q148
                                                       (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q150 := @Iff.mp _ (¬Tropic.Cmp q9 q29 q30 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                     have q151 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q30 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                     have q152 := Tropic.Mag.weak _ _ _ q41 _ _ (Tropic.spot_intro q9 q33 25 q30 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 26 _ 25 rfl rfl) (Tropic.Step.cost_lb q9 q30)
                                                       (Tropic.Step.cmp_z _ _ _ _ q151) q133
                                                     have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q33 _ q30 _ (@Tropic.spot_intro q9 q33 26 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q30
                                                       (Tropic.Mag.leftMark _ _ _ _ q127))) _ q152
                                                     have q154 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ q153
                                                     have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 25 q30 25 rfl rfl) q150 q15 _ q154
                                                       (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q157 := @Iff.mp _ (¬Tropic.Cmp q9 q30 q16 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                     have q158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ (@Tropic.Mag.plus q9 q33 _ _
                                                       (@Tropic.Mag.marked q9 q33 _ q16 _ (@Tropic.spot_intro q9 q33 28 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q16 q127)) _ (@Tropic.Mag.weak q9 q33 _ q41 q16 _
                                                       (Tropic.spot_intro q9 q33 27 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 28 _ 25 rfl rfl) (@Tropic.Step.cost_lb q9 q16) (@Tropic.Step.cmp_z q9 q30 q16 q12 q157) q133))
                                                     have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 27 q16 25 rfl rfl) q157 q15 _ q158
                                                       (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 1 q11 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                       (@gaps_d q2))) q15 _ (@Tropic.Mag.weak q9 q33 _ q14 q11 _ (Tropic.spot_intro q9 q33 1 q11 25 rfl rfl) q12 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) (And.right (Settings.on_r q3))
                                                       (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.rightMark q9 _ _ q14 (Tropic.Mag.leftMark _ _ _ _ q126))) (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ (@Tropic.Mag.plus q9 q33 _ _
                                                       (@Tropic.Mag.marked q9 q33 _ q17 _ (@Tropic.spot_intro q9 q33 3 _ 25 rfl rfl) (@Tropic.Mag.rightMark q9 _ _ q17 q126)) _ (@Tropic.Mag.weak q9 q33 _ q41 q17 _
                                                       (Tropic.spot_intro q9 q33 2 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q9 q33 3 _ 25 rfl rfl) (@Tropic.Step.cost_lb q9 q17) (@Tropic.Step.cmp_z q9 q14 q17 q12 q37) q133))
                                                     have q163 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 2 q17 25 rfl rfl) q37 q15 _ q162
                                                       (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q33 _ _ (@Tropic.Mag.ofOne q9 q33 _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl))) _ (@Tropic.Mag.plus q9 q33 _ _
                                                       (@Tropic.Mag.marked q9 q33 _ q18 _ q42 (@Tropic.Mag.leftMark q9 _ q18 q10 (Tropic.Mag.leftMark _ _ _ _ q128))) _ (@Tropic.Mag.weak q9 q33 _ q41 q18 _
                                                       (Tropic.spot_intro q9 q33 4 q18 25 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q40) q133))
                                                     have q165 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 4 q18 25 rfl rfl) q40 q15 _ q164
                                                       (@Tropic.checked q9 q33 _ 25 rfl rfl)
                                                     have q167 := fun (q101 : ¬Tropic.Cmp q9 q18 q5 q12) => have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _
                                                       (Tropic.spot_intro q9 q33 13 q5 25 rfl rfl) q101 q15 _ q146 (@Tropic.checked q9 q33 _ 25 rfl rfl) :); have q156 := (Tropic.Mag.joinOut _ _ _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q147 q149) q155 :); have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q156 q159) q160 :); have q166 := (Tropic.Mag.joinOut _ _ _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q161 q163) q165 :); (Tropic.Mag.finish _ _ q166 :)
                                                     have q168 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q5) (Classical.byContradiction q167)
                                                     have q169 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q12 q27) (@Iff.refl _) q168
                                                     have q172 := fun (q100 : Tropic.Promo q9 false q24 q27) => have q170 := (Tropic.Step.cmp_link _ q41 _ _ (Tropic.Step.promo_cmp _ _ _ _ q100) (Tropic.Step.cmp_link _ q41 _ _ q80 q84) :);
                                                       have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 17 q27 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) q169 q170 _
                                                       (@Tropic.Mag.plus q9 q33 q18 _ q93 _ (@Tropic.Mag.weak q9 q33 q18 q41 q24 _ (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl) q27 _ (Tropic.spot_intro q9 q33 17 q27 25 rfl rfl)
                                                       (Tropic.Step.promo_cmp _ _ _ _ q100) (Tropic.Step.cmp_link _ q41 _ _ q80 q84) (@Tropic.Mag.twoMark q9 q18))) (@Tropic.checked q9 q33 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :)
                                                     have q173 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 17 q27 25 rfl rfl) q172
                                                     have q176 := Tropic.Lin.ofGood _ _ true q24 false _ _ (@Tropic.spot_intro q9 q33 14 _ 25 rfl rfl) (Tropic.Op.maxX q9 (q5 - x) (Tropic.Step.zero q9))
                                                     have q178 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q79)
                                                     have q189 := fun (q1 : ¬q6 < q7) => have q63 := (fun (q61 : ¬Tropic.Op.le q9 q23 q25) => q1 (@Iff.mpr _ _ (@RTrop.lt q4 q6 q7) (@Iff.mpr _ _ (@Tropic.Op.ltNot q9 q25 q23) q61)) :);
                                                       have q64 := (@Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q23 q25)) (Tropic.Op.leSub q9 q23 q25) (Classical.byContradiction q63) :);
                                                       have q65 := (Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro q9 q33 18 _ 25 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q60 (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 25 18))) q65 :); have q68 := (fun (q59 : ¬Tropic.Good q9 true false q26) => Tropic.Lin.finish q9 q33 true q26 false (Tropic.Pack.spot (Nat.pow 25 9))
                                                       (Tropic.spot_intro q9 q33 9 q26 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 18)) (Tropic.Pack.spot
                                                       (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 18)))) q66 0 (@Tropic.checked q9 q33 _ 25 rfl rfl) q59 :);
                                                       have q69 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q9 q33 9 q26 25 rfl rfl) (Classical.byContradiction q68) :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                       (Nat.pow 25 9)) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))) q97 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q58) _ q98 :);
                                                       have q180 := (fun (q51 : ¬Tropic.Promo q9 true q24 q22) => have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q33 7 q22 25 rfl rfl) q51 :);
                                                       have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 17)) q173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q174 :); have q177 := (Tropic.Lin.plus _ _ _ _
                                                       (Tropic.Pack.spot (Nat.pow 25 14)) q176 _ q175 :); (Tropic.Lin.finish q9 q33 true q24 false (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl)
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
                                                       (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot
                                                       (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot
                                                       (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot
                                                       (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17))
                                                       (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot
                                                       (Nat.pow 25 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 15)))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q99 _ q177) 0 (@Tropic.checked q9 q33 _ 25 rfl rfl) q178 :) :); have q181 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q180) :);
                                                       have q182 := (Tropic.Step.cmp_link _ q41 _ _ q181 (Tropic.Step.cmp_link _ q41 _ _ q80 q84) :); have q184 := (fun (q50 : ¬Tropic.Cmp q9 q18 q12 q22) =>
                                                       have q183 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q33 7 q22 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) q50 q182 _ (@Tropic.Mag.plus q9 q33 q18 _ q93 _
                                                       (@Tropic.Mag.weak q9 q33 q18 q41 q24 _ (Tropic.spot_intro q9 q33 8 q24 25 rfl rfl) q22 _ (Tropic.spot_intro q9 q33 7 q22 25 rfl rfl) q181 (Tropic.Step.cmp_link _ q41 _ _ q80 q84)
                                                       (@Tropic.Mag.twoMark q9 q18))) (@Tropic.checked q9 q33 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q183 :) :); have q186 := (fun (q49 : Tropic.Cmp q9 q18 x q12) => @Iff.mp _
                                                       (¬Tropic.Cmp q9 q18 q12 q22) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) q49) (Classical.byContradiction q184) :); have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) _ _ (Tropic.spot_intro q9 q33 6 x 25 rfl rfl) q186 q15 _ (@Tropic.Mag.weak q9 q33 _ q16 x _ (Tropic.spot_intro q9 q33 6 x 25 rfl rfl) q12 _
                                                       (Tropic.spot_intro q9 q33 0 q12 25 rfl rfl) (@And.right _ _ hx) (@Tropic.Step.cmp_z q9 q18 x q12 q186) (@Tropic.Mag.leftMark q9 _ q16 q14 q20)) (@Tropic.checked q9 q33 _ 25 rfl rfl) :);
                                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q187) :)
                                                     exact Classical.byContradiction q189)))

lemma launch_full (hx : z.Width x) (l : s.t*p.log ≤ₐ[z.G.v] x) :
    (z.launch s p x).Surjective := by
  intro _ u; obtain ⟨v,rfl⟩ := z.launch_arc hp hs hx l u; rw [Hom.comp_apply]; exact ⟨_,rfl⟩

lemma launch₂_full (hx : z.Wide x) : (z.launch₂ s p x).Surjective := by
  have m := z.step_digits hp hx.width.strip
  obtain ⟨h,pos,d,u,k⟩ := z.extra_plain hp hs hx.width m (by (set_option backward.isDefEq.respectTransparency false in
                                                              rename_i qi1 _
                                                              let q2 := z.toParams
                                                              let q3 := q2.toSettings
                                                              let q4 := q3.G
                                                              let q5 := Slot.t s * HPrime.log p
                                                              let q6 := Scale.res q4 q5
                                                              let q7 := Scale.res q4 x
                                                              have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                              let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                              let q11 := Scale.v q4
                                                              let q12 := Tropic.Step.one q10
                                                              let q13 := Scale.v q3.u
                                                              let q14 := q3.bar
                                                              have q15 := @Iff.mp _ (¬Tropic.Cmp q10 q13 q14 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                              let q16 := Scale.v q3.r
                                                              have q17 := Tropic.Step.cmp_link q10 q16 q14 q12 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                              have q18 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (d q2)) q16) (Scale.v q3.h)) q11)
                                                              have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                                                              let q20 := Scale.R.val q7
                                                              let q21 := x - q20
                                                              let q22 := floorWide q2
                                                              let q23 := Tropic.Op.sub q10 q22 q12
                                                              let q24 := Scale.R.val q6
                                                              let q25 := Tropic.Op.sub q10 q24 q20
                                                              let q26 := slotCap q2
                                                              have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                              let q28 := Tropic.Op.inv q10 2
                                                              let q29 := q5 - q24
                                                              let q30 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 11 (Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q21) (Tropic.fork q10 1 (fun h => q12)
                                                                                                  fun h => q22)) (Tropic.fork q10 3 (fun h => q23) (Tropic.fork q10 4 (fun h => x) fun h => q14))) (Tropic.fork q10 8 (Tropic.fork q10 6
                                                                                                  (fun h => Scale.v q3.h) (Tropic.fork q10 7 (fun h => Tropic.Step.cost q10 (Scale.v q3.h)) fun h => q11)) (Tropic.fork q10 9 (fun h =>
                                                                                                  Tropic.Step.cost q10 q11) (Tropic.fork q10 10 (fun h => Tropic.Op.sub q10 q22 x) fun h => q25)))) (Tropic.fork q10 17 (Tropic.fork q10 14
                                                                (Tropic.fork q10 12 (fun h => q20) (Tropic.fork q10 13 (fun h => q24) fun h => Slot.t s)) (Tropic.fork q10 15 (fun h => HPrime.log p) (Tropic.fork q10 16 (fun h => q5) fun h =>
                                                                Tropic.Step.cost q10 q26))) (Tropic.fork q10 20 (Tropic.fork q10 18 (fun h => q26) (Tropic.fork q10 19 (fun h => 1 / 2) fun h => q28)) (Tropic.fork q10 22 (Tropic.fork q10 21
                                                                (fun h => Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) fun h => Tropic.Op.sub q10 (Slot.t s) q26) (Tropic.fork q10 23 (fun h => q29) fun h => Tropic.Op.sub q10 q20 q24)))) }
                                                              have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 5 q14 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) (And.right (Settings.on_r q3))
                                                                (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.rightMark _ _ _ _ q19)
                                                              have q32 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 5 _ 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                (@gaps_d q2))) q17 _ q31 (@Tropic.checked q10 q30 _ 21 rfl rfl)
                                                              have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                              have q34 := @Iff.mp _ (¬Tropic.Cmp q10 q16 (Scale.v q3.h) q12) (@Iff.refl _) (And.left (And.right q33))
                                                              have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q30 _ _ (@Tropic.Mag.ofOne q10 q30 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl))) _ (@Tropic.Mag.plus q10 q30 _ _
                                                                (@Tropic.Mag.marked q10 q30 _ _ _ (@Tropic.spot_intro q10 q30 7 _ 21 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18))) _
                                                                (@Tropic.Mag.weak q10 q30 _ _ _ _ (@Tropic.spot_intro q10 q30 6 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q30 7 _ 21 rfl rfl) (@Tropic.Step.cost_lb q10 _)
                                                                (@Tropic.Step.cmp_z q10 q16 _ q12 q34) (@Tropic.Mag.twoMark q10 _)))
                                                              have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _ (@Tropic.spot_intro q10 q30 6 _ 21 rfl rfl) q34 q17 _ q35
                                                                (@Tropic.checked q10 q30 _ 21 rfl rfl)
                                                              let q37 := Tropic.Step.two q10
                                                              have q38 := Tropic.spot_intro q10 q30 9 (Tropic.Step.cost q10 q11) 21 rfl rfl
                                                              have q39 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.h) q11 q12) (@Iff.refl _) (@And.right _ _ (And.right q33))
                                                              have q40 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Scale.v (d q2)) q16) (Scale.v q3.h)) q11)
                                                              have q41 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q10 q30 8 q11 21 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q39) q40
                                                              have q42 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q30 _ q11 _ (@Tropic.spot_intro q10 q30 9 _ 21 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ q11 q18)) _ q41
                                                              have q43 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q30 _ _ (@Tropic.Mag.ofOne q10 q30 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl))) _ q42
                                                              have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 8 q11 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                (@And.right _ _ (And.right q33))) q17 _ q43 (@Tropic.checked q10 q30 _ 21 rfl rfl)
                                                              have q45 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q36) q44
                                                              have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q30 _ _ (@Tropic.spot_intro q10 q30 10 _ 21 rfl rfl) x _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q22 _
                                                                (@Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) (@Tropic.Op.subRow q10 q22 x)) _ (@Tropic.Lin.rzNeg q10 q30 _ (@Tropic.Lin.radd q10 q30 q23 _
                                                                (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) q12 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) q22 _ (@Tropic.spot_intro q10 q30 2 q22 21 rfl rfl)
                                                                (@Tropic.Op.subRow q10 q22 q12)))
                                                              have q50 := fun (q48 : ¬Tropic.Good q10 true false q12) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                                                              have q51 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) (Classical.byContradiction q50)
                                                              have q52 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q47) (Tropic.Pack.spot (Nat.pow 21 1)) q51
                                                              have q54 := Tropic.spot_intro q10 q30 10 (Tropic.Op.sub q10 q22 x) 21 rfl rfl
                                                              have q55 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q22 x)) (Tropic.Op.leSub q10 q22 x) (@And.right _ _ hx)
                                                              have q59 := fun (q57 : Tropic.Good q10 true true q23) => @Iff.mp (1 < q22) _ (Tropic.Op.ltNot q10 q12 q22) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                                (@Tropic.Op.leSub q10 q22 q12) q57)
                                                              have q61 := fun (q46 : ¬Tropic.Cmp q10 q37 q23 x) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q46 :);
                                                                have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
                                                                (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q54 q55) :); (Tropic.Lin.finish q10 q30 true q23 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 21 2)))))) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q56) 0
                                                                                                                   (@Tropic.checked q10 q30 _ 21 rfl rfl) q59 :)
                                                              have q65 := fun (q62 : Tropic.Good q10 false false q23) => have q63 := (@Iff.mpr _ (Tropic.Good q10 true true q23) (Tropic.Op.leSub q10 q22 q12)
                                                                (Tropic.Step.of_zero _ _ true q62) :); (@Iff.mp (1 < q22) _ (Tropic.Op.ltNot q10 q12 q22) (And.left (gaps_floorWide q2)) q63 :)
                                                              have q66 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q65
                                                              have q67 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) (@And.right _ _ (@And.left _ _ hx)) q66
                                                                (@Tropic.Mag.leftMark q10 _ _ q16 q19)
                                                              have q70 := fun (q8 : ¬Tropic.Cmp q10 q11 x q12) => have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _
                                                                (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q8 q17 _ q67 (@Tropic.checked q10 q30 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q68) :)
                                                              have q71 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q70)
                                                              have q72 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q21) (@Iff.refl _) q71
                                                              have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q30 0 q21 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 12 q20 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl)
                                                                (Tropic.Op.subRow q10 x q20)
                                                              have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q30 _ (@Tropic.Lin.radd q10 q30 q25 _ (@Tropic.spot_intro q10 q30 11 q25 21 rfl rfl) q20 _
                                                                (@Tropic.spot_intro q10 q30 12 q20 21 rfl rfl) q24 _ (@Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) (@Tropic.Op.subRow q10 q24 q20))) _ q74
                                                              have q82 := @Iff.mp _ (¬Tropic.Cmp q10 q26 q22 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                              have q83 := Tropic.spot_intro q10 q30 14 (Slot.t s) 21 rfl rfl
                                                              have q84 := Tropic.spot_intro q10 q30 15 (HPrime.log p) 21 rfl rfl
                                                              have q86 := Tropic.Op.ltNot q10 (Tropic.Step.zero q10) (Slot.t s)
                                                              have q88 := fun (q85 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) q86 (Slot.t_pos s) (Tropic.Step.of_zero q10
                                                                (Slot.t s) true q85)
                                                              have q90 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q10 q12 2) (Tropic.Op.oneRow q10)
                                                              have q91 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q30 19 (1 / 2) 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 20 q28 21 rfl rfl) _ _ q90
                                                              have q92 := Tropic.Lin.rzPlus _ _ _ q91 _ (@Tropic.Lin.radd q10 q30 _ _ (@Tropic.spot_intro q10 q30 21 _ 21 rfl rfl) _ _ q84 _ _ (Tropic.spot_intro q10 q30 19 (1 / 2) 21 rfl rfl)
                                                                (@Tropic.Op.subRow q10 _ _))
                                                              have q93 := Tropic.spot_intro q10 q30 21 (Tropic.Op.sub q10 (1 / 2) (HPrime.log p)) 21 rfl rfl
                                                              have q94 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (1 / 2) (HPrime.log p))) (Tropic.Op.leSub q10 (1 / 2) (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                              have q97 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
                                                              have q99 := fun (q89 : ¬Tropic.Cmp q10 q37 q28 (HPrime.log p)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))
                                                                (Tropic.Lin.ofSmall _ _ true _ true _ _ q84 q89) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q93 q94) :);
                                                                have q96 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q92) _ q95 :);
                                                                (Tropic.Lin.finish q10 q30 true q28 true (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.spot_intro q10 q30 20 q28 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 20)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                   (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 19))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                   (Tropic.Pack.spot (Nat.pow 21 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 21))))) q96 0 (@Tropic.checked q10 q30 _ 21 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q97) :)
                                                              have q102 := fun (q100 : Tropic.Good q10 false false q28) => Tropic.Op.scalePos _ _ _ _ q97 (Tropic.Step.of_zero _ _ true q100)
                                                              have q103 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q99) q102
                                                              have q104 := Tropic.Step.prod_nz q10 (Slot.t s) (HPrime.log p) q5 rfl q88 q103
                                                              have q105 := Tropic.Mag.ofMul _ _ _ _ q83 _ _ q84 _ _ (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl) rfl q104
                                                              have q106 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 q26 q13) _ q105
                                                              have q107 := Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q10 q30 _ q13 _ _ q84 q12 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) (@Tropic.Op.impApp _ _
                                                                (@Settings.on_p q3 p) hp) q103 (@Tropic.Mag.rightMark q10 _ q26 q13 (@Tropic.Mag.rootMark q10 _)))
                                                              have q108 := @Iff.mp _ (¬Tropic.Cmp q10 q13 q26 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                              have q109 := Tropic.spot_intro q10 q30 17 (Tropic.Step.cost q10 q26) 21 rfl rfl
                                                              have q110 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 q26 q13)
                                                              have q111 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q10 q30 18 q26 21 rfl rfl) _ _ q109 (Tropic.Step.cost_lb q10 q26) (Tropic.Step.cmp_z _ _ _ _ q108) q110
                                                              have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q30 _ q26 _ (@Tropic.spot_intro q10 q30 17 _ 21 rfl rfl) (@Tropic.Mag.leftMark q10 _ q26 q13
                                                                (@Tropic.Mag.rootMark q10 _))) _ q111
                                                              have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q30 _ (@Tropic.Lin.radd q10 q30 q23 _ (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) q12 _
                                                                (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) q22 _ (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) (@Tropic.Op.subRow q10 q22 q12))) _ (@Tropic.Lin.rzNeg q10 q30 _
                                                                (@Tropic.Lin.rscale q10 q30 q28 _ (Tropic.spot_intro q10 q30 20 q28 21 rfl rfl) q12 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) 2 1 q97))
                                                              have q117 := @Iff.mp _ (¬Tropic.Cmp q10 q13 q22 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (gaps_floorWide q2)))
                                                              have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 18 q26 21 rfl rfl) q108 q17 _
                                                                (@Tropic.Mag.plus q10 q30 _ _ (@Tropic.Mag.ofUnit q10 q30 _ _ (@Tropic.Mag.ofOne q10 q30 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl))) _ q112)
                                                                (@Tropic.checked q10 q30 _ 21 rfl rfl)
                                                              have q124 := fun (q116 : Tropic.Cmp q10 q37 q22 q28) => have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) _ _
                                                                (Tropic.spot_intro q10 q30 20 q28 21 rfl rfl) q116 (Tropic.Step.cmp_z _ _ _ _ q117) q110 :); have q119 := (Tropic.Mag.plus _ _ _ _ q118 _ (@Tropic.Mag.weak q10 q30 _ q37 q28 _
                                                                (Tropic.spot_intro q10 q30 20 q28 21 rfl rfl) _ _ q84 (Classical.byContradiction q99) q102 q110) :); have q120 := (Tropic.Mag.plus _ _ _ _
                                                                (@Tropic.Mag.weak q10 q30 _ q13 _ _ q84 q12 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q103
                                                                (@Tropic.Mag.rightMark q10 _ q26 q13 (@Tropic.Mag.rootMark q10 _))) _ q119 :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _
                                                                (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q82 q17 _ q120 (@Tropic.checked q10 q30 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q122) :)
                                                              have q125 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q30 20 q28 21 rfl rfl) q124
                                                              have q126 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 20)) q125 2
                                                              have q130 := fun (q113 : ¬Tropic.Cmp q10 q37 q22 q23) => have q115 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) q113 :);
                                                                have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 3)) q115 _ q126 :); have q128 := (Tropic.Lin.plus _ _ _ _ _
                                                                (Tropic.Lin.ofZero _ _ false q22 _ q114) _ q127 :); (Tropic.Lin.finish q10 q30 false q22 false (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl)
                                                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                       (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                                                                                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 20)) 2) (Tropic.Pack.swap
                                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 1)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 20)) 2))) q128 0 (@Tropic.checked q10 q30 _ 21 rfl rfl)
                                                                                                                       (Tropic.Step.cmp_z _ _ _ _ q117) :)
                                                              have q131 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) (Classical.byContradiction q130)
                                                                (Tropic.Step.cmp_z _ _ _ _ q117) q110
                                                              have q134 := Tropic.spot_intro q10 q30 22 (Tropic.Op.sub q10 (Slot.t s) q26) 21 rfl rfl
                                                              have q135 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 (Slot.t s) q26)) (Tropic.Op.leSub q10 (Slot.t s) q26) (@And.right _ _ (@And.right _ _ hs))
                                                              have q136 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q134 q135
                                                              have q140 := fun (q132 : ¬Tropic.Promo q10 true (Slot.t s) q26) => have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q30 18 q26 21 rfl rfl) q132 :);
                                                                have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18))) q133 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22))) q136 :);
                                                                have q138 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q30 _ _ _ (@Tropic.Lin.radd q10 q30 _ _ (@Tropic.spot_intro q10 q30 22 _ 21 rfl rfl) q26 _
                                                                (Tropic.spot_intro q10 q30 18 q26 21 rfl rfl) _ _ q83 (@Tropic.Op.subRow q10 _ q26))) _ q137 :);
                                                                (Tropic.Lin.finish q10 q30 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 21 14)) q83 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 22))
                                                                   (Tropic.Pack.spot (Nat.pow 21 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 18)))
                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 22))))) q138 0 (@Tropic.checked q10 q30 _ 21 rfl rfl) (@Iff.mp _ _ q86 (Slot.t_pos s)) :)
                                                              have q141 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140)
                                                              have q142 := Tropic.Mag.weak _ _ _ q37 _ _ q83 _ _ (Tropic.spot_intro q10 q30 18 q26 21 rfl rfl) q141 q88 q110
                                                              have q154 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q10 q30 _ (@Tropic.Lin.radd q10 q30 q29 _ (Tropic.spot_intro q10 q30 23 q29 21 rfl rfl) q24 _
                                                                (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q5 _ (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl) (@Tropic.Op.subRow q10 q5 q24)))
                                                              have q168 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) (Classical.byContradiction q61) q65
                                                                (Tropic.Mag.twoMark q10 q11)
                                                              have q174 := fun (q76 : Tropic.Promo q10 true x q24) => have q79 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76) q66 :);
                                                                have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) (@Scale.R.mod q4 q6) q79
                                                                (Tropic.Mag.rootMark q10 q11) :); have q147 := (fun (q81 : Tropic.Cmp q10 q37 q24 q5) => have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q131 _ q142) _
                                                                (@Tropic.Mag.plus q10 q30 _ _ (@Tropic.Mag.weak q10 q30 _ q37 q23 _ (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) x _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl)
                                                                (Classical.byContradiction q61) q65 q110) _ (@Tropic.Mag.plus q10 q30 _ _ (@Tropic.Mag.weak q10 q30 _ q37 q24 _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q5 _
                                                                (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl) q81 q79 q110) _ (@Tropic.Mag.weak q10 q30 _ q37 x _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q24 _
                                                                (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) q66 q110))) :); have q144 := (Tropic.Mag.plus _ _ _ _
                                                                (Tropic.Mag.plus _ _ _ _ q107 _ q112) _ q143 :); have q145 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _
                                                                (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q82 q17 _ q144 (@Tropic.checked q10 q30 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q145 q122) :) :);
                                                                have q148 := (Tropic.Mag.strong _ _ q11 _ _ _ (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q147 q104 :); have q150 := (fun
                                                                (q78 : ¬Tropic.Cmp q10 q11 q5 q12) => have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _
                                                                (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl) q78 q17 _ (Tropic.Mag.plus _ _ _ _ q80 _ q148) (@Tropic.checked q10 q30 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q149 :) :);
                                                                have q151 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q5) (Classical.byContradiction q150) :); have q152 := (@Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q29) (@Iff.refl _) q151 :);
                                                                have q161 := (fun (q155 : Tropic.Promo q10 true q24 q5) => have q156 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q30 _ q37 q23 _
                                                                (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) x _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) (Classical.byContradiction q61) q65 q110) _ (@Tropic.Mag.plus q10 q30 _ _
                                                                (@Tropic.Mag.weak q10 q30 _ q37 q24 _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q5 _ (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl)
                                                                (@Tropic.Step.promo_cmp q10 q24 q5 _ q155) q79 q110) _ (@Tropic.Mag.weak q10 q30 _ q37 x _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q24 _
                                                                (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) q66 q110)) :); have q157 := (Tropic.Mag.plus _ _ _ _
                                                                (Tropic.Mag.plus _ _ _ _ q131 _ q142) _ q156 :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q112) _ q157 :);
                                                                have q159 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q82 q17 _ q158
                                                                (@Tropic.checked q10 q30 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q122) :) :); have q162 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                (Tropic.spot_intro q10 q30 16 q5 21 rfl rfl) q161 :); have q172 := (fun (q77 : ¬Tropic.Good q10 true true q24) => have q166 := (fun (q153 : ¬Tropic.Promo q10 false q24 q29) =>
                                                                have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q30 23 q29 21 rfl rfl) q153 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 16))) q162 (Tropic.Pack.spot (Nat.pow 21 23)) q163 :); (Tropic.Lin.finish q10 q30 true q24 true (Tropic.Pack.spot (Nat.pow 21 13))
                                                                (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.Pack.spot
                                                                (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.spot
                                                                (Nat.pow 21 23)))) (Tropic.Lin.plus _ _ _ _ _ q154 _ q164) 0 (@Tropic.checked q10 q30 _ 21 rfl rfl) q77 :) :); have q167 := (Tropic.Step.promo_cmp _ _ _ _
                                                                (Classical.byContradiction q166) :); have q169 := (Tropic.Mag.plus _ _ _ _ q168 _ (@Tropic.Mag.plus q10 q30 q11 _ (@Tropic.Mag.weak q10 q30 q11 q37 q24 _
                                                                (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q29 _ (Tropic.spot_intro q10 q30 23 q29 21 rfl rfl) q167 q79 (Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q30 q11 q37 x _
                                                                (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q24 _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76) q66 (Tropic.Mag.twoMark q10 q11))) :);
                                                                have q170 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q30 q11 _ (@Tropic.Mag.strong q10 q30 q11 q26 q12 _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) q22 _
                                                                (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q82 q17) _ (@Tropic.Mag.weak q10 q30 q11 q37 q22 _ (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q23 _
                                                                (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) (Classical.byContradiction q130) (Tropic.Step.cmp_z _ _ _ _ q117) (@Tropic.Mag.twoMark q10 q11))) _ q169 :);
                                                                have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q30 23 q29 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) q152
                                                                (Tropic.Step.cmp_link _ q37 _ _ q167 q79) _ q170 (@Tropic.checked q10 q30 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q171 :) :);
                                                                (Tropic.Step.promo_sign _ _ _ _ q76 (Classical.byContradiction q172) :)
                                                              have q175 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q174
                                                              have q176 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true x _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))) q175
                                                              have q179 := Tropic.Lin.ofZero _ _ true q25 _ (@Tropic.Lin.rzPlus q10 q30 _ (@Tropic.Lin.radd q10 q30 _ _ (@Tropic.spot_intro q10 q30 24 _ 21 rfl rfl) q24 _
                                                                (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl) q20 _ (Tropic.spot_intro q10 q30 12 q20 21 rfl rfl) (@Tropic.Op.subRow q10 q20 q24)) _ (@Tropic.Lin.radd q10 q30 q25 _
                                                                (Tropic.spot_intro q10 q30 11 q25 21 rfl rfl) q20 _ (Tropic.spot_intro q10 q30 12 q20 21 rfl rfl) q24 _ (Tropic.spot_intro q10 q30 13 q24 21 rfl rfl)
                                                                (@Tropic.Op.subRow q10 q24 q20)))
                                                              have q196 := fun (q193 : Tropic.Good q10 true true x) => have q194 := (Tropic.Step.sign_zero q10 x (@And.left _ _ (@And.left _ _ hx)) q193 :);
                                                                (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q61) q65 q194 :)
                                                              have q201 := Tropic.checked q10 q30 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) 21 rfl rfl
                                                              have q203 := fun (q1 : ¬q6 < q7) => have q182 := (fun (q180 : ¬Tropic.Op.le q10 q20 q24) => q1 (@Iff.mpr _ _ (@RTrop.lt q4 q6 q7) (@Iff.mpr _ _
                                                                (@Tropic.Op.ltNot q10 q24 q20) q180)) :); have q183 := (@Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q20 q24)) (Tropic.Op.leSub q10 q20 q24)
                                                                (Classical.byContradiction q182) :); have q184 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q10 q30 24 _ 21 rfl rfl) q183 :);
                                                                have q185 := (Tropic.Lin.plus _ _ _ _ _ q179 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 24))) q184 :); have q187 := (fun (q178 : ¬Tropic.Good q10 true false q25) =>
                                                                Tropic.Lin.finish q10 q30 true q25 false (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q10 q30 11 q25 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 24)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13))))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 21 24)))) q185 0 (@Tropic.checked q10 q30 _ 21 rfl rfl) q178 :); have q189 := (fun (q177 : Tropic.Promo q10 false x q25) =>
                                                                Tropic.Step.promo_sign _ _ _ _ q177 (Classical.byContradiction q187) :); have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q30 11 q25 21 rfl rfl) q189 :);
                                                                have q198 := (fun (q73 : ¬Tropic.Promo q10 true x q21) => have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q30 0 q21 21 rfl rfl) q73 :);
                                                                have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 11)) q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q191 :);
                                                                (Tropic.Lin.finish q10 q30 true x true (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 4))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 21 0))))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q192) 0 (@Tropic.checked q10 q30 _ 21 rfl rfl) q196 :) :); have q199 := (Tropic.Step.promo_cmp _ _ _ _
                                                                (Classical.byContradiction q198) :); have q200 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q30 q11 _ (@Tropic.Mag.strong q10 q30 q11 q26 q12 _
                                                                (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) q22 _ (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q82 q17) _ (@Tropic.Mag.weak q10 q30 q11 q37 q22 _
                                                                (Tropic.spot_intro q10 q30 2 q22 21 rfl rfl) q23 _ (Tropic.spot_intro q10 q30 3 q23 21 rfl rfl) (Classical.byContradiction q130) (Tropic.Step.cmp_z _ _ _ _ q117)
                                                                (Tropic.Mag.twoMark q10 q11))) _ (@Tropic.Mag.plus q10 q30 q11 _ q168 _ (@Tropic.Mag.weak q10 q30 q11 q37 x _ (Tropic.spot_intro q10 q30 4 x 21 rfl rfl) q21 _
                                                                (Tropic.spot_intro q10 q30 0 q21 21 rfl rfl) q199 q66 (Tropic.Mag.twoMark q10 q11))) :); have q202 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                (Tropic.spot_intro q10 q30 0 q21 21 rfl rfl) _ _ (Tropic.spot_intro q10 q30 1 q12 21 rfl rfl) q72 (Tropic.Step.cmp_link _ q37 _ _ q199 q66) _ q200 q201 :);
                                                                (Tropic.Mag.finish _ _ q202 :)
                                                              exact Classical.byContradiction q203))
  have a := z.earth_plain (p := p) s
  have b := z.model_hull₂ hp hs
  exact flood (z.model_stage₂ m) b pos u
    (sup_le (((Wind.mono _ a).trans k).trans le_sup_right)
      ((Wind.mono _ a).trans le_sup_left))
    (le_antisymm (sup_le b.le a) (z.plain_roof (z.ghost_for ..)))
    ((z.plot_launch₂ hp hs hx.width.strip).paints.mono le_sup_left)

end Boat
end OAI.NumberTheory.RankCircuits.Square
