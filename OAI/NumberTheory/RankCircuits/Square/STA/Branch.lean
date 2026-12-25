-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.MaskPole
public import OAI.NumberTheory.RankCircuits.Square.STA.Dyad

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees
namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

open Terrace

variable {A : z.branch}

theorem slot_br_transfer (hs : z.Live s)
    {c} {M₀ N₀ : Swatch}
    (h : (z.slot s x M₀).Budget z.u (z.slot s y N₀) (z.br s A) c)
    (hr : z.r.Mod c) (hm₀ : z.Worn M₀) (hn₀ : z.Worn N₀)
    (hm : z.Worn M) (hn : z.Worn N) (hc : z.CheapB A)
    (k : z.Route s M N A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) c :=
  z.slot_transfer hs hs h hr hm₀ hn₀ hm hn fun p hp =>
    ⟨_,z.slot_spec_br hs hp x y (hm p hp) (hn p hp) hc (k p hp)⟩
set_option maxHeartbeats 4000000 in
theorem slot_br_dyad (hs : s.Mod z.u) (hd : z.Dyad s)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M) (hn : z.Worn N)
    (ha : z.OkB A) (w : x + z.htB A ≤ₐ[z.u.v] y) (k : z.Route s M N A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) (z.tax s) := by
  have hy' : z.u.Mod (x + z.htB A) := by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toParams
                                          let q3 := q2.toSettings
                                          let q4 := q3.u
                                          let q5 := htB q2 A
                                          let q6 := x + q5
                                          have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                          let q9 := Tropic.Step.two q8
                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q8 q9 (Scale.v q3.G) (Tropic.Step.one q8)) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                          have q11 := Tropic.Step.cmp_link q8 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q8) (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                          let q13 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => Tropic.Step.one q8) fun h => q6) (Tropic.fork q8 2 (fun h => max (q6 - y) 0)
                                                                             fun h => q5)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => x) fun h => q6 - y) (Tropic.fork q8 6 (fun h => y) fun h => Tropic.Op.sub q8 (max (q6 - y) 0)
                                            (q6 - y))) }
                                          have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q13 5 (q6 - y) 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl)
                                            (Tropic.Op.subRow q8 q6 y)
                                          have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q8 q13 _ _ (@Tropic.spot_intro q8 q13 7 _ 15 rfl rfl) _ _ (Tropic.spot_intro q8 q13 5 (q6 - y) 15 rfl rfl) _ _
                                            (@Tropic.spot_intro q8 q13 2 _ 15 rfl rfl) (@Tropic.Op.subRow q8 _ _))
                                          have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 _ _ (@Tropic.Lin.radd q8 _ x _ (@Tropic.spot_intro q8 _ 4 x 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 _ 3 q5 15 rfl rfl) q6 _
                                            (@Tropic.spot_intro q8 _ 1 q6 15 rfl rfl) rfl)) _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15)
                                          have q18 := Tropic.spot_intro q8 q13 0 (Tropic.Step.one q8) 15 rfl rfl
                                          have q20 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q8 q13 _ (@Tropic.Lin.radd q8 q13 x _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q5 _ (@Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) q6 _
                                            (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) rfl))
                                          have q44 := Tropic.Lin.ofGood _ _ true q5 false _ _ (@Tropic.spot_intro q8 q13 7 _ 15 rfl rfl) (@Tropic.Op.maxX q8 _ _)
                                          have q54 := Tropic.spot_intro q8 q13 2 (max (q6 - y) 0) 15 rfl rfl
                                          have q55 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q4) (Tropic.Step.one q8) (max (q6 - y) 0)) (@Iff.refl _) w
                                          have q58 := Tropic.checked q8 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                          have q60 := fun (q1 : ¬Scale.Mod q4 q6) => have q24 := (fun (q21 : Tropic.Cmp q8 q9 q6 x) => have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q13 _ _ x _
                                            (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) _ _ q18 hx (@Tropic.Step.cmp_link q8 q9 q6 x q21 (@Tropic.Step.cmp_z q8 _ q6 _ q1)) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q6 _
                                            (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) x _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q21 (@Tropic.Step.cmp_z q8 _ q6 _ q1) (@Tropic.Mag.twoMark q8 _)) :);
                                            have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q22 (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q23 :) :);
                                            have q25 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q24 :); have q29 := (fun (q19 : ¬Tropic.Cmp q8 q9 q6 q5) =>
                                            have q26 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) q19 :); have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 4)) q25
                                            (Tropic.Pack.spot (Nat.pow 15 3)) q26 :); (Tropic.Lin.finish q8 q13 false q6 false (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) (@Tropic.Step.cmp_z q8 _ q6 _ q1) :) :);
                                            have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) :); have q35 := (fun (q17 : Tropic.Promo q8 false q5 x) =>
                                            have q31 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q17) q30 :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) _ _ q18 hx q31
                                            (@Tropic.Mag.rootMark q8 _) :); have q33 := (Tropic.Mag.plus _ _ _ _ q32 _ (@Tropic.Mag.plus q8 q13 _ _ (@Tropic.Mag.weak q8 q13 _ q9 q6 _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q5 _
                                            (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q5 _
                                            (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) x _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q17) q30 (@Tropic.Mag.twoMark q8 _))) :);
                                            have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q33 (@Tropic.checked q8 q13 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q34 :) :);
                                            have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 4 x 15 rfl rfl) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q16) (Tropic.Pack.spot
                                            (Nat.pow 15 4)) q36 :); have q41 := (fun (q38 : Tropic.Promo q8 true q5 y) => have q39 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q13 _ _ y _
                                            (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) _ _ q18 hy (@Tropic.Step.cmp_link q8 q9 q5 y (@Tropic.Step.promo_cmp q8 q5 y _ q38) q30) (@Tropic.Mag.rootMark q8 _)) _ (@Tropic.Mag.plus q8 q13 _ _
                                            (@Tropic.Mag.weak q8 q13 _ q9 q6 _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1)
                                            (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) y _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) (@Tropic.Step.promo_cmp q8 q5 y _ q38) q30
                                            (@Tropic.Mag.twoMark q8 _))) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q39 (@Tropic.checked q8 q13 _ 15 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ q40 :) :); have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q13 6 y 15 rfl rfl) q41 :); have q50 := (fun (q47 : Tropic.Good q8 true true q5) =>
                                            have q48 := (Tropic.Step.sign_zero q8 q5 (htB_nonneg q2 A) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1) q48 :) :); have q52 := (fun
                                            (q12 : ¬Tropic.Promo q8 true q5 (max (q6 - y) 0)) => have q43 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q8 q13 2 _ 15 rfl rfl) q12 :); have q45 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q43 (Tropic.Pack.spot (Nat.pow 15 7)) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 6))) q42 _ q45 :); (Tropic.Lin.finish q8 q13 true q5 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q8 _ 3 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))) (Tropic.Pack.spot (Nat.pow 15 4)))
                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 7)))))
                                            (Tropic.Lin.plus _ _ _ _ _ q37 _ q46) 0 (@Tropic.checked q8 q13 _ 15 rfl rfl) q50 :) :); have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :);
                                            have q56 := (Tropic.Mag.strong _ _ (Scale.v q4) _ _ _ q54 _ _ q18 q55 (Tropic.Step.cmp_link _ q9 _ _ q53 q30) :); have q57 := (Tropic.Mag.plus _ _ _ _ q56 _ (@Tropic.Mag.plus q8 q13 _ _
                                            (@Tropic.Mag.weak q8 q13 _ q9 q6 _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) (Classical.byContradiction q29) (@Tropic.Step.cmp_z q8 _ q6 _ q1)
                                            (@Tropic.Mag.twoMark q8 _)) _ (@Tropic.Mag.weak q8 q13 _ q9 q5 _ (Tropic.spot_intro q8 q13 3 q5 15 rfl rfl) _ _ q54 q53 q30 (@Tropic.Mag.twoMark q8 _))) :);
                                            have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ q18 _ _ (Tropic.spot_intro q8 q13 1 q6 15 rfl rfl) q1 q11 _ q57 q58 :); (Tropic.Mag.finish _ _ q59 :)
                                          exact Classical.byContradiction q60)
  have ls : z.Live s := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := q2.toSettings
                            let q6 := slotCap q2
                            let q7 := Tropic.Step.one q4
                            have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                            let q9 := Tropic.Step.two q4
                            have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                            have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                            let q13 := HB.a (Slot.I s)
                            let q14 := Tropic.Step.zero q4
                            let q15 := (Slot.a s)⁻¹
                            have q19 := fun (q12 : Tropic.Good q4 false false q13) => have q16 := (Iff.mpr (Tropic.Step.inv_good q4 q13 q15 rfl false false) q12 :); have q17 := (Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true true)
                              (Tropic.Step.of_zero q4 q15 true q16) :); (@Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) q17 :)
                            let q20 := Tropic.Op.sub q4 q6 q7
                            let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                            have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q23 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            let q24 := Tropic.Op.sub q4 q15 q6
                            let q25 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q6) fun h => q13)) (Tropic.fork q4 3 (fun h => q20)
                                                               (Tropic.fork q4 4 (fun h => q21) fun h => HB.b (Slot.I s)))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => 2 * Slot.a s) (Tropic.fork q4 7 (fun h => q23) fun h => q15))
                              (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q24) fun h => Tropic.Op.sub q4 (Slot.t s) q6) (Tropic.fork q4 11 (fun h => Slot.t s) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q13))) }
                            have q26 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (And.left hs) q19 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                            have q30 := fun (q28 : Tropic.Cmp q4 q9 q6 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q4 q25 _ _ q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _
                              (@Tropic.Mag.weak q4 q25 _ q9 q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q28 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _))
                              (@Tropic.checked q4 q25 _ 19 rfl rfl))
                            have q31 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q30
                            have q36 := fun (q27 : ¬Tropic.Cmp q4 q9 q6 q20) => have q32 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q27 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 19 0))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q32 :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q25 _ q6 _ (@Tropic.Lin.radd q4 q25 q20 _
                              (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ q33 :);
                              (Tropic.Lin.finish q4 q25 false q6 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                 (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 19 3))))) q34 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :)
                            have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Classical.byContradiction q36) (Tropic.Step.cmp_z _ _ _ _ q8)
                              (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                            have q39 := Tropic.spot_intro q4 q25 6 (2 * Slot.a s) 19 rfl rfl
                            have q40 := Tropic.Op.scaleMul q4 2 q13 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                            have q41 := Tropic.Lin.rscale _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q40
                            have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q21 _ (@Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q25 5 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q41)
                            have q43 := Tropic.spot_intro q4 q25 5 (HB.b (Slot.I s)) 19 rfl rfl
                            have q44 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ q39 _ _ q43 q44
                            have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q20 _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) q7 _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)))
                            have q47 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                            have q50 := fun (q48 : ¬Tropic.Good q4 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
                            have q51 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (Classical.byContradiction q50)
                            have q52 := Tropic.Lin.plus _ _ _ _ _ q47 (Tropic.Pack.spot (Nat.pow 19 0)) q51
                            have q57 := fun (q54 : Tropic.Good q4 false false q20) => have q55 := (@Iff.mpr _ (Tropic.Good q4 true true q20) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q54) :);
                              (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q55 :)
                            have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q43 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                            have q61 := Tropic.Lin.rzPlus _ _ _ q60 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 q24 _ (@Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q15 _
                              (@Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (@Tropic.Op.subRow q4 q15 q6)))
                            have q62 := Tropic.Lin.rzPlus _ _ _ q61 _ (@Tropic.Lin.rzPlus q4 q25 _ q41 _ (@Tropic.Lin.rzNeg q4 q25 _ q45))
                            have q65 := fun (q63 : ¬Tropic.Good q4 true false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.sign_cover q4 q15 q63))
                            have q66 := Iff.mp (Tropic.Step.inv_good q4 q13 q15 rfl true false) (Classical.byContradiction q65)
                            have q67 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q66
                            have q68 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 2)) q67 2
                            have q69 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q62) _ q68
                            have q73 := fun (q71 : Tropic.Good q4 false false q15) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q14 q13) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q13 q15 rfl true true) (@Tropic.Step.of_zero q4 q15 _ q71))
                            have q74 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q73 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                            have q80 := Tropic.spot_intro q4 q25 11 (Slot.t s) 19 rfl rfl
                            have q83 := fun (q81 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                              (Slot.t s) true q81)
                            have q84 := Tropic.Mag.weak _ _ _ _ _ _ q80 _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q83 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                            have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Tropic.Op.subRow q4 q15 q6)
                            have q87 := Tropic.Lin.rzPlus _ _ _ q86 _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) _ _ q80
                              (@Tropic.Op.subRow q4 _ q6)))
                            have q88 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) (Classical.byContradiction q65)
                            have q89 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q24 _ q87) (Tropic.Pack.spot (Nat.pow 19 8)) q88
                            have q113 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q25 _ (@Tropic.Lin.radd q4 q25 _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) q13 _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) _ _ q43
                              (@Tropic.Op.subRow q4 _ q13))) _ (@Tropic.Lin.rzPlus q4 q25 _ (Tropic.Lin.rzNeg _ _ _ q41) _ q45)
                            have q117 := fun (q115 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q13)) => Iff.mp (Tropic.Op.ltNot q4 q13 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q13)
                              (@Tropic.Step.sign_cover q4 _ q115))
                            have q118 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q4 q25 12 _ 19 rfl rfl) (Classical.byContradiction q117)
                            have q136 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            have q137 := @Iff.mp _ (Tropic.Good q4 true true q23) q136 (b_le s)
                            have q138 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q137
                            have q143 := fun (q141 : Tropic.Good q4 true true q20) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q141)
                            have q149 := fun (q1 : ¬Live q2 s) => have q132 := (fun (q53 : Tropic.Promo q4 false q20 q21) => have q58 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _
                              (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q57 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q77 := (fun (q70 : Tropic.Cmp q4 q9 q21 q15) =>
                              have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q37) _ (@Tropic.Mag.plus q4 q25 _ _ q58 _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q15 _
                              (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q70 (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                              have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q75 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q76 :) :); have q78 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 8 q15 19 rfl rfl) q77 :); have q98 := (Tropic.Step.cmp_link _ q9 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q53) q57 :); have q104 := (fun (q79 : Tropic.Promo q4 false q21 q24) => have q93 := (fun (q90 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) =>
                              have q91 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q15 q6) (@Tropic.Step.sign_cover q4 q24 (@Tropic.Step.promo_sign q4 q21 q24 _ q79))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                              (@Tropic.Step.sign_cover q4 _ q90)) :); have q92 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q21 (@Tropic.Step.promo_sign q4 q20 q21 _ q53))) q91 :); (q1 q92 :) :);
                              have q94 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q4 q25 10 _ 19 rfl rfl) (Classical.byContradiction q93) :); have q97 := (fun (q85 : ¬Tropic.Cmp q4 q9 q24 (Slot.t s)) =>
                              have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q80 q85) (Tropic.Pack.spot (Nat.pow 19 10)) q94 :);
                              (Tropic.Lin.finish q4 q25 true q24 false (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 11)))))) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 11))) (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q95) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q79) :) :);
                              have q99 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q79) q98 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) _ _ q80
                              (Classical.byContradiction q97) q99 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q101 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q25 _ q9 q21 _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q24 _
                              (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q21 q24 _ q79) (@Tropic.Step.cmp_link q4 q9 q20 q21 (Tropic.Step.promo_cmp _ _ _ _ q53) q57) (Tropic.Mag.twoMark q4
                              (Scale.v q5.u))) _ q100 :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q84 _ q37) _ (Tropic.Mag.plus _ _ _ _ q58 _ q101) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q102 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q103 :) :);
                              have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 9 q24 19 rfl rfl) q104 :); have q110 := (fun (q59 : ¬Tropic.Cmp q4 q9 q21 q23) => have q106 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                              (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) q59 :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 9)) q105 (Tropic.Pack.spot (Nat.pow 19 7)) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q78 _ q107 :); (Tropic.Lin.finish q4 q25 true q21 false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))))
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q108) 0
                              (@Tropic.checked q4 q25 _ 19 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q53) :) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) _ _
                              (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Classical.byContradiction q110) q98 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q124 := (fun (q121 : Tropic.Good q4 true false q23) =>
                              have q122 := (Tropic.Step.sign_zero _ _ q121 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 q122 :) :); have q126 := (fun
                              (q112 : ¬Tropic.Cmp q4 q9 q23 q13) => have q114 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q112 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 19 2))) q114 (Tropic.Pack.spot (Nat.pow 19 12)) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q113) _ q119 :);
                              (Tropic.Lin.finish q4 q25 true q23 false (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot
                              (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 12)))) q120 0
                              (@Tropic.checked q4 q25 _ 19 rfl rfl) q124 :) :); have q127 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) q98 :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q25 7 q23 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q126) q127 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                              have q129 := (Tropic.Mag.plus _ _ _ _ q58 _ (Tropic.Mag.plus _ _ _ _ q111 _ q128) :); have q130 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q25 _ _ q26 _ q37) _ q129 :);
                              have q131 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q25 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 1 q6 19 rfl rfl) q8 q11 _ q130 (@Tropic.checked q4 q25 _ 19 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q131 :) :); have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q25 4 q21 19 rfl rfl) q132 :); have q145 := (fun (q38 : ¬Tropic.Cmp q4 q9 q20 q13) =>
                              have q134 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) q38 :); have q135 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q134 2 :);
                              have q139 := (Tropic.Lin.plus _ _ _ _ _ q135 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q138 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 4)) q133 _ q139 :);
                              (Tropic.Lin.finish q4 q25 true q20 true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                              (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.plus (Tropic.Pack.times
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q140) 0 (@Tropic.checked q4 q25 _ 19 rfl rfl) q143 :) :);
                              have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q25 3 q20 19 rfl rfl) _ _ (Tropic.spot_intro q4 q25 2 q13 19 rfl rfl) (Classical.byContradiction q145) q57 (Tropic.Mag.twoMark q4
                              (Scale.v q5.u)) :); have q147 := (Tropic.Mag.plus _ _ _ _ q26 _ (Tropic.Mag.plus _ _ _ _ q37 _ q146) :); have q148 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) _ _
                              (@Tropic.spot_intro _ _ 1 _ 19 rfl rfl) q8 q11 _ q147 (@Tropic.checked q4 q25 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q148 :)
                            exact Classical.byContradiction q149)
  have hc : z.CheapB A := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.two q4
                              let q6 := q2.toSettings
                              let q7 := Tropic.Step.one q4
                              have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q9 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                              let q11 := priceB q2 A
                              let q12 := Scale.v (Params.d q2)
                              have q13 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 5 (Tropic.Op.sub q4 q11 (htB q2 A)) 11 rfl rfl
                              have q14 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 6 (htB q2 A) 11 rfl rfl
                              have q15 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 1 q11 11 rfl rfl
                              have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q4 q11 (htB q2 A))
                              have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ x _ (@Tropic.spot_intro q4 _ 7 x 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 _ 2 _ 11 rfl rfl) rfl)
                              have q18 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                              have q19 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q11 (htB q2 A))) (@Tropic.Op.leSub q4 q11 _) (priceB_le _ ha)
                              have q20 := Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q13 q19)
                              have q24 := @Iff.mp _ (¬Tropic.Cmp q4 (floorWide q2) q12 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                              have q25 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 3 q12 11 rfl rfl
                              have q26 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 4 (Tropic.Step.cost q4 q12) 11 rfl rfl
                              have q27 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q12 (Scale.v q6.u))
                              have q28 := Tropic.Mag.weak _ _ _ q5 _ _ q25 _ _ q26 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q24) q27
                              have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q12 _ (@Tropic.spot_intro q4 _ 4 _ 11 rfl rfl) (@Tropic.Mag.leftMark q4 _ q12 _ (@Tropic.Mag.rootMark q4 _))) _ q28
                              have q30 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl))) _ q29
                              have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 3 q12 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q9 _ q30
                                (@Tropic.checked q4 _ _ 11 rfl rfl)
                              have q34 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 7 x 11 rfl rfl
                              have q35 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 2 (x + htB q2 A) 11 rfl rfl
                              have q44 := Tropic.spot_intro q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) 0 q7 11 rfl rfl
                              have q45 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q12 (Scale.v q6.u))
                              have q48 := Tropic.checked q4 ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5
                                (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                              have q51 := fun (q1 : ¬CheapB q2 A) => have q33 := (fun (q21 : Tropic.Promo q4 false q11 x) => have q22 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ x _ (@Tropic.spot_intro q4 _ 7 x 11 rfl rfl) q7 _
                                (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl) hx (@Tropic.Step.cmp_link q4 q5 q11 x (@Tropic.Step.promo_cmp q4 q11 x _ q21) (@Tropic.Step.cmp_z q4 q12 q11 q7 q1)) (@Tropic.Mag.rightMark q4 _ q12 _
                                (@Tropic.Mag.rootMark q4 _))) _ (@Tropic.Mag.weak q4 _ _ q5 q11 _ q15 x _ (@Tropic.spot_intro q4 _ 7 x 11 rfl rfl) (@Tropic.Step.promo_cmp q4 q11 x _ q21) (@Tropic.Step.cmp_z q4 q12 q11 q7 q1)
                                (@Tropic.Mag.twoMark q4 _)) :); have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl) _ _ q15 q1 q9 _ q22 (@Tropic.checked q4 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
                                (Tropic.Mag.joinOut _ _ _ _ q23 q31) :) :); have q39 := (fun (q37 : Tropic.Good q4 true true q11) => have q38 := (Tropic.Step.sign_zero q4 q11 (priceB_nonneg q2 A) q37 :);
                                (Tropic.Step.cmp_z q4 q12 q11 q7 q1 q38 :) :); have q41 := (fun (q10 : ¬Tropic.Promo q4 true q11 (x + htB q2 A)) => have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 7))
                                (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q35 q10) :); (Tropic.Lin.finish q4
                                ({ base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q11) (Tropic.fork q4 2 (fun h => x + htB q2 A) fun h => q12)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h =>
                                Tropic.Step.cost q4 q12) fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 6 (fun h => htB q2 A) fun h => x)) }) true q11 true (Tropic.Pack.spot (Nat.pow 11 1))
                                (@Tropic.spot_intro q4 _ 1 q11 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 6)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))
                                (Tropic.Lin.plus _ _ _ _ _ q20 _ q36) 0 (@Tropic.checked q4 _ _ 11 rfl rfl) q39 :) :); have q42 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q41) :);
                                have q43 := (Tropic.Step.cmp_link _ q5 _ _ q42 (Tropic.Step.cmp_z q4 q12 q11 q7 q1) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ q44 hy' q43 (Tropic.Mag.rightMark _ _ _ _ q45) :);
                                have q47 := (Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.weak q4 _ _ q5 q11 _ q15 _ _ q35 q42 (Tropic.Step.cmp_z q4 q12 q11 q7 q1) q27) :);
                                have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q44 _ _ q15 q1 q9 _ q47 q48 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q31) :)
                              exact Classical.byContradiction q51)
  have ho := z.worn_canon.untwist (seat z s)
  have h : (z.slot s x M).Budget z.u (z.slot s (x + z.htB A) N) (z.br s A) (z.tax s) := by
    apply z.slot_br_transfer ls _ (by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := z.toParams
                                       let q3 := q2.toSettings
                                       let q4 := q3.r
                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                       let q8 := Tropic.Step.two q7
                                       have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       let q10 := Slot.t s * 2
                                       let q11 := Slot.t s * (q10 / Slot.a s)
                                       let q12 := Tropic.Step.one q7
                                       have q13 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q3.G) q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                       have q14 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) q12 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                       let q15 := Scale.v q4
                                       let q16 := Scale.v q3.u
                                       let q17 := Tropic.Mag.join q7 q15 q16
                                       let q18 := Tropic.Op.sub q7 (Slot.self s) q11
                                       let q19 := q2.K0
                                       let q20 := q19 + 2
                                       let q21 := q20 * Slot.self s
                                       let q22 := Slot.t s * Slot.nu s
                                       let q23 := HB.a (Slot.I s)
                                       let q24 : (Tropic.Basis q7) := { base := 29, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q11) fun h => Slot.self s) (Tropic.fork q7 2 (fun h => q18)
                                                                          (Tropic.fork q7 3 (fun h => q10) fun h => Slot.t s))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q12) (Tropic.fork q7 6 (fun h => q21) fun h => q20))
                                                                          (Tropic.fork q7 8 (fun h => (Slot.a s)⁻¹) (Tropic.fork q7 9 (fun h => q10 / Slot.a s) fun h => q3.bar)))) (Tropic.fork q7 16 (Tropic.fork q7 13 (Tropic.fork q7 11
                                         (fun h => 2) (Tropic.fork q7 12 (fun h => q19) fun h => Tropic.Op.sub q7 q12 q19)) (Tropic.fork q7 14 (fun h => q22 / 2) (Tropic.fork q7 15 (fun h => q22) fun h => Tropic.Op.sub q7 (q22 / 2)
                                         (Slot.self s)))) (Tropic.fork q7 19 (Tropic.fork q7 17 (fun h => Tropic.Op.sub q7 (Slot.mu s / Slot.b s) (Slot.nu s)) (Tropic.fork q7 18 (fun h => Slot.nu s) fun h => Slot.mu s / Slot.b s))
                                         (Tropic.fork q7 20 (fun h => Tropic.Op.sub q7 (HB.b (Slot.I s)) q23) (Tropic.fork q7 21 (fun h => q23) fun h => HB.b (Slot.I s))))) }
                                       have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl)
                                       have q26 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q25)
                                       have q28 := Tropic.spot_intro q7 q24 8 ((Slot.a s)⁻¹) 29 rfl rfl
                                       let q30 := Tropic.Step.zero q7
                                       have q32 := fun (q29 : Tropic.Good q7 false false (Slot.a s)⁻¹) => @Iff.mp (0 < q23) (¬Tropic.Good q7 true true q23) (Tropic.Op.ltNot q7 q30 q23) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                         (@Tropic.Step.inv_good q7 q23 _ rfl _ _) (@Tropic.Step.of_zero q7 _ _ q29))
                                       have q33 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q7 q17)
                                       have q34 := Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q32 q33
                                       have q37 := fun (q35 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q30 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q7
                                         (Slot.t s) true q35)
                                       have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 4 (Slot.t s) 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q37 q33
                                       have q41 := Tropic.spot_intro q7 q24 13 (Tropic.Op.sub q7 q12 q19) 29 rfl rfl
                                       have q42 := @Iff.mp (1 ≤ q19) (Tropic.Good q7 true true (Tropic.Op.sub q7 q12 q19)) (Tropic.Op.leSub q7 q12 q19) (@And.left _ _ (@Ambient.bound_K0 _))
                                       have q46 := fun (q39 : ¬Tropic.Promo q7 true q12 q19) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q19 29 rfl rfl) q39 :); have q43 := (Tropic.Lin.plus _ _ _ _
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q41 q42) :); have q44 := (Tropic.Lin.plus _ _ _ _ _
                                         (@Tropic.Lin.ofZero q7 q24 _ q12 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 13 _ 29 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 12 q19 29 rfl rfl) q12 _
                                         (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) (@Tropic.Op.subRow q7 q12 q19))) _ q43 :);
                                         (Tropic.Lin.finish q7 q24 true q12 true (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 29 13))))) q44 0 (@Tropic.checked q7 q24 _ 29 rfl rfl) (Tropic.Step.pos_one q7) :)
                                       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                       have q48 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q24 12 q19 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _))
                                         (Tropic.Step.cmp_link _ q8 _ _ q47 q14) (Tropic.Mag.twoMark q7 q17)
                                       have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q38 2) _ q48
                                       have q51 := Tropic.spot_intro q7 q24 9 (q10 / Slot.a s) 29 rfl rfl
                                       have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q24 12 q19 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 2 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 7 q20 29 rfl rfl) rfl
                                       have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.rscale q7 q24 _ _ (@Tropic.spot_intro q7 q24 11 _ 29 rfl rfl) q12 _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) 1 2
                                         (@Tropic.Op.castRow q7 2))) _ q61
                                       have q68 := Tropic.spot_intro q7 q24 1 (Slot.self s) 29 rfl rfl
                                       have q71 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q7 (Slot.t s) 2 q10 rfl) (Tropic.Op.castRow q7 2)
                                       have q72 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q24 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 4 (Slot.t s) 29 rfl rfl) _ _ q71
                                       have q73 := Tropic.Lin.ofZero _ _ false q10 _ (Tropic.Lin.rzNeg _ _ _ q72)
                                       have q86 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q3.bar q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                       have q87 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                       have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q17)
                                       have q89 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q7 q24 10 _ 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) (And.left q87) (@Tropic.Step.cmp_z q7 q16 _ q12 q86) q88
                                       have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 10 _ 29 rfl rfl) q86 q14 _ q89 (@Tropic.checked q7 q24 _ 29 rfl rfl)
                                       have q103 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 1)))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))) (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 29 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))))
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))))) 29 rfl rfl
                                       have q108 := Tropic.Op.flipMul q7 q22 (Tropic.Op.inv q7 2) (q22 / 2) (Tropic.Op.divRow q7 q22 2)
                                       have q109 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                       have q110 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q24 14 (q22 / 2) 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 15 q22 29 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q108 q109)
                                       have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 16 _ 29 rfl rfl) _ _ q68 _ _ (Tropic.spot_intro q7 q24 14
                                         (q22 / 2) 29 rfl rfl) (@Tropic.Op.subRow q7 _ _)) 2) _ (@Tropic.Lin.rzTimes q7 q24 _ (@Tropic.Lin.radd q7 q24 q18 _ (Tropic.spot_intro q7 q24 2 q18 29 rfl rfl) q11 _
                                         (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) _ _ q68 (@Tropic.Op.subRow q7 _ q11)) 2)
                                       have q112 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q110 _ q111)
                                       have q116 := fun (q114 : ¬Tropic.Good q7 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q30 (Slot.t s)) (Slot.t_pos s)
                                         (Tropic.Step.sign_cover _ _ q114)
                                       have q118 := Tropic.spot_intro q7 q24 18 (Slot.nu s) 29 rfl rfl
                                       have q119 := Tropic.spot_intro q7 q24 19 (Slot.mu s / Slot.b s) 29 rfl rfl
                                       have q121 := Tropic.Op.divRow q7 (Slot.t s * Slot.ell s) (HB.b (Slot.I s))
                                       have q124 := fun (q122 : ¬Tropic.Good q7 true false (HB.ell (Slot.I s))) => @Iff.mp (0 < HB.ell (Slot.I s)) (¬Tropic.Good q7 true true (HB.ell (Slot.I s))) (Tropic.Op.ltNot q7 q30 (HB.ell (Slot.I s)))
                                         (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q122)
                                       have q125 := Tropic.Step.prod_sign q7 (Slot.t s) (HB.ell (Slot.I s)) (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q116) (Classical.byContradiction q124)
                                       let q127 := Tropic.Op.inv q7 (HB.b (Slot.I s))
                                       have q128 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 20 _ 29 rfl rfl) q23 _ (Tropic.spot_intro q7 q24 21 q23 29 rfl rfl) _ _
                                         (@Tropic.spot_intro q7 q24 22 _ 29 rfl rfl) (@Tropic.Op.subRow q7 _ q23)))
                                       have q129 := Tropic.spot_intro q7 q24 22 (HB.b (Slot.I s)) 29 rfl rfl
                                       have q130 := Tropic.Step.inv_good q7 (HB.b (Slot.I s)) q127 rfl true true
                                       have q134 := fun (q132 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I s)) q23)) => Iff.mp (Tropic.Op.ltNot q7 q23 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                         (@Tropic.Op.leSub q7 _ q23) (@Tropic.Step.sign_cover q7 _ q132))
                                       have q135 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q7 q24 20 _ 29 rfl rfl) (Classical.byContradiction q134)
                                       have q138 := fun (q126 : ¬Tropic.Good q7 true false q127) => have q131 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q129 (Iff.mp q130 (Tropic.Step.sign_cover _ _ q126)) :);
                                         have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))) q131 (Tropic.Pack.spot (Nat.pow 29 20)) q135 :);
                                         (Tropic.Lin.finish q7 q24 true q23 true (Tropic.Pack.spot (Nat.pow 29 21)) (Tropic.spot_intro q7 q24 21 q23 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 29 20)) (Tropic.Pack.spot (Nat.pow 29 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 29 22))) (Tropic.Pack.spot (Nat.pow 29 20)))) (Tropic.Lin.plus _ _ _ _ _ q128 _ q136) 0 (@Tropic.checked q7 q24 _ 29 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q30 q23) (HB.a_pos
                                         (Slot.I s))) :)
                                       have q139 := Tropic.Step.prod_sign q7 (Slot.t s * Slot.ell s) q127 (Slot.mu s / Slot.b s) q121 false false q125 (Classical.byContradiction q138)
                                       have q140 := fun (q120 : Tropic.Promo q7 false (Slot.nu s) (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q120 q139
                                       have q141 := Tropic.spot_intro q7 q24 17 (Tropic.Op.sub q7 (Slot.mu s / Slot.b s) (Slot.nu s)) 29 rfl rfl
                                       have q142 := Tropic.Op.leSub q7 (Slot.mu s / Slot.b s) (Slot.nu s)
                                       have q143 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.mu s / Slot.b s) (Slot.nu s))) q142 (And.left (Slot.nu_bounds s))
                                       have q144 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q141 q143
                                       have q145 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 19)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q119 q140) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))) q144
                                       have q146 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ _ _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 17 _ 29 rfl rfl) _ _ q118 _ _ (@Tropic.spot_intro q7 q24 19 _ 29 rfl rfl)
                                         (@Tropic.Op.subRow q7 _ _))) _ q145
                                       have q148 := fun (q117 : ¬Tropic.Good q7 true false (Slot.nu s)) => Tropic.Lin.finish q7 q24 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 29 18)) q118 (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 17)) (Tropic.Pack.spot (Nat.pow 29 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 19))
                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 17))))) q146 0 (@Tropic.checked q7 q24 _ 29 rfl rfl) q117
                                       have q149 := Tropic.Step.prod_sign q7 (Slot.t s) (Slot.nu s) q22 rfl false false (Classical.byContradiction q116) (Classical.byContradiction q148)
                                       have q150 := fun (q113 : Tropic.Promo q7 false q18 q22) => Tropic.Step.promo_sign _ _ _ _ q113 q149
                                       have q151 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 15 q22 29 rfl rfl) q150
                                       have q152 := Tropic.Lin.plus _ _ _ _ _ q112 (Tropic.Pack.spot (Nat.pow 29 15)) q151
                                       have q153 := Tropic.spot_intro q7 q24 16 (Tropic.Op.sub q7 (q22 / 2) (Slot.self s)) 29 rfl rfl
                                       have q154 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (q22 / 2) (Slot.self s))) (Tropic.Op.leSub q7 (q22 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
                                       have q155 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 16))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q153 q154) 2
                                       have q176 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 2)))))) 29 rfl rfl
                                       have q178 := fun (q1 : ¬Scale.Mod q4 (tax z s)) => have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q26 3) _ (@Tropic.Mag.ofUnit q7 q24 q17 _ (@Tropic.Mag.ofMul q7 q24 q20 _
                                         (@Tropic.spot_intro q7 q24 7 q20 29 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 1 _ 29 rfl rfl) q21 _ (@Tropic.spot_intro q7 q24 6 q21 29 rfl rfl) rfl (@Tropic.Step.cmp_z q7 q15 q21 q12 q1))) :);
                                         have q50 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q34 _ q49) :); have q55 := (fun (q53 : Tropic.Good q7 false false (Slot.self s)) => have q54 := (Tropic.Step.prod_right q7 q20
                                         (Slot.self s) q21 rfl q53 :); (Tropic.Step.cmp_z q7 q15 q21 q12 q1 q54 :) :); have q66 := (fun (q64 : Tropic.Good q7 false false q20) => have q65 := (Tropic.Step.prod_left q7 q20
                                         (Slot.self s) q21 rfl q64 :); (Tropic.Step.cmp_z q7 q15 q21 q12 q1 q65 :) :); have q106 := (fun (q5 : Tropic.Cmp q7 q8 (Slot.self s) q11) => have q57 := (fun (q52 : Tropic.Good q7 false false
                                         (q10 / Slot.a s)) => have q56 := (Tropic.Step.prod_right q7 (Slot.t s) (q10 / Slot.a s) q11 rfl q52 :); (Tropic.Step.cmp_link _ _ _ _ q5 q55 q56 :) :); have q58 := (Tropic.Mag.ofMul _ _ _ _
                                         (Tropic.spot_intro q7 q24 3 q10 29 rfl rfl) _ _ q28 _ _ q51 (Tropic.Op.divRow q7 q10 q23) q57 :); have q59 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q58) _
                                         (@Tropic.Mag.ofUnit q7 q24 q17 _ (@Tropic.Mag.ofMul q7 q24 _ _ (Tropic.spot_intro q7 q24 4 (Slot.t s) 29 rfl rfl) _ _ q51 q11 _ (@Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) rfl
                                         (@Tropic.Step.cmp_link q7 q8 _ q11 q5 q55))) :); have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _ (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) q5 q55 (Tropic.Mag.twoMark q7 q17) :); have q79 := (fun
                                         (q76 : Tropic.Good q7 false false q10) => have q77 := (Tropic.Step.prod_left q7 q10 ((Slot.a s)⁻¹) (q10 / Slot.a s) (Tropic.Op.divRow q7 q10 q23) q76 :); have q78 := (Tropic.Step.prod_right q7
                                         (Slot.t s) (q10 / Slot.a s) q11 rfl q77 :); (Tropic.Step.cmp_link _ _ _ _ q5 q55 q78 :) :); have q81 := (fun (q70 : ¬Tropic.Cmp q7 q8 q10 (Slot.t s)) =>
                                         have q74 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 4 (Slot.t s) 29 rfl rfl) q70 :); have q75 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 4))) q74 2 :); (Tropic.Lin.finish q7 q24 false q10 true (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.spot_intro q7 q24 3 q10 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 4)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 4))) 2)) (Tropic.Lin.plus _ _ _ _ _ q73 _ q75) 0 (@Tropic.checked q7 q24 _ 29 rfl rfl) q79 :) :); have q82 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 3 q10 29 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q24 4 (Slot.t s) 29 rfl rfl) (Classical.byContradiction q81) q79 (Tropic.Mag.twoMark q7 q17) :); have q92 := (fun (q63 : Tropic.Cmp q7 q8 q20 q12) =>
                                         have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 7 q20 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) q63 q66 (Tropic.Mag.twoMark q7 q17) :);
                                         have q83 := (Tropic.Mag.plus _ _ _ _ q67 _ (Tropic.Mag.plus _ _ _ _ q69 _ q82) :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q24 q17 _ q27 _ (@Tropic.Mag.plus q7 q24 q17 _ q34 _
                                         (Tropic.Mag.times _ _ _ _ q38 2))) _ (Tropic.Mag.plus _ _ _ _ q59 _ q83) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) _ _
                                         (Tropic.spot_intro q7 q24 6 q21 29 rfl rfl) q1 q14 _ q84 (@Tropic.checked q7 q24 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q85 q90) :) :);
                                         have q93 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) q92 :); have q94 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 5))) q93 2 :); have q99 := (fun (q60 : ¬Tropic.Cmp q7 q8 q20 q19) => have q95 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 12 q19 29 rfl rfl) q60 :);
                                         have q96 := (Tropic.Lin.plus _ _ _ _ _ q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q20 _ q62) _ q96 :);
                                         (Tropic.Lin.finish q7 q24 false q20 true (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.spot_intro q7 q24 7 q20 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 5)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 5))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) q97 0 (@Tropic.checked q7 q24 _ 29 rfl rfl) q66 :) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q24 7 q20 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q19 29 rfl rfl) (Classical.byContradiction q99) q66 (Tropic.Mag.twoMark q7 q17) :);
                                         have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (Tropic.Mag.plus _ _ _ _ q69 _ q82) :); have q102 := (Tropic.Mag.plus _ _ _ _ q50 _ (Tropic.Mag.plus _ _ _ _ q59 _ q101) :);
                                         have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 5 q12 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 6 q21 29 rfl rfl) q1 q14 _ q102 q103 :); (Tropic.Mag.finish _ _
                                         (Tropic.Mag.joinOut _ _ _ _ q104 q90) :) :); have q161 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) q106 :); have q166 := (fun (q160 : ¬Tropic.Cmp q7 q8
                                         (Slot.self s) q18) => have q162 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q24 2 q18 29 rfl rfl) q160 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 29 0))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q24 _ _ _
                                         (@Tropic.Lin.radd q7 q24 q18 _ (Tropic.spot_intro q7 q24 2 q18 29 rfl rfl) q11 _ (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) _ _ q68 (@Tropic.Op.subRow q7 _ q11))) _ q163 :);
                                         (Tropic.Lin.finish q7 q24 false (Slot.self s) true (Tropic.Pack.spot (Nat.pow 29 1)) q68 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot
                                         (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 2))))) q164 0 (@Tropic.checked q7 q24 _ 29 rfl rfl) q55 :) :); have q169 := (fun (q159 : Tropic.Good q7 true false q18) => have q167 := (Tropic.Step.sign_zero _ _ q159 (@Iff.mp _ _
                                         (@Tropic.Op.leSub q7 _ q11) (@And.right _ _ (@Slot.self_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q55 q167 :) :); have q171 := (fun
                                         (q107 : ¬Tropic.Promo q7 true q18 q11) => have q156 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) q107 :); have q157 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 29 0))) q156 2 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ q152 _ (Tropic.Lin.plus _ _ _ _ _ q155 _ q157) :); (Tropic.Lin.finish q7 q24 true q18 false (Tropic.Pack.spot
                                         (Nat.pow 29 2)) (Tropic.spot_intro q7 q24 2 q18 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 14)) 2)
                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 15)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 16))
                                         (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 14)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.spot
                                         (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) 2))) (Tropic.Pack.spot (Nat.pow 29 15))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 29 16))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0))) 2))) q158 1 (@Tropic.checked q7 q24 _ 29 rfl rfl) q169 :) :); have q172 := (Tropic.Step.promo_cmp _ _ _ _
                                         (Classical.byContradiction q171) :); have q173 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q166) q55 :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _ q68 _ _
                                         (Tropic.spot_intro q7 q24 2 q18 29 rfl rfl) (Classical.byContradiction q166) q55 (Tropic.Mag.rootMark q7 q8) :); have q175 := (Tropic.Mag.weak _ _ _ q8 _ _
                                         (Tropic.spot_intro q7 q24 2 q18 29 rfl rfl) _ _ (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) q172 q173 (Tropic.Mag.rootMark q7 q8) :); have q177 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                         (Tropic.spot_intro q7 q24 0 q11 29 rfl rfl) _ _ q68 q106 (Tropic.Step.cmp_link _ q8 _ _ q172 q173) _ (Tropic.Mag.plus _ _ _ _ q174 _ q175) q176 :); (Tropic.Mag.finish _ _ q177 :)
                                       exact Classical.byContradiction q178)) ho (z.worn_advance ho) hm hn hc k
    rw [z.slot_eq ls,z.slot_eq ls]
    refine (Ticket.dyad_pole _ _ hd ha hc ?_).coarsen (by (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toSettings
                                                           let q3 := q2.u
                                                           have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                           let q6 := Tropic.Step.one q5
                                                           have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q3) q2.bar q6) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                           have q9 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                           have q10 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                           have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2.bar) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                                             Tropic.Step.cost q5 (Scale.v q3)) }) 1 q2.bar 7 rfl rfl
                                                           have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2.bar) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                                             Tropic.Step.cost q5 (Scale.v q3)) }) 0 q6 7 rfl rfl
                                                           have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r))
                                                           have q14 := Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (And.left q10) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                           have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) q7 q9 _ q14 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                                           have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v ⊥) (Scale.v q3) q6) (@Iff.refl _) (@And.left _ _ (@Settings.gaps q2))
                                                           have q17 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2.bar) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                                             Tropic.Step.cost q5 (Scale.v q3)) }) 2 (Scale.v q3) 7 rfl rfl
                                                           have q18 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => q2.bar) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                                             Tropic.Step.cost q5 (Scale.v q3)) }) 3 (Tropic.Step.cost q5 (Scale.v q3)) 7 rfl rfl
                                                           have q19 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r))
                                                           have q20 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q5) _ _ q17 _ _ q18 (Tropic.Step.cost_lb q5 (Scale.v q3)) (Tropic.Step.cmp_z _ _ _ _ q16) q19
                                                           have q21 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ q13)) _ q20
                                                           have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q12)) _ q21
                                                           have q25 := fun (q1 : ¬q3 ≤ q2.r) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q1 q9 _ q22 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q23) :)
                                                           exact Classical.byContradiction q25))
    rw [widen_at z s hx,widen_at z s hy']
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := z.toParams
     let q3 := q2.toSettings
     let q4 := Scale.v q3.sharp
     let q5 := fare q2 q3.q (hnatCast (offset z s))
     let q6 := htB q2 A
     let q7 := q5 + x + q6
     let q8 := q5 + (x + q6)
     have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
     let q11 := q7 - q8
     let q12 := max q11 0
     let q13 := Tropic.Op.sub q10 q12 q11
     let q14 : (Tropic.Basis q10) := { base := 25, env := Tropic.fork q10 5 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => hintCast (hnatCast (offset z s)) * HPrime.log q3.q / hnatCast q3.n) (Tropic.fork q10 1 (fun h => x) fun h =>
                                         q5 + x)) (Tropic.fork q10 3 (fun h => q6) (Tropic.fork q10 4 (fun h => q7) fun h => x + q6))) (Tropic.fork q10 8 (Tropic.fork q10 6 (fun h => q8) (Tropic.fork q10 7 (fun h => q11) fun h => q13))
       (Tropic.fork q10 9 (fun h => q12) (Tropic.fork q10 10 (fun h => Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)) fun h => Tropic.Step.zero q10))) }
     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q14 2 (q5 + x) 25 rfl rfl) _ _ (Tropic.spot_intro q10 q14 3 q6 25 rfl rfl) _ _ (Tropic.spot_intro q10 q14 4 q7 25 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q7)
     have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q10 q14 x _ (@Tropic.spot_intro q10 q14 1 x 25 rfl rfl) q6 _ (Tropic.spot_intro q10 q14 3 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 5 _ 25 rfl rfl) rfl)
     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q10 q14 0 _ 25 rfl rfl) _ _ (Tropic.spot_intro q10 q14 1 x 25 rfl rfl) _ _ (Tropic.spot_intro q10 q14 2 (q5 + x) 25 rfl rfl) rfl
     have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16)
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q14 8 q13 25 rfl rfl) _ _ (Tropic.spot_intro q10 q14 7 q11 25 rfl rfl) _ _ (Tropic.spot_intro q10 q14 9 q12 25 rfl rfl) (Tropic.Op.subRow q10 q12 q11)
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 q11 _ (@Tropic.spot_intro q10 q14 7 q11 25 rfl rfl) q8 _ (@Tropic.spot_intro q10 q14 6 q8 25 rfl rfl) q7 _
       (Tropic.spot_intro q10 q14 4 q7 25 rfl rfl) (@Tropic.Op.subRow q10 q7 q8))) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 5 _ 25 rfl rfl) q8 _
       (@Tropic.spot_intro q10 q14 6 q8 25 rfl rfl) rfl)) _ q20
     have q22 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
     let q25 := Tropic.Step.one q10
     let q27 := q3.bar
     have q28 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q27 q25) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
     have q29 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q27 q25 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q28)
     have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q14 _ q17) _ (@Tropic.Lin.rzPlus q10 q14 _ (@Tropic.Lin.rzNeg q10 q14 _ q15) _ (@Tropic.Lin.radd q10 q14 x _ (Tropic.spot_intro q10 q14 1 x 25 rfl rfl) q6 _
       (Tropic.spot_intro q10 q14 3 q6 25 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 5 _ 25 rfl rfl) rfl))
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q14 _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 5 _ 25 rfl rfl) q8 _
       (@Tropic.spot_intro q10 q14 6 q8 25 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q14 q11 _ (Tropic.spot_intro q10 q14 7 q11 25 rfl rfl) q8 _ (@Tropic.spot_intro q10 q14 6 q8 25 rfl rfl) q7 _ (Tropic.spot_intro q10 q14 4 q7 25 rfl rfl)
       (@Tropic.Op.subRow q10 q7 q8))) _ (@Tropic.Lin.rzPlus q10 q14 _ (@Tropic.Lin.rzNeg q10 q14 _ q19) _ (@Tropic.Lin.radd q10 q14 _ _ (@Tropic.spot_intro q10 q14 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q10 q14 11 _ 25 rfl rfl) q12 _
       (Tropic.spot_intro q10 q14 9 q12 25 rfl rfl) (@Tropic.Op.subRow q10 q12 _)))
     have q34 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
     have q35 := Tropic.spot_intro q10 q14 11 (Tropic.Step.zero q10) 25 rfl rfl
     have q36 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
     have q37 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q35 (Tropic.Step.of_zero _ _ true q36)
     have q38 := Tropic.spot_intro q10 q14 10 (Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)) 25 rfl rfl
     have q46 := fun (q31 : ¬Tropic.Good q10 false false q13) => have q39 := (Tropic.Op.maxComp q10 q11 (Tropic.Step.zero q10) q31 :); have q40 := (Tropic.Step.of_zero _ (Tropic.Op.sub q10 q12 (Tropic.Step.zero q10)) true q39 :);
       have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q38 q40) :); have q44 := (fun
       (q42 : Tropic.Good q10 true true q13) => have q43 := (Tropic.Step.sign_zero _ q13 (Tropic.Op.maxX q10 q11 (Tropic.Step.zero q10)) q42 :); (q31 q43 :) :);
       (Tropic.Lin.finish q10 q14 true q13 true (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q10 q14 8 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
          (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
          (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))))
          (Tropic.Lin.plus _ _ _ _ _ q34 _ q41) 0 (@Tropic.checked q10 q14 _ 25 rfl rfl) q44 :)
     have q52 := fun (q1 : ¬AlmostLE q4 q7 q8) => have q26 := (fun (q24 : ¬Tropic.Cmp q10 q4 q25 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q24) :); have q30 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) q29 :);
       have q48 := (fun (q23 : Tropic.Cmp q10 (Tropic.Step.two q10) q12 q13) => Tropic.Step.cmp_link _ _ _ _ q23 q30 (Classical.byContradiction q46) :); have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _
       (Tropic.spot_intro q10 q14 8 q13 25 rfl rfl) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q49 :);
       (Tropic.Lin.finish q10 q14 false q12 true (Tropic.Pack.spot (Nat.pow 25 9)) (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) q50 0
          (@Tropic.checked q10 q14 _ 25 rfl rfl) q30 :)
     exact Classical.byContradiction q52)
  simpa only [Hom.id_comp,add_zero] using (z.slot_width hs hy' hy hn w).comp h

set_option maxHeartbeats 4000000 in
private theorem via_dyad (hs : s.Mod z.u)
    (hy : z.u.Mod y) (hm : z.Worn M) (hn : z.Worn N)
    (ha : z.OkB A) (hc : z.CheapB A)
    (w : s.mu + z.htB A ≤ₐ[z.u.v] y) (k : z.Route s M N A) :
    (z.slot s s.mu M).Budget z.u (z.slot s y N) (z.br s A) (6 * z.tax s) := by
  have ls : z.Live s := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := q2.toSettings
                            let q6 := slotCap q2
                            let q7 := Tropic.Step.one q4
                            have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                            let q9 := Tropic.Step.two q4
                            have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                            have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                            let q13 := HB.ell (Slot.I s)
                            let q14 := Tropic.Op.sub q4 q7 q13
                            let q15 := Tropic.Op.sub q4 q6 q7
                            have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q17 := (Slot.a s)⁻¹
                            let q18 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                            let q19 := Tropic.Op.sub q4 q17 q6
                            let q20 := HB.a (Slot.I s)
                            let q21 := Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            let q22 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 9 (Tropic.fork q4 4 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q14) (Tropic.fork q4 3 (fun h =>
                                                               q13) fun h => q15))) (Tropic.fork q4 6 (Tropic.fork q4 5 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4
                                                               (Scale.v ⊥) 2) (Tropic.fork q4 8 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) (Tropic.fork q4 14
                              (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => q17) fun h => q18) (Tropic.fork q4 12 (fun h => q19) (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 (Slot.t s) q6) fun h => Slot.t s))) (Tropic.fork q4 16
                              (Tropic.fork q4 15 (fun h => HB.b (Slot.I s)) fun h => 2 * Slot.a s) (Tropic.fork q4 17 (fun h => q20) (Tropic.fork q4 18 (fun h => q21) fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) q20)))) }
                            have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (Tropic.Op.subRow q4 q7 q13)
                            have q24 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q23)
                            let q27 := Tropic.Step.zero q4
                            have q29 := fun (q26 : ¬Tropic.Good q4 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q27 q13) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q26)
                            have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) (Classical.byContradiction q29)
                            have q34 := fun (q32 : Tropic.Good q4 true true q14) => @Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q4 q13 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 q13) q32)
                            have q36 := fun (q12 : ¬Tropic.Cmp q4 q9 q14 q7) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) q12 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 0))) q25 (Tropic.Pack.spot (Nat.pow 23 3)) q30 :);
                              (Tropic.Lin.finish q4 q22 true q14 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot
                                 (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) q34 :)
                            have q40 := fun (q37 : Tropic.Good q4 false false q14) => have q38 := (@Iff.mpr _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q7 q13) (Tropic.Step.of_zero _ _ true q37) :);
                              (@Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q4 q13 q7) (Slot.ell_lt s) q38 :)
                            have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (Classical.byContradiction q36) q40 (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                            have q43 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q4 q22 _ (@Tropic.Lin.radd q4 q22 q15 _ (@Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)) _ q23)
                            have q45 := Tropic.spot_intro q4 q22 5 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                            have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 7 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q22 6 _ 23 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q22 8 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ _))) _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 9 _ 23 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q4 q22 8 _ 23 rfl rfl)
                              (@Tropic.Op.subRow q4 _ _))
                            have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q4 q22 _ (@Tropic.Lin.rscale q4 q22 _ _ (@Tropic.spot_intro q4 q22 6 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) 1 2
                              (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.rzTimes q4 q22 _ (Tropic.Lin.rzNeg _ _ _ q23) 2)) _ q47
                            have q51 := fun (q49 : ¬Tropic.Good q4 true false q14) => @Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q4 q13 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q7 q13) (@Tropic.Step.sign_cover q4 q14 q49))
                            have q52 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) (Classical.byContradiction q51)
                            have q53 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q52 2
                            have q54 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q48) _ q53
                            have q55 := Tropic.spot_intro q4 q22 7 (Tropic.Op.sub q4 (Scale.v ⊥) 2) 23 rfl rfl
                            have q56 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 _ _) Scale.v_bot)
                            have q57 := Tropic.spot_intro q4 q22 9 (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                            have q58 := Tropic.Op.eqSub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                            have q59 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q58 rfl
                            have q60 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q57 (Tropic.Step.of_zero _ _ true q59)
                            have q64 := fun (q46 : ¬Tropic.Promo q4 true q13 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))
                              (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7))
                              (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q55 q56) _ q61 :); (Tropic.Lin.finish q4 q22 true q13 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                       (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2))
                                                                                       (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                       (Nat.pow 23 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 2)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.plus
                                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q62) 1
                                                                                       (@Tropic.checked q4 q22 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q27 q13) (HB.ell_pos (Slot.I s))) :)
                            have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                            have q68 := fun (q66 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q27 q13) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q13 true q66)
                            have q69 := Tropic.Mag.weak _ _ _ q9 _ _ q45 _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q9 _ _ q65 q68) (Tropic.Mag.twoMark q4
                              (Scale.v q5.u))
                            have q72 := fun (q44 : Tropic.Cmp q4 q9 q6 q13) => have q70 := (Tropic.Mag.plus _ _ _ _ q69 _ (@Tropic.Mag.plus q4 q22 _ _ (@Tropic.Mag.weak q4 q22 _ q9 q13 _
                              (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) _ _ q45 q65 q68 (Tropic.Mag.twoMark q4 (Scale.v q5.u))) _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q13 _
                              (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) q44 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :); have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q70 (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q71 :)
                            have q73 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) q72
                            have q74 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q73
                            have q80 := fun (q76 : Tropic.Good q4 false false q20) => have q77 := (Iff.mpr (Tropic.Step.inv_good q4 q20 q17 rfl false false) q76 :); have q78 := (Iff.mp (Tropic.Step.inv_good q4 q20 q17 rfl true true)
                              (Tropic.Step.of_zero q4 q17 true q77) :); (@Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q27 q20) (HB.a_pos (Slot.I s)) q78 :)
                            have q81 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.left _ _ hs) q80 (@Tropic.Mag.rootMark q4 _)
                            have q83 := Tropic.spot_intro q4 q22 16 (2 * Slot.a s) 23 rfl rfl
                            have q84 := Tropic.Op.scaleMul q4 2 q20 (2 * Slot.a s) 1 2 rfl (Tropic.Op.castRow q4 2)
                            have q85 := Tropic.Lin.rscale _ _ _ _ q83 _ _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) _ _ q84
                            have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q18 _ (@Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q22 15 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q85)
                            have q87 := Tropic.spot_intro q4 q22 15 (HB.b (Slot.I s)) 23 rfl rfl
                            have q88 := Tropic.Op.subRow q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            have q89 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 18 q21 23 rfl rfl) _ _ q83 _ _ q87 q88
                            have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (Tropic.Lin.rzNeg _ _ _ q23)
                            have q91 := Tropic.Lin.rzPlus _ _ _ q86 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q90)
                            have q96 := fun (q93 : Tropic.Good q4 false false q15) => have q94 := (@Iff.mpr _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q93) :);
                              (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q94 :)
                            have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _ q87 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                            have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q19 _ (@Tropic.spot_intro q4 q22 12 q19 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q17 _
                              (@Tropic.spot_intro q4 q22 10 q17 23 rfl rfl) (@Tropic.Op.subRow q4 q17 q6)))
                            have q101 := Tropic.Lin.rzPlus _ _ _ q100 _ (@Tropic.Lin.rzPlus q4 q22 _ q85 _ (@Tropic.Lin.rzNeg q4 q22 _ q89))
                            have q104 := fun (q102 : ¬Tropic.Good q4 true false q17) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q27 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q20 q17 rfl true true) (@Tropic.Step.sign_cover q4 q17 q102))
                            have q105 := Iff.mp (Tropic.Step.inv_good q4 q20 q17 rfl true false) (Classical.byContradiction q104)
                            have q106 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) q105
                            have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 17)) q106 2
                            have q108 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q101) _ q107
                            have q112 := fun (q110 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q27 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q20 q17 rfl true true) (@Tropic.Step.of_zero q4 q17 _ q110))
                            have q113 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 10 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q112 (@Tropic.Mag.rootMark q4 _)
                            have q120 := Tropic.spot_intro q4 q22 14 (Slot.t s) 23 rfl rfl
                            have q123 := fun (q121 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q27 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                              (Slot.t s) true q121)
                            have q124 := Tropic.Mag.weak _ _ _ _ _ _ q120 _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q123 (@Tropic.Mag.rootMark q4 _)
                            have q127 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 12 q19 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 10 q17 23 rfl rfl) (Tropic.Op.subRow q4 q17 q6)
                            have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 13 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _ q120
                              (@Tropic.Op.subRow q4 _ q6)))
                            have q129 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q4 q22 10 q17 23 rfl rfl) (Classical.byContradiction q104)
                            have q130 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q128) (Tropic.Pack.spot (Nat.pow 23 10)) q129
                            have q154 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 19 _ 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) _ _ q87
                              (@Tropic.Op.subRow q4 _ q20))) _ (@Tropic.Lin.rzPlus q4 q22 _ (Tropic.Lin.rzNeg _ _ _ q85) _ q89)
                            have q158 := fun (q156 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q20)) => Iff.mp (Tropic.Op.ltNot q4 q20 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q20)
                              (@Tropic.Step.sign_cover q4 _ q156))
                            have q159 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q4 q22 19 _ 23 rfl rfl) (Classical.byContradiction q158)
                            have q179 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) (Classical.byContradiction q29)
                            have q180 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                            have q181 := @Iff.mp _ (Tropic.Good q4 true true q21) q180 (b_le s)
                            have q182 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 18 q21 23 rfl rfl) q181
                            have q183 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) (Classical.byContradiction q51)
                            have q184 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18))) q182 (Tropic.Pack.spot (Nat.pow 23 2)) q183
                            have q185 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q179 _ q184
                            have q188 := fun (q186 : Tropic.Good q4 true true q15) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q186)
                            have q202 := fun (q1 : ¬Live q2 s) => have q194 := (fun (q75 : Tropic.Cmp q4 q9 q6 q15) => have q114 := (Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q75 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :);
                              have q125 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q75
                              (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :); have q173 := (fun (q92 : Tropic.Promo q4 false q15 q18) => have q97 := (Tropic.Mag.weak _ _ _ q9 _ _
                              (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q92) q96 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q117 := (fun
                              (q109 : Tropic.Cmp q4 q9 q18 q17) => have q115 := (Tropic.Mag.plus _ _ _ _ q114 _ (@Tropic.Mag.plus q4 q22 _ _ q97 _ (@Tropic.Mag.weak q4 q22 _ q9 q18 _ (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) q17 _
                              (Tropic.spot_intro q4 q22 10 q17 23 rfl rfl) q109 (@Tropic.Step.cmp_link q4 q9 q15 q18 (Tropic.Step.promo_cmp _ _ _ _ q92) q96) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                              have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q115 (@Tropic.checked q4 q22 _ 23 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q116 :) :); have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 10 q17 23 rfl rfl) q117 :); have q139 := (Tropic.Step.cmp_link _ q9 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q92) q96 :); have q145 := (fun (q119 : Tropic.Promo q4 false q18 q19) => have q134 := (fun (q131 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) =>
                              have q132 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q17 q6) (@Tropic.Step.sign_cover q4 q19 (@Tropic.Step.promo_sign q4 q18 q19 _ q119))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                              (@Tropic.Step.sign_cover q4 _ q131)) :); have q133 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q18 (@Tropic.Step.promo_sign q4 q15 q18 _ q92))) q132 :); (q1 q133 :) :);
                              have q135 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q4 q22 13 _ 23 rfl rfl) (Classical.byContradiction q134) :); have q138 := (fun (q126 : ¬Tropic.Cmp q4 q9 q19 (Slot.t s)) =>
                              have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q120 q126) (Tropic.Pack.spot (Nat.pow 23 13)) q135 :);
                              (Tropic.Lin.finish q4 q22 true q19 false (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q4 q22 12 q19 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 14))) (Tropic.Pack.spot (Nat.pow 23 13)))) (Tropic.Lin.plus _ _ _ _ _ q130 _ q136) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q119) :) :);
                              have q140 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q119) q139 :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 12 q19 23 rfl rfl) _ _ q120
                              (Classical.byContradiction q138) q140 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q22 _ q9 q18 _ (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) q19 _
                              (Tropic.spot_intro q4 q22 12 q19 23 rfl rfl) (@Tropic.Step.promo_cmp q4 q18 q19 _ q119) (@Tropic.Step.cmp_link q4 q9 q15 q18 (Tropic.Step.promo_cmp _ _ _ _ q92) q96) (Tropic.Mag.twoMark q4
                              (Scale.v q5.u))) _ q141 :); have q143 := (Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.plus _ _ _ _ q97 _ q142) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q143 (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 12 q19 23 rfl rfl) q145 :); have q151 := (fun (q98 : ¬Tropic.Cmp q4 q9 q18 q21) => have q147 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                              (Tropic.spot_intro q4 q22 18 q21 23 rfl rfl) q98 :); have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q146 (Tropic.Pack.spot (Nat.pow 23 18)) q147 :);
                              have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q118 _ q148 :); (Tropic.Lin.finish q4 q22 true q18 false (Tropic.Pack.spot (Nat.pow 23 11))
                              (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot
                              (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 23 17)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))))))
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot
                              (Nat.pow 23 18))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q149) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q92) :) :); have q152 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 18 q21 23 rfl rfl) (Classical.byContradiction q151) q139 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q165 := (fun
                              (q162 : Tropic.Good q4 true false q21) => have q163 := (Tropic.Step.sign_zero _ _ q162 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le s)) :); (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q151) q139 q163 :) :); have q167 := (fun (q153 : ¬Tropic.Cmp q4 q9 q21 q20) => have q155 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) q153 :); have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) q155 (Tropic.Pack.spot (Nat.pow 23 19)) q159 :);
                              have q161 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q154) _ q160 :); (Tropic.Lin.finish q4 q22 true q21 false (Tropic.Pack.spot (Nat.pow 23 18))
                              (Tropic.spot_intro q4 q22 18 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 17)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 23 17)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))))))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.spot (Nat.pow 23 19)))) q161 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) q165 :) :); have q168 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q151) q139 :); have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 18 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl)
                              (Classical.byContradiction q167) q168 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q170 := (Tropic.Mag.plus _ _ _ _ q97 _ (Tropic.Mag.plus _ _ _ _ q152 _ q169) :); have q171 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.plus q4 q22 _ _ q81 _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q75 (@Tropic.Step.cmp_z q4 _ q6 q7 q8)
                              (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) _ q170 :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q171
                              (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q172 :) :); have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 11 q18 23 rfl rfl) q173 :); have q190 := (fun
                              (q82 : ¬Tropic.Cmp q4 q9 q15 q20) => have q175 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) q82 :); have q176 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 17))) q175 2 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11)) q174 _ q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q15 _ q91) _ q177 :); (Tropic.Lin.finish q4 q22 true q15 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 17)) 2))))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 18)) (Tropic.Pack.spot (Nat.pow 23 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11))
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))
                              (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q178 _ q185) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) q188 :) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 17 q20 23 rfl rfl) (Classical.byContradiction q190) q96 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q192 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q75 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4
                              (Scale.v q5.u))) _ q191 :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q81 _ q192)
                              (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :) :); have q195 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q194 :); have q199 := (fun
                              (q42 : ¬Tropic.Cmp q4 q9 q6 q14) => have q196 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) q42 :); have q197 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 4))) q195 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q196 :); (Tropic.Lin.finish q4 q22 false q6 true (Tropic.Pack.spot (Nat.pow 23 1))
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                              (Tropic.Lin.plus _ _ _ _ _ q74 _ q197) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :) :); have q200 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) (Classical.byContradiction q199) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q41 _ q200) (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q201 :)
                            exact Classical.byContradiction q202)
  apply z.slot_br_transfer ls _ (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := z.toParams
                                     let q3 := q2.toSettings
                                     let q4 := q3.r
                                     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                                     let q6 := 6 * tax z s
                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                     let q10 := Tropic.Step.two q9
                                     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q12 := Slot.t s * 2
                                     let q13 := Slot.t s * (q12 / Slot.a s)
                                     let q14 := Tropic.Step.one q9
                                     have q15 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Scale.v q3.G) q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                     have q16 := Tropic.Step.cmp_link q9 (Scale.v q3.sharp) (Scale.v q3.G) q14 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                     let q17 := Scale.v q3.u
                                     let q18 := Tropic.Mag.join q9 (Scale.v q4) q17
                                     let q19 := Tropic.Op.sub q9 (Slot.self s) q13
                                     let q20 := q2.K0
                                     let q21 := q20 + 2
                                     let q22 := HB.ell (Slot.I s)
                                     let q23 := Slot.t s * Slot.nu s
                                     let q24 := HB.a (Slot.I s)
                                     let q25 : (Tropic.Basis q9) := { base := 31, env := Tropic.fork q9 12 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => Slot.self s) fun h => q19))
                                                                        (Tropic.fork q9 3 (fun h => q6) (Tropic.fork q9 4 (fun h => q21 * Slot.self s) fun h => q12))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Slot.t s) (Tropic.fork q9 7
                                                                        (fun h => q14) fun h => q21)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => (Slot.a s)⁻¹) fun h => q12 / Slot.a s) (Tropic.fork q9 11 (fun h => q3.bar) fun h => 2))))
                                                                        (Tropic.fork q9 18 (Tropic.fork q9 15 (Tropic.fork q9 13 (fun h => q20) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 q14 q20) fun h => Tropic.Op.sub q9 q14 q22))
                                       (Tropic.fork q9 16 (fun h => q22) (Tropic.fork q9 17 (fun h => q23 / 2) fun h => q23))) (Tropic.fork q9 21 (Tropic.fork q9 19 (fun h => Tropic.Op.sub q9 (q23 / 2) (Slot.self s)) (Tropic.fork q9 20
                                       (fun h => Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s)) fun h => Slot.nu s)) (Tropic.fork q9 23 (Tropic.fork q9 22 (fun h => Slot.mu s / Slot.b s) fun h => Tropic.Op.sub q9 (HB.b
                                       (Slot.I s)) q24) (Tropic.fork q9 24 (fun h => q24) fun h => HB.b (Slot.I s))))) }
                                     have q26 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl)
                                     have q27 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q26)
                                     have q28 := Tropic.spot_intro q9 q25 1 (Slot.self s) 31 rfl rfl
                                     have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q25 q6 _ (Tropic.spot_intro q9 q25 3 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 4 _ 31 rfl rfl) 1 6 (@Tropic.Op.scaleMul q9 _ _ q6 1 6 rfl
                                       (@Tropic.Op.castRow q9 6)))
                                     have q39 := Tropic.spot_intro q9 q25 9 ((Slot.a s)⁻¹) 31 rfl rfl
                                     let q41 := Tropic.Step.zero q9
                                     have q43 := fun (q40 : Tropic.Good q9 false false (Slot.a s)⁻¹) => @Iff.mp (0 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q41 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                       (@Tropic.Step.inv_good q9 q24 _ rfl _ _) (@Tropic.Step.of_zero q9 _ _ q40))
                                     have q44 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q43 (@Tropic.Mag.rightMark q9 q18 _ q17 (@Tropic.Mag.rootMark q9 q18))
                                     have q47 := fun (q45 : Tropic.Good q9 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q41 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q9
                                       (Slot.t s) true q45)
                                     have q48 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q25 6 (Slot.t s) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q47
                                       (@Tropic.Mag.rightMark q9 q18 _ q17 (@Tropic.Mag.rootMark q9 q18))
                                     have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 14 _ 31 rfl rfl) q20 _ (Tropic.spot_intro q9 q25 13 q20 31 rfl rfl) q14 _
                                       (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) (@Tropic.Op.subRow q9 q14 q20)) _ (@Tropic.Lin.rzNeg q9 q25 _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 15 _ 31 rfl rfl) q22 _
                                       (Tropic.spot_intro q9 q25 16 q22 31 rfl rfl) q14 _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) (@Tropic.Op.subRow q9 q14 q22)))
                                     have q53 := Tropic.spot_intro q9 q25 14 (Tropic.Op.sub q9 q14 q20) 31 rfl rfl
                                     have q54 := @Iff.mp (1 ≤ q20) (Tropic.Good q9 true true (Tropic.Op.sub q9 q14 q20)) (Tropic.Op.leSub q9 q14 q20) (@And.left _ _ (@Ambient.bound_K0 _))
                                     have q57 := fun (q55 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q14 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q9 q22 q14) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q14 q22)
                                       (@Tropic.Step.sign_cover q9 _ q55))
                                     have q58 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q9 q25 15 _ 31 rfl rfl) (Classical.byContradiction q57)
                                     have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Lin.ofGood _ _ _ q22 _ _ _ q53 q54) (Tropic.Pack.spot (Nat.pow 31 15)) q58
                                     have q61 := fun (q49 : ¬Tropic.Promo q9 true q22 q20) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q25 13 q20 31 rfl rfl) q49 :); have q52 := (Tropic.Lin.plus _ _ _ _ _
                                       (Tropic.Lin.ofZero _ _ true q22 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q51 :);
                                       (Tropic.Lin.finish q9 q25 true q22 true (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q9 q25 16 q22 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q59) 0 (@Tropic.checked q9 q25 _ 31 rfl rfl)
                                          (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q41 q22) (@HB.ell_pos _)) :)
                                     have q62 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61)
                                     have q65 := fun (q63 : Tropic.Good q9 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q41 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q9 q22 true q63)
                                     have q66 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q25 13 q20 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _))
                                       (Tropic.Step.cmp_link _ q10 _ _ q62 q65) (Tropic.Mag.twoMark q9 q18)
                                     have q67 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q48 2) _ q66
                                     have q69 := Tropic.spot_intro q9 q25 10 (q12 / Slot.a s) 31 rfl rfl
                                     have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q25 13 q20 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 12 2 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 8 q21 31 rfl rfl) rfl
                                     have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q25 _ (@Tropic.Lin.rscale q9 q25 _ _ (@Tropic.spot_intro q9 q25 12 _ 31 rfl rfl) q14 _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) 1 2
                                       (@Tropic.Op.castRow q9 2))) _ q80
                                     have q89 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q9 (Slot.t s) 2 q12 rfl) (Tropic.Op.castRow q9 2)
                                     have q90 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q25 5 q12 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 6 (Slot.t s) 31 rfl rfl) _ _ q89
                                     have q91 := Tropic.Lin.ofZero _ _ false q12 _ (Tropic.Lin.rzNeg _ _ _ q90)
                                     have q104 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q3.bar q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                     have q105 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                     have q106 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 q25 11 _ 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) (And.left q105) (@Tropic.Step.cmp_z q9 q17 _ q14 q104)
                                       (@Tropic.Mag.leftMark q9 q18 _ q17 (@Tropic.Mag.rootMark q9 q18))
                                     have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 11 _ 31 rfl rfl) q104 q16 _ q106 (@Tropic.checked q9 q25 _ 31 rfl rfl)
                                     have q120 := Tropic.checked q9 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 1)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 31 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))))))))) 31 rfl rfl
                                     have q125 := Tropic.Op.flipMul q9 q23 (Tropic.Op.inv q9 2) (q23 / 2) (Tropic.Op.divRow q9 q23 2)
                                     have q126 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                     have q127 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q25 17 (q23 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 18 q23 31 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q125 q126)
                                     have q128 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q25 _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 19 _ 31 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro q9 q25 17 (q23 / 2) 31 rfl rfl)
                                       (@Tropic.Op.subRow q9 _ _)) 2) _ (@Tropic.Lin.rzTimes q9 q25 _ (@Tropic.Lin.radd q9 q25 q19 _ (Tropic.spot_intro q9 q25 2 q19 31 rfl rfl) q13 _ (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) _ _ q28
                                       (@Tropic.Op.subRow q9 _ q13)) 2)
                                     have q129 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q127 _ q128)
                                     have q133 := fun (q131 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q41 (Slot.t s)) (Slot.t_pos s)
                                       (Tropic.Step.sign_cover _ _ q131)
                                     have q135 := Tropic.spot_intro q9 q25 21 (Slot.nu s) 31 rfl rfl
                                     have q136 := Tropic.spot_intro q9 q25 22 (Slot.mu s / Slot.b s) 31 rfl rfl
                                     have q138 := Tropic.Op.divRow q9 (Slot.t s * Slot.ell s) (HB.b (Slot.I s))
                                     have q141 := fun (q139 : ¬Tropic.Good q9 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 q41 q22) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q139)
                                     have q142 := Tropic.Step.prod_sign q9 (Slot.t s) q22 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q133) (Classical.byContradiction q141)
                                     let q144 := Tropic.Op.inv q9 (HB.b (Slot.I s))
                                     have q145 := Tropic.Lin.ofZero _ _ true q24 _ (@Tropic.Lin.rzNeg q9 q25 _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 23 _ 31 rfl rfl) q24 _ (Tropic.spot_intro q9 q25 24 q24 31 rfl rfl) _ _
                                       (@Tropic.spot_intro q9 q25 25 _ 31 rfl rfl) (@Tropic.Op.subRow q9 _ q24)))
                                     have q146 := Tropic.spot_intro q9 q25 25 (HB.b (Slot.I s)) 31 rfl rfl
                                     have q147 := Tropic.Step.inv_good q9 (HB.b (Slot.I s)) q144 rfl true true
                                     have q151 := fun (q149 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 (HB.b (Slot.I s)) q24)) => Iff.mp (Tropic.Op.ltNot q9 q24 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                       (@Tropic.Op.leSub q9 _ q24) (@Tropic.Step.sign_cover q9 _ q149))
                                     have q152 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q9 q25 23 _ 31 rfl rfl) (Classical.byContradiction q151)
                                     have q155 := fun (q143 : ¬Tropic.Good q9 true false q144) => have q148 := (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q146 (Iff.mp q147 (Tropic.Step.sign_cover _ _ q143)) :); have q153 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))) q148 (Tropic.Pack.spot (Nat.pow 31 23)) q152 :);
                                       (Tropic.Lin.finish q9 q25 true q24 true (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.spot_intro q9 q25 24 q24 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 31 23)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 25)))
                                          (Tropic.Pack.spot (Nat.pow 31 23)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q153) 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q41 q24) (HB.a_pos (Slot.I s))) :)
                                     have q156 := Tropic.Step.prod_sign q9 (Slot.t s * Slot.ell s) q144 (Slot.mu s / Slot.b s) q138 false false q142 (Classical.byContradiction q155)
                                     have q157 := fun (q137 : Tropic.Promo q9 false (Slot.nu s) (Slot.mu s / Slot.b s)) => Tropic.Step.promo_sign _ _ _ _ q137 q156
                                     have q158 := Tropic.spot_intro q9 q25 20 (Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s)) 31 rfl rfl
                                     have q159 := Tropic.Op.leSub q9 (Slot.mu s / Slot.b s) (Slot.nu s)
                                     have q160 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.mu s / Slot.b s) (Slot.nu s))) q159 (And.left (Slot.nu_bounds s))
                                     have q161 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ q158 q160
                                     have q162 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q136 q157) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))) q161
                                     have q163 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q25 _ _ _ (@Tropic.Lin.radd q9 q25 _ _ (@Tropic.spot_intro q9 q25 20 _ 31 rfl rfl) _ _ q135 _ _ (@Tropic.spot_intro q9 q25 22 _ 31 rfl rfl)
                                       (@Tropic.Op.subRow q9 _ _))) _ q162
                                     have q165 := fun (q134 : ¬Tropic.Good q9 true false (Slot.nu s)) => Tropic.Lin.finish q9 q25 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 31 21)) q135 (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 20))))) q163 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) q134
                                     have q166 := Tropic.Step.prod_sign q9 (Slot.t s) (Slot.nu s) q23 rfl false false (Classical.byContradiction q133) (Classical.byContradiction q165)
                                     have q167 := fun (q130 : Tropic.Promo q9 false q19 q23) => Tropic.Step.promo_sign _ _ _ _ q130 q166
                                     have q168 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q25 18 q23 31 rfl rfl) q167
                                     have q169 := Tropic.Lin.plus _ _ _ _ _ q129 (Tropic.Pack.spot (Nat.pow 31 18)) q168
                                     have q170 := Tropic.spot_intro q9 q25 19 (Tropic.Op.sub q9 (q23 / 2) (Slot.self s)) 31 rfl rfl
                                     have q171 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (q23 / 2) (Slot.self s))) (Tropic.Op.leSub q9 (q23 / 2) (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
                                     have q172 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q170 q171) 2
                                     have q193 := Tropic.checked q9 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 2)))))) 31 rfl rfl
                                     have q195 := fun (q1 : ¬Scale.Mod q4 q6) => have q35 := (fun (q29 : ¬Tropic.Cmp q9 q10 q6 (q21 * Slot.self s)) => have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                       (@Tropic.spot_intro q9 q25 4 _ 31 rfl rfl) q29 :); have q32 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q31 6 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                       (Tropic.Lin.ofZero _ _ false q6 _ q30) _ q32 :); (Tropic.Lin.finish q9 q25 false q6 true (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro q9 q25 3 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 4)) 6)))) (Tropic.Pack.times (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 31 4))) 6)) q33 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) (@Tropic.Step.cmp_z q9 _ q6 q14 q1) :) :); have q36 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35)
                                       (@Tropic.Step.cmp_z q9 _ q6 q14 q1) :); have q37 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q25 8 q21 31 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q9 q25 4 _ 31 rfl rfl) rfl q36 :);
                                       have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q27 3) _ (Tropic.Mag.ofUnit _ _ q18 _ q37) :); have q68 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q44 _ q67) :);
                                       have q73 := (fun (q71 : Tropic.Good q9 false false (Slot.self s)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35) (@Tropic.Step.cmp_z q9 _ q6 q14 q1)
                                       (@Tropic.Step.prod_right q9 q21 _ _ rfl q71) :); have q85 := (fun (q83 : Tropic.Good q9 false false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q35)
                                       (@Tropic.Step.cmp_z q9 _ q6 q14 q1) (@Tropic.Step.prod_left q9 q21 _ _ rfl q83) :); have q123 := (fun (q7 : Tropic.Cmp q9 q10 (Slot.self s) q13) => have q75 := (fun (q70 : Tropic.Good q9 false false
                                       (q12 / Slot.a s)) => have q74 := (Tropic.Step.prod_right q9 (Slot.t s) (q12 / Slot.a s) q13 rfl q70 :); (Tropic.Step.cmp_link _ _ _ _ q7 q73 q74 :) :); have q76 := (Tropic.Mag.ofMul _ _ _ _
                                       (Tropic.spot_intro q9 q25 5 q12 31 rfl rfl) _ _ q39 _ _ q69 (Tropic.Op.divRow q9 q12 q24) q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q25 q18 _ (@Tropic.Mag.ofMul q9 q25 _ _
                                       (Tropic.spot_intro q9 q25 6 (Slot.t s) 31 rfl rfl) _ _ q69 q13 _ (@Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q10 _ q13 q7 q73))) _ (@Tropic.Mag.weak q9 q25 q18 q10 q6 _
                                       (Tropic.spot_intro q9 q25 3 q6 31 rfl rfl) _ _ (@Tropic.spot_intro q9 q25 4 _ 31 rfl rfl) (Classical.byContradiction q35) (@Tropic.Step.cmp_z q9 _ q6 q14 q1) (Tropic.Mag.twoMark q9 q18)) :);
                                       have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q76) _ q77 :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _ (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) q7 q73
                                       (Tropic.Mag.twoMark q9 q18) :); have q97 := (fun (q94 : Tropic.Good q9 false false q12) => have q95 := (Tropic.Step.prod_left q9 q12 ((Slot.a s)⁻¹) (q12 / Slot.a s)
                                       (Tropic.Op.divRow q9 q12 q24) q94 :); have q96 := (Tropic.Step.prod_right q9 (Slot.t s) (q12 / Slot.a s) q13 rfl q95 :); (Tropic.Step.cmp_link _ _ _ _ q7 q73 q96 :) :); have q99 := (fun
                                       (q88 : ¬Tropic.Cmp q9 q10 q12 (Slot.t s)) => have q92 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q25 6 (Slot.t s) 31 rfl rfl) q88 :); have q93 := (Tropic.Lin.times _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q92 2 :); (Tropic.Lin.finish q9 q25 false q12 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q9 q25 5 q12 31 rfl rfl) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 6)) 2)))) (Tropic.Pack.times
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) 2)) (Tropic.Lin.plus _ _ _ _ _ q91 _ q93) 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) q97 :) :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _
                                       (Tropic.spot_intro q9 q25 5 q12 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 6 (Slot.t s) 31 rfl rfl) (Classical.byContradiction q99) q97 (Tropic.Mag.twoMark q9 q18) :); have q109 := (fun
                                       (q82 : Tropic.Cmp q9 q10 q21 q14) => have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q25 8 q21 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) q82 q85
                                       (Tropic.Mag.twoMark q9 q18) :); have q101 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.plus _ _ _ _ q87 _ q100) :); have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q25 q18 _ q38 _
                                       (@Tropic.Mag.plus q9 q25 q18 _ q44 _ (@Tropic.Mag.plus q9 q25 q18 _ (Tropic.Mag.times _ _ _ _ q48 2) _ (Tropic.Mag.ofUnit _ _ q18 _ q76)))) _ (Tropic.Mag.plus _ _ _ _ q77 _ q101) :);
                                       have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 3 q6 31 rfl rfl) q1 q16 _ q102 (@Tropic.checked q9 q25 _ 31 rfl rfl) :);
                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q103 q107) :) :); have q110 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) q109 :);
                                       have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q110 2 :); have q116 := (fun (q79 : ¬Tropic.Cmp q9 q10 q21 q20) =>
                                       have q112 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q25 13 q20 31 rfl rfl) q79 :); have q113 := (Tropic.Lin.plus _ _ _ _ _ q111 (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 13))) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q81) _ q113 :); (Tropic.Lin.finish q9 q25 false q21 true (Tropic.Pack.spot (Nat.pow 31 8))
                                       (Tropic.spot_intro q9 q25 8 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 12)) 1) (Tropic.Pack.swap
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) q114 0
                                       (@Tropic.checked q9 q25 _ 31 rfl rfl) q85 :) :); have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q25 8 q21 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 13 q20 31 rfl rfl)
                                       (Classical.byContradiction q116) q85 (Tropic.Mag.twoMark q9 q18) :); have q118 := (Tropic.Mag.plus _ _ _ _ q117 _ (Tropic.Mag.plus _ _ _ _ q87 _ q100) :); have q119 := (Tropic.Mag.plus _ _ _ _ q68 _
                                       (Tropic.Mag.plus _ _ _ _ q78 _ q118) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q25 7 q14 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 3 q6 31 rfl rfl) q1 q16 _ q119 q120 :);
                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q107) :) :); have q178 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) q123 :); have q183 := (fun
                                       (q177 : ¬Tropic.Cmp q9 q10 (Slot.self s) q19) => have q179 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q25 2 q19 31 rfl rfl) q177 :); have q180 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q178 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q179 :); have q181 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q25 _ _ _
                                       (@Tropic.Lin.radd q9 q25 q19 _ (Tropic.spot_intro q9 q25 2 q19 31 rfl rfl) q13 _ (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) _ _ q28 (@Tropic.Op.subRow q9 _ q13))) _ q180 :);
                                       (Tropic.Lin.finish q9 q25 false (Slot.self s) true (Tropic.Pack.spot (Nat.pow 31 1)) q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot
                                       (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 2))))) q181 0 (@Tropic.checked q9 q25 _ 31 rfl rfl) q73 :) :); have q186 := (fun (q176 : Tropic.Good q9 true false q19) => have q184 := (Tropic.Step.sign_zero _ _ q176 (@Iff.mp _ _
                                       (@Tropic.Op.leSub q9 _ q13) (@And.right _ _ (@Slot.self_bounds s))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q73 q184 :) :); have q188 := (fun
                                       (q124 : ¬Tropic.Promo q9 true q19 q13) => have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) q124 :); have q174 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 31 0))) q173 2 :); have q175 := (Tropic.Lin.plus _ _ _ _ _ q169 _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q174) :); (Tropic.Lin.finish q9 q25 true q19 false (Tropic.Pack.spot
                                       (Nat.pow 31 2)) (Tropic.spot_intro q9 q25 2 q19 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 17)) 2)
                                       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 18)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 19))
                                       (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot
                                       (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) 2))) (Tropic.Pack.spot (Nat.pow 31 18))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) 2))) q175 1 (@Tropic.checked q9 q25 _ 31 rfl rfl) q186 :) :); have q189 := (Tropic.Step.promo_cmp _ _ _ _
                                       (Classical.byContradiction q188) :); have q190 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q183) q73 :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ q28 _ _
                                       (Tropic.spot_intro q9 q25 2 q19 31 rfl rfl) (Classical.byContradiction q183) q73 (Tropic.Mag.rootMark q9 q10) :); have q192 := (Tropic.Mag.weak _ _ _ q10 _ _
                                       (Tropic.spot_intro q9 q25 2 q19 31 rfl rfl) _ _ (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) q189 q190 (Tropic.Mag.rootMark q9 q10) :); have q194 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (Tropic.spot_intro q9 q25 0 q13 31 rfl rfl) _ _ q28 q123 (Tropic.Step.cmp_link _ q10 _ _ q189 q190) _ (Tropic.Mag.plus _ _ _ _ q191 _ q192) q193 :); (Tropic.Mag.finish _ _ q194 :)
                                     exact Classical.byContradiction q195)) z.worn_canon z.worn_sep hm hn hc k
  obtain ⟨t,i,ht,tax,d⟩ := z.dyad_above_cost hs
  have lt : z.Live t := by (set_option backward.isDefEq.respectTransparency false in
                            let q2 := z.toParams
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := q2.toSettings
                            let q6 := slotCap q2
                            let q7 := Tropic.Step.one q4
                            have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                            let q9 := Tropic.Step.two q4
                            have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                            have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                            let q13 := HB.ell (Slot.I s)
                            let q14 := Tropic.Op.sub q4 q7 q13
                            let q15 := Tropic.Op.sub q4 q6 q7
                            let q16 := (Slot.a t)⁻¹
                            let q17 := Tropic.Op.sub q4 (HB.b (Slot.I t)) q6
                            let q18 := Tropic.Op.sub q4 q16 q6
                            have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q20 := HB.a (Slot.I t)
                            let q21 := Tropic.Op.sub q4 (HB.b (Slot.I t)) (2 * Slot.a t)
                            let q22 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => q14) fun h => q13))
                                                               (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => q15) fun h => q2.K0) (Tropic.fork q4 6 (fun h => Tropic.Op.sub q4 q7 q2.K0) fun h => q16))) (Tropic.fork q4 11 (Tropic.fork q4 9
                              (Tropic.fork q4 8 (fun h => q17) fun h => q18) (Tropic.fork q4 10 (fun h => Tropic.Op.sub q4 (Slot.t t) q6) fun h => Slot.t t)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => HB.b (Slot.I t)) fun h =>
                              2 * Slot.a t) (Tropic.fork q4 14 (fun h => q20) (Tropic.fork q4 15 (fun h => q21) fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q20)))) }
                            have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (Tropic.Op.subRow q4 q7 q13)
                            have q24 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzNeg _ _ _ q23)
                            let q27 := Tropic.Step.zero q4
                            have q29 := fun (q26 : ¬Tropic.Good q4 true false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q27 q13) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q26)
                            have q30 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) (Classical.byContradiction q29)
                            have q34 := fun (q32 : Tropic.Good q4 true true q14) => @Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q4 q13 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q7 q13) q32)
                            have q36 := fun (q12 : ¬Tropic.Cmp q4 q9 q14 q7) => have q25 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) q12 :); have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 0))) q25 (Tropic.Pack.spot (Nat.pow 23 3)) q30 :);
                              (Tropic.Lin.finish q4 q22 true q14 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro q4 _ 2 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.spot
                                 (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q31) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) q34 :)
                            have q40 := fun (q37 : Tropic.Good q4 false false q14) => have q38 := (@Iff.mpr _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 q7 q13) (Tropic.Step.of_zero _ _ true q37) :);
                              (@Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q4 q13 q7) (Slot.ell_lt s) q38 :)
                            have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (Classical.byContradiction q36) q40 (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                            have q43 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q4 q22 _ (@Tropic.Lin.radd q4 q22 q15 _ (@Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)) _ q23)
                            have q46 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q4 q22 _ (Tropic.Lin.rzNeg _ _ _ q23) _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 6 _ 23 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q22 5 _ 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@Tropic.Op.subRow q4 q7 _)))
                            have q50 := fun (q48 : ¬Tropic.Good q4 true false q14) => @Iff.mp (q13 < 1) _ (Tropic.Op.ltNot q4 q13 q7) (Slot.ell_lt s) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q7 q13) (@Tropic.Step.sign_cover q4 q14 q48))
                            have q51 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) (Classical.byContradiction q50)
                            have q52 := Tropic.spot_intro q4 q22 6 (Tropic.Op.sub q4 q7 q2.K0) 23 rfl rfl
                            have q53 := @Iff.mp (1 ≤ q2.K0) (Tropic.Good q4 true true (Tropic.Op.sub q4 q7 q2.K0)) (@Tropic.Op.leSub q4 q7 _) (@And.left _ _ (@Ambient.bound_K0 _))
                            have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q52 q53)
                            have q56 := fun (q45 : ¬Tropic.Promo q4 true q13 q2.K0) => have q47 := (Tropic.Lin.plus _ _ _ _ _ q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (@Tropic.Lin.ofNotPromo q4 q22 q13 _ _ _
                              (@Tropic.spot_intro q4 q22 5 _ 23 rfl rfl) q45) :); (Tropic.Lin.finish q4 q22 true q13 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot
                                                                                     (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
                                                                                     (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Lin.plus _ _ _ _ _ q47 _ q54) 0
                                                                                     (@Tropic.checked q4 q22 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 q27 q13) (HB.ell_pos (Slot.I s))) :)
                            have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
                            have q60 := fun (q58 : Tropic.Good q4 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 q27 q13) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q4 q13 true q58)
                            have q61 := Tropic.Mag.weak _ _ _ q9 _ _ (@Tropic.spot_intro q4 q22 5 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ q9 _ _ q57 q60)
                              (Tropic.Mag.twoMark q4 (Scale.v q5.u))
                            have q64 := fun (q44 : Tropic.Cmp q4 q9 q6 q13) => have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.plus q4 q22 _ _ (@Tropic.Mag.weak q4 q22 _ q9 q13 _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q22 5 _ 23 rfl rfl) q57 q60 (Tropic.Mag.twoMark q4 (Scale.v q5.u))) _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q13 _
                              (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) q44 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q62 (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :)
                            have q65 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) q64
                            have q66 := Tropic.Lin.plus _ _ _ _ _ q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q65
                            have q72 := fun (q68 : Tropic.Good q4 false false q20) => have q69 := (Iff.mpr (Tropic.Step.inv_good q4 q20 q16 rfl false false) q68 :); have q70 := (Iff.mp (Tropic.Step.inv_good q4 q20 q16 rfl true true)
                              (Tropic.Step.of_zero q4 q16 true q69) :); (@Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q27 q20) (HB.a_pos (Slot.I t)) q70 :)
                            have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.left _ _ ht) q72 (@Tropic.Mag.rootMark q4 _)
                            have q75 := Tropic.spot_intro q4 q22 13 (2 * Slot.a t) 23 rfl rfl
                            have q76 := Tropic.Op.scaleMul q4 2 q20 (2 * Slot.a t) 1 2 rfl (Tropic.Op.castRow q4 2)
                            have q77 := Tropic.Lin.rscale _ _ _ _ q75 _ _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) _ _ q76
                            have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q17 _ (@Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _
                              (@Tropic.spot_intro q4 q22 12 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (Tropic.Lin.rzNeg _ _ _ q77)
                            have q79 := Tropic.spot_intro q4 q22 12 (HB.b (Slot.I t)) 23 rfl rfl
                            have q80 := Tropic.Op.subRow q4 (HB.b (Slot.I t)) (2 * Slot.a t)
                            have q81 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 15 q21 23 rfl rfl) _ _ q75 _ _ q79 q80
                            have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q7 _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) q6 _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (Tropic.Lin.rzNeg _ _ _ q23)
                            have q83 := Tropic.Lin.rzPlus _ _ _ q78 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q82)
                            have q88 := fun (q85 : Tropic.Good q4 false false q15) => have q86 := (@Iff.mpr _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q85) :);
                              (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q86 :)
                            have q91 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _ q79 (Tropic.Op.subRow q4 (HB.b (Slot.I t)) q6)
                            have q92 := Tropic.Lin.rzPlus _ _ _ q91 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 q18 _ (@Tropic.spot_intro q4 q22 9 q18 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q16 _
                              (@Tropic.spot_intro q4 q22 7 q16 23 rfl rfl) (@Tropic.Op.subRow q4 q16 q6)))
                            have q93 := Tropic.Lin.rzPlus _ _ _ q92 _ (@Tropic.Lin.rzPlus q4 q22 _ q77 _ (@Tropic.Lin.rzNeg q4 q22 _ q81))
                            have q96 := fun (q94 : ¬Tropic.Good q4 true false q16) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q27 q20) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q20 q16 rfl true true) (@Tropic.Step.sign_cover q4 q16 q94))
                            have q97 := Iff.mp (Tropic.Step.inv_good q4 q20 q16 rfl true false) (Classical.byContradiction q96)
                            have q98 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) q97
                            have q99 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 14)) q98 2
                            have q100 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q93) _ q99
                            have q104 := fun (q102 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q27 q20) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                              (Tropic.Step.inv_good q4 q20 q16 rfl true true) (@Tropic.Step.of_zero q4 q16 _ q102))
                            have q105 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 7 q16 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.left _ _ (@And.right _ _ ht)) q104 (@Tropic.Mag.rootMark q4 _)
                            have q112 := Tropic.spot_intro q4 q22 11 (Slot.t t) 23 rfl rfl
                            have q115 := fun (q113 : Tropic.Good q4 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) (Tropic.Op.ltNot q4 q27 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q4
                              (Slot.t t) true q113)
                            have q116 := Tropic.Mag.weak _ _ _ _ _ _ q112 _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) (@And.right _ _ (@And.right _ _ ht)) q115 (@Tropic.Mag.rootMark q4 _)
                            have q119 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q22 9 q18 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 7 q16 23 rfl rfl) (Tropic.Op.subRow q4 q16 q6)
                            have q120 := Tropic.Lin.rzPlus _ _ _ q119 _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 10 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _ q112
                              (@Tropic.Op.subRow q4 _ q6)))
                            have q121 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q22 7 q16 23 rfl rfl) (Classical.byContradiction q96)
                            have q122 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q120) (Tropic.Pack.spot (Nat.pow 23 7)) q121
                            have q146 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q22 _ (@Tropic.Lin.radd q4 q22 _ _ (@Tropic.spot_intro q4 q22 16 _ 23 rfl rfl) q20 _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) _ _ q79
                              (@Tropic.Op.subRow q4 _ q20))) _ (@Tropic.Lin.rzPlus q4 q22 _ (Tropic.Lin.rzNeg _ _ _ q77) _ q81)
                            have q150 := fun (q148 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I t)) q20)) => Iff.mp (Tropic.Op.ltNot q4 q20 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q20)
                              (@Tropic.Step.sign_cover q4 _ q148))
                            have q151 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q4 q22 16 _ 23 rfl rfl) (Classical.byContradiction q150)
                            have q171 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 3 q13 23 rfl rfl) (Classical.byContradiction q29)
                            have q172 := Tropic.Op.leSub q4 (HB.b (Slot.I t)) (2 * Slot.a t)
                            have q173 := @Iff.mp _ (Tropic.Good q4 true true q21) q172 (b_le t)
                            have q174 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 15 q21 23 rfl rfl) q173
                            have q175 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) (Classical.byContradiction q50)
                            have q176 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15))) q174 (Tropic.Pack.spot (Nat.pow 23 2)) q175
                            have q177 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q171 _ q176
                            have q180 := fun (q178 : Tropic.Good q4 true true q15) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q178)
                            have q194 := fun (q1 : ¬Live q2 t) => have q186 := (fun (q67 : Tropic.Cmp q4 q9 q6 q15) => have q106 := (Tropic.Mag.plus _ _ _ _ q105 _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q67 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :);
                              have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q67
                              (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :); have q165 := (fun (q84 : Tropic.Promo q4 false q15 q17) => have q89 := (Tropic.Mag.weak _ _ _ q9 _ _
                              (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) q88 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q109 := (fun
                              (q101 : Tropic.Cmp q4 q9 q17 q16) => have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q4 q22 _ _ q89 _ (@Tropic.Mag.weak q4 q22 _ q9 q17 _ (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) q16 _
                              (Tropic.spot_intro q4 q22 7 q16 23 rfl rfl) q101 (@Tropic.Step.cmp_link q4 q9 q15 q17 (Tropic.Step.promo_cmp _ _ _ _ q84) q88) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                              have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q107 (@Tropic.checked q4 q22 _ 23 rfl rfl) :);
                              (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 7 q16 23 rfl rfl) q109 :); have q131 := (Tropic.Step.cmp_link _ q9 _ _
                              (Tropic.Step.promo_cmp _ _ _ _ q84) q88 :); have q137 := (fun (q111 : Tropic.Promo q4 false q17 q18) => have q126 := (fun (q123 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t t) q6)) =>
                              have q124 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q16 q6) (@Tropic.Step.sign_cover q4 q18 (@Tropic.Step.promo_sign q4 q17 q18 _ q111))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6)
                              (@Tropic.Step.sign_cover q4 _ q123)) :); have q125 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q17 (@Tropic.Step.promo_sign q4 q15 q17 _ q84))) q124 :); (q1 q125 :) :);
                              have q127 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q22 10 _ 23 rfl rfl) (Classical.byContradiction q126) :); have q130 := (fun (q118 : ¬Tropic.Cmp q4 q9 q18 (Slot.t t)) =>
                              have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q112 q118) (Tropic.Pack.spot (Nat.pow 23 10)) q127 :);
                              (Tropic.Lin.finish q4 q22 true q18 false (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.spot_intro q4 q22 9 q18 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 11))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q128) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q111) :) :);
                              have q132 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q111) q131 :); have q133 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 9 q18 23 rfl rfl) _ _ q112
                              (Classical.byContradiction q130) q132 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q134 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q22 _ q9 q17 _ (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) q18 _
                              (Tropic.spot_intro q4 q22 9 q18 23 rfl rfl) (@Tropic.Step.promo_cmp q4 q17 q18 _ q111) (@Tropic.Step.cmp_link q4 q9 q15 q17 (Tropic.Step.promo_cmp _ _ _ _ q84) q88) (Tropic.Mag.twoMark q4
                              (Scale.v q5.u))) _ q133 :); have q135 := (Tropic.Mag.plus _ _ _ _ q117 _ (Tropic.Mag.plus _ _ _ _ q89 _ q134) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q135 (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q136 :) :); have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 9 q18 23 rfl rfl) q137 :); have q143 := (fun (q90 : ¬Tropic.Cmp q4 q9 q17 q21) => have q139 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                              (Tropic.spot_intro q4 q22 15 q21 23 rfl rfl) q90 :); have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 9)) q138 (Tropic.Pack.spot (Nat.pow 23 15)) q139 :);
                              have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q110 _ q140 :); (Tropic.Lin.finish q4 q22 true q17 false (Tropic.Pack.spot (Nat.pow 23 8))
                              (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                              (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 1)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 23 14)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))))
                              (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                              (Nat.pow 23 15))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q141) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q84) :) :); have q144 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 15 q21 23 rfl rfl) (Classical.byContradiction q143) q131 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q157 := (fun
                              (q154 : Tropic.Good q4 true false q21) => have q155 := (Tropic.Step.sign_zero _ _ q154 (@Iff.mp _ _ (@Tropic.Op.leSub q4 _ _) (@b_le t)) :); (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q143) q131 q155 :) :); have q159 := (fun (q145 : ¬Tropic.Cmp q4 q9 q21 q20) => have q147 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                              (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) q145 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q147 (Tropic.Pack.spot (Nat.pow 23 16)) q151 :);
                              have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q146) _ q152 :); (Tropic.Lin.finish q4 q22 true q21 false (Tropic.Pack.spot (Nat.pow 23 15))
                              (Tropic.spot_intro q4 q22 15 q21 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 16)) (Tropic.Pack.spot (Nat.pow 23 14)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                              (Tropic.Pack.spot (Nat.pow 23 14)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12))))))
                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.spot (Nat.pow 23 16)))) q153 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) q157 :) :); have q160 := (Tropic.Step.cmp_link _ _ _ _
                              (Classical.byContradiction q143) q131 :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 15 q21 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl)
                              (Classical.byContradiction q159) q160 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q162 := (Tropic.Mag.plus _ _ _ _ q89 _ (Tropic.Mag.plus _ _ _ _ q144 _ q161) :); have q163 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.plus q4 q22 _ _ q73 _ (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q67 (@Tropic.Step.cmp_z q4 _ q6 q7 q8)
                              (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) _ q162 :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ q163
                              (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :) :); have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q22 8 q17 23 rfl rfl) q165 :); have q182 := (fun
                              (q74 : ¬Tropic.Cmp q4 q9 q15 q20) => have q167 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) q74 :); have q168 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 14))) q167 2 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q166 _ q168 :); have q170 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q15 _ q83) _ q169 :); (Tropic.Lin.finish q4 q22 true q15 true (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 12))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 14)) 2))))) (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 15)) (Tropic.Pack.spot (Nat.pow 23 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))) (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))
                              (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q170 _ q177) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) q180 :) :); have q183 := (Tropic.Mag.weak _ _ _ _ _ _
                              (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 14 q20 23 rfl rfl) (Classical.byContradiction q182) q88 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q184 := (Tropic.Mag.plus _ _ _ _
                              (@Tropic.Mag.weak q4 q22 _ q9 q6 _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q15 _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q67 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4
                              (Scale.v q5.u))) _ q183 :); have q185 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q22 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q73 _ q184)
                              (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q185 :) :); have q187 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q22 4 q15 23 rfl rfl) q186 :); have q191 := (fun
                              (q42 : ¬Tropic.Cmp q4 q9 q6 q14) => have q188 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) q42 :); have q189 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                              (Tropic.Pack.spot (Nat.pow 23 4))) q187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q188 :); (Tropic.Lin.finish q4 q22 false q6 true (Tropic.Pack.spot (Nat.pow 23 1))
                              (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 0)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 23 0))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                              (Tropic.Lin.plus _ _ _ _ _ q66 _ q189) 0 (@Tropic.checked q4 q22 _ 23 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q22 1 q6 23 rfl rfl) _ _
                              (Tropic.spot_intro q4 q22 2 q14 23 rfl rfl) (Classical.byContradiction q191) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q41 _ q192) (@Tropic.checked q4 q22 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q193 :)
                            exact Classical.byContradiction q194)
  have hx : z.u.Mod s.mu := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toSettings
                                let q3 := q2.u
                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                let q6 := Tropic.Step.one q5
                                have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                let q9 := Scale.v q3
                                let q10 := HB.ell (Slot.I s)
                                have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) 0 q6 11 rfl rfl
                                have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                                let q14 := Tropic.Step.zero q5
                                have q16 := fun (q13 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5
                                  (Slot.t s) true q13)
                                have q19 := fun (q17 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q14 q10) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q10 true q17)
                                have q20 := Tropic.Step.prod_nz q5 (Slot.t s) q10 (Slot.t s * Slot.ell s) rfl q16 q19
                                have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) 2 (Slot.t s) 11 rfl rfl
                                have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) 3 q10 11 rfl rfl
                                have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) 1 (Slot.t s * Slot.ell s) 11 rfl rfl
                                have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                                have q25 := Tropic.Mag.ofMul _ _ _ _ q21 _ _ q22 _ _ q23 q24 q20
                                have q26 := Tropic.Mag.ofUnit q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q12
                                have q27 := Tropic.Mag.ofUnit _ _ q9 _ q25
                                have q29 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q10 _ q22 q6 _ q11 (@Tropic.Op.subRow q5 q6 q10)))
                                have q32 := fun (q30 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q5 q10 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q10)
                                  (@Tropic.Step.sign_cover q5 _ q30))
                                have q33 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) 4 (Tropic.Op.sub q5 q6 q10) 11 rfl rfl
                                have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q33 (Classical.byContradiction q32)
                                have q37 := fun (q28 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q6) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q28)
                                  (Tropic.Pack.spot (Nat.pow 11 4)) q34 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s)
                                                                               (Tropic.fork q5 3 (fun h => q10) fun h => Tropic.Op.sub q5 q6 q10)) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) q22 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) 0
                                                                               (@Tropic.checked q5 _ _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q14 q10) (HB.ell_pos (Slot.I s))) :)
                                have q38 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q11 (Classical.byContradiction q37) q19 (Tropic.Mag.twoMark q5 q9)
                                have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q9 q9 _ _ q21 q6 _ q11 (@And.right _ _ (@And.right _ _ hs)) q16 (@Tropic.Mag.rootMark q5 q9)) _ q38
                                have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) _ q39
                                have q41 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10)
                                  fun h => Tropic.Op.sub q5 q6 q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 11 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                have q43 := fun (q1 : ¬Scale.Mod q3 (Slot.mu s)) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q23 q1 q8 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :)
                                exact Classical.byContradiction q43)
  have b := z.slot_br_dyad ht d hx hy z.worn_canon z.worn_sep ha w (OkB.route_sep_from ha _)
  have a := (z.slot_ev ht ls.mu hx (by (set_option backward.isDefEq.respectTransparency false in
                                        let q2 := z.toSettings
                                        let q3 := Scale.v q2.u
                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                        have q6 := Tropic.Op.subRow q5 (Slot.t s * Slot.ell s) (Slot.t s * Slot.ell s)
                                        let q7 := max (Slot.mu s - Slot.mu s) 0
                                        let q8 := Tropic.Op.sub q5 q7 (Slot.mu s - Slot.mu s)
                                        let q9 : (Tropic.Basis q5) := { base := 13, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => Slot.mu s - Slot.mu s) (Tropic.fork q5 1 (fun h => Slot.t s * Slot.ell s) fun h => q8))
                                                                          (Tropic.fork q5 3 (fun h => q7) (Tropic.fork q5 4 (fun h => Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)) fun h => Tropic.Step.zero q5)) }
                                        have q10 := Tropic.spot_intro q5 q9 0 (Slot.mu s - Slot.mu s) 13 rfl rfl
                                        have q11 := Tropic.spot_intro q5 q9 1 (Slot.t s * Slot.ell s) 13 rfl rfl
                                        have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q11 q6)
                                        have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q9 2 q8 13 rfl rfl) _ _ q10 _ _ (Tropic.spot_intro q5 q9 3 q7 13 rfl rfl) (Tropic.Op.subRow q5 q7 (Slot.mu s - Slot.mu s))
                                        have q14 := Tropic.Lin.ofZero _ _ false q7 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q13)
                                        let q17 := Tropic.Step.one q5
                                        have q19 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Settings.roof q2).h) (Scale.v q2.G) q17) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                        have q20 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q17 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q19)
                                        have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q11 q6) _ (@Tropic.Lin.rzPlus q5 q9 _ (@Tropic.Lin.rzNeg q5 q9 _ q13) _ (@Tropic.Lin.radd q5 q9 _ _
                                          (@Tropic.spot_intro q5 q9 4 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q5 q9 5 _ 13 rfl rfl) q7 _ (Tropic.spot_intro q5 q9 3 q7 13 rfl rfl) (@Tropic.Op.subRow q5 q7 _)))
                                        have q24 := Tropic.spot_intro q5 q9 5 (Tropic.Step.zero q5) 13 rfl rfl
                                        have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q5)
                                        have q26 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 (Tropic.Step.of_zero _ _ true q25)
                                        have q27 := Tropic.spot_intro q5 q9 4 (Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)) 13 rfl rfl
                                        have q33 := Tropic.Op.maxX q5 (Slot.mu s - Slot.mu s) (Tropic.Step.zero q5)
                                        have q36 := fun (q22 : ¬Tropic.Good q5 false false q8) => have q28 := (Tropic.Op.maxComp q5 (Slot.mu s - Slot.mu s) (Tropic.Step.zero q5) q22 :); have q29 := (Tropic.Step.of_zero _
                                          (Tropic.Op.sub q5 q7 (Tropic.Step.zero q5)) true q28 :); have q30 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q26 (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q27 q29) :); have q31 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) _ q30 :); have q34 := (fun
                                          (q32 : Tropic.Good q5 true true q8) => q22 (Tropic.Step.sign_zero _ q8 q33 q32) :);
                                          (Tropic.Lin.finish q5 q9 true q8 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q5 q9 2 q8 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4))
                                             (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 13 4))))) q31 0 (@Tropic.checked q5 q9 _ 13 rfl rfl) q34 :)
                                        have q42 := fun (q1 : ¬AlmostLE q3 (Slot.mu s) (Slot.mu s)) => have q18 := (fun (q16 : ¬Tropic.Cmp q5 q3 q17 q7) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q21 := (Tropic.Step.cmp_link _ _ _ _
                                          (Classical.byContradiction q18) q20 :); have q38 := (fun (q15 : Tropic.Cmp q5 (Tropic.Step.two q5) q7 q8) => Tropic.Step.cmp_link _ _ _ _ q15 q21 (Classical.byContradiction q36) :);
                                          have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q9 2 q8 13 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ q14 (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 13 2))) q39 :); (Tropic.Lin.finish q5 q9 false q7 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q40 0 (@Tropic.checked q5 q9 _ 13 rfl rfl) q21 :)
                                        exact Classical.byContradiction q42))).comp (z.slot_critical hs)
  have g := ((z.slot_res lt i hy z.worn_sep).comp b).comp a
  rw [Hom.comp_id,z.res_br lt i hc,Hom.comp_assoc,z.res_ev lt i ls.mu,z.ev_self ls,Hom.comp_id] at g
  exact g.relax (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := Scale.v z.u
                     let q3 := Station.tax z s + 0 + (Station.tax z t + Station.tax z s)
                     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                     let q7 := q3 - 6 * Station.tax z s
                     let q8 := max q7 0
                     let q9 := Tropic.Op.sub q6 q8 (Tropic.Step.zero q6)
                     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                     let q11 : (Tropic.Basis q6) := { base := 37, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => (z.K0 + 2) * Slot.self s) (Tropic.fork q6 1 (fun h => Tropic.Step.zero q6) fun h =>
                                                        Station.tax z s + 0)) (Tropic.fork q6 3 (fun h => (z.K0 + 2) * Slot.self t) (Tropic.fork q6 4 (fun h => Station.tax z t + Station.tax z s) fun h => q3))) (Tropic.fork q6 8
                       (Tropic.fork q6 6 (fun h => 6 * Station.tax z s) (Tropic.fork q6 7 (fun h => q7) fun h => Tropic.Op.sub q6 q8 q7)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q8) fun h => q9) (Tropic.fork q6 11 (fun h =>
                       4 * Station.tax z s) fun h => Tropic.Op.sub q6 ((z.K0 + 2) * Slot.self t) (4 * Station.tax z s)))) }
                     have q12 := Tropic.spot_intro q6 q11 2 (Station.tax z s + 0) 37 rfl rfl
                     have q13 := Tropic.spot_intro q6 q11 4 (Station.tax z t + Station.tax z s) 37 rfl rfl
                     have q14 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ (Tropic.spot_intro q6 q11 5 q3 37 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q3)
                     have q15 := Tropic.spot_intro q6 q11 6 (6 * Station.tax z s) 37 rfl rfl
                     have q16 := Tropic.Lin.rscale _ _ _ _ q15 _ _ (@Tropic.spot_intro q6 q11 0 _ 37 rfl rfl) _ _ (@Tropic.Op.scaleMul q6 _ _ _ 1 6 rfl (@Tropic.Op.castRow q6 6))
                     have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 37 rfl rfl) _ _
                       (@Tropic.spot_intro _ _ 2 _ 37 rfl rfl) rfl) _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 37 rfl rfl) rfl)) _
                       (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q7 _ (@Tropic.spot_intro q6 q11 7 q7 37 rfl rfl) _ _ q15 q3 _ (Tropic.spot_intro q6 q11 5 q3 37 rfl rfl)
                       (@Tropic.Op.subRow q6 q3 _))) _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 8 _ 37 rfl rfl) q7 _ (@Tropic.spot_intro q6 q11 7 q7 37 rfl rfl) q8 _ (@Tropic.spot_intro q6 q11 9 q8 37 rfl rfl)
                       (@Tropic.Op.subRow q6 q8 q7))
                     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q6 q11 _ _ (@Tropic.spot_intro q6 q11 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 0 _ 37 rfl rfl) 1 4 (@Tropic.Op.scaleMul q6 _ _ _ 1 4 rfl
                       (@Tropic.Op.castRow q6 4)))
                     have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.radd q6 q11 _ _ (@Tropic.spot_intro q6 q11 12 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 3 _ 37 rfl rfl)
                       (@Tropic.Op.subRow q6 _ _))
                     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _ (@Tropic.spot_intro q6 q11 10 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 1 _ 37 rfl rfl) q8 _
                       (@Tropic.spot_intro q6 q11 9 q8 37 rfl rfl) (@Tropic.Op.subRow q6 q8 _))) _ q20
                     have q22 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
                     have q25 := Tropic.Lin.ofZero _ _ false q8 _ (@Tropic.Lin.rzNeg q6 q11 _ (@Tropic.Lin.radd q6 q11 q9 _ (@Tropic.spot_intro q6 q11 10 q9 37 rfl rfl) _ _ (@Tropic.spot_intro q6 q11 1 _ 37 rfl rfl) q8 _
                       (Tropic.spot_intro q6 q11 9 q8 37 rfl rfl) (@Tropic.Op.subRow q6 q8 _)))
                     have q26 := Tropic.spot_intro q6 q11 1 (Tropic.Step.zero q6) 37 rfl rfl
                     let q30 := Tropic.Step.one q6
                     have q34 := fun (q32 : Tropic.Good q6 false false q30) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q32)
                     have q43 := Tropic.spot_intro q6 q11 12 (Tropic.Op.sub q6 ((z.K0 + 2) * Slot.self t) (4 * Station.tax z s)) 37 rfl rfl
                     have q44 := @Iff.mp (Station.tax z t ≤ 4 * Station.tax z s) (Tropic.Good q6 true true (Tropic.Op.sub q6 ((z.K0 + 2) * Slot.self t) (4 * Station.tax z s))) (@Tropic.Op.leSub q6 _ _) tax
                     have q52 := fun (q1 : ¬AlmostLE q2 q3 (6 * Station.tax z s)) => have q31 := (fun (q29 : ¬Tropic.Cmp q6 q2 q30 q8) => q1 (@Iff.mpr _ _ (@Iff.refl _) q29) :); have q35 := (Tropic.Step.cmp_link _ _ _ _
                       (Classical.byContradiction q31) q34 :); have q37 := (fun (q24 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q8 q9) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q11 10 q9 37 rfl rfl) q24 :);
                       have q28 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q26 rfl) (Tropic.Pack.spot (Nat.pow 37 10)) q27 :); (Tropic.Lin.finish q6 q11 false q8 false
                       (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro q6 q11 9 q8 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot
                       (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Lin.plus _ _ _ _ _ q25 _ q28) 0
                       (@Tropic.checked q6 q11 _ 37 rfl rfl) q35 :) :); have q40 := (fun (q23 : ¬Tropic.Good q6 false false (Tropic.Op.sub q6 q8 q7)) => have q38 := (Tropic.Op.maxComp q6 q7 (Tropic.Step.zero q6) q23 :);
                       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q38 :) :); have q41 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                       (@Tropic.spot_intro q6 q11 8 _ 37 rfl rfl) q41 :); have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))
                       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q43 q44) :); have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q22) _ q45 :); have q50 := (fun (q47 : Tropic.Good q6 true true q9) =>
                       have q48 := (Tropic.Step.sign_zero _ q9 (Tropic.Op.maxY q6 q7 (Tropic.Step.zero q6)) q47 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q35 q48 :) :);
                       (Tropic.Lin.finish q6 q11 true q9 true (Tropic.Pack.spot (Nat.pow 37 10)) (@Tropic.spot_intro _ _ 10 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
                          (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 4)))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 6)))))
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))))
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 8)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 37 0)) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
                          (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                          (Nat.pow 37 12))))) q46 0 (@Tropic.checked q6 q11 _ 37 rfl rfl) q50 :)
                     exact Classical.byContradiction q52))

set_option maxHeartbeats 4000000 in
/-- To bound a commuting map it suffices to bound it on twisted
modes and a translated pair of widths. -/
theorem slot_shift_to (hs : s.Mod z.u) (ht : t.Mod z.u)
    {x' y' : ℝˢ} (hx : z.u.Mod x) (hy : z.u.Mod y) (hx' : z.u.Mod x')
    (eq : x' - x =ₐ[z.u.v] y' - y)
    (hm : z.Worn M) (hn : z.Worn N)
    {f : z.X s ⟶ₕ z.X t} {c}
    (sq : ∀ e, z.Cheap (z.powMat z.q e) →
      f.comp (z.ver s (z.powMat z.q e)) = (z.ver t (z.powMat z.q e)).comp f)
    (h : ∀ e, z.Worn (M.twist z.q e) → z.Worn (N.twist z.q e) →
      (z.slot s x' (M.twist z.q e)).Budget z.u (z.slot t y' (N.twist z.q e)) f c) :
    (z.slot s x M).Budget z.u (z.slot t y N) f c := by
  obtain ⟨e,he⟩ : ∃ e, x + z.fare z.q e =ₐ[z.u.v] x' := by
    use z.step z.q (x'-x) - (z.step z.q (x-x') : ℤˢ)
    rw [z.fare_sub_exp]; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toParams
                          let q3 := q2.toSettings
                          let q4 := Scale.v q3.u
                          let q5 := q3.q
                          let q6 := x' - x
                          let q7 : (Hy ℤ) := hnatCast (step q2 q5 q6)
                          let q8 := fare q2 q5 q7
                          let q9 := x - x'
                          let q10 : (Hy ℤ) := hnatCast (step q2 q5 q9)
                          let q11 := fare q2 q5 q10
                          let q12 := x + (q8 - q11)
                          have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q15 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                          let q16 := Scale.v q3.sharp
                          let q17 := Tropic.Step.one q15
                          have q18 := @Iff.mp _ (¬Tropic.Cmp q15 q16 (hnatCast q3.T) q17) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                          have q20 := fun (q13 : (Tropic.Good q15 false false (hnatCast q3.T ^ 4) :)) => have q19 := (@Iff.mp (Tropic.Good q15 false false (hnatCast q3.T ^ 4) :) (Tropic.Good q15 false false (hnatCast q3.T))
                            (@Tropic.Step.pow_zero_link q15 _ _ 3 rfl) q13 :); (Tropic.Step.cmp_z _ _ _ _ q18 q19 :)
                          let q21 := Scale.v q3.h
                          let q22 := Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q16 q4) (Scale.v q3.r)) q21
                          let q23 : (Hy ℝ) := hnatCast q3.n
                          let q24 := Tropic.Op.inv q15 q23
                          let q25 := q12 - x'
                          let q26 := HPrime.log q5
                          let q27 := q26 / q23
                          let q28 := hintCast q10 * q26
                          let q29 := q28 / q23
                          let q30 := max q9 0
                          let q31 := q30 + q27
                          let q32 := Tropic.Op.sub q15 q29 q31
                          let q33 := Scale.v q3.G
                          have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q35 := Tropic.Op.inv q15 2
                          let q36 : (Hy ℝ) := hintCast q7
                          let q37 := q36 * q26
                          let q38 := q37 / q23
                          let q39 := Tropic.Op.sub q15 q30 q9
                          let q40 := Tropic.Op.sub q15 q6 q38
                          let q41 := Tropic.Step.zero q15
                          let q42 := Tropic.Op.sub q15 q30 q41
                          let q43 := max q6 0
                          let q44 := Tropic.Op.sub q15 q43 q6
                          let q45 := q43 + q27
                          let q46 := Tropic.Op.sub q15 q43 q41
                          let q47 : (Tropic.Basis q15) := { base := 35, env := Tropic.fork q15 17 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => hnatCast q3.T ^ 4) fun h => q23) (Tropic.fork q15 2
                                                              (fun h => q17) fun h => q24)) (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q25) fun h => q26) (Tropic.fork q15 6 (fun h => q27) (Tropic.fork q15 7 (fun h => hnatCast q3.T)
                                                              fun h => q32)))) (Tropic.fork q15 12 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => q3.bar) fun h => q21) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q21) fun h => q33))
                                                              (Tropic.fork q15 14 (Tropic.fork q15 13 (fun h => 1 / 2) fun h => q35) (Tropic.fork q15 15 (fun h => Tropic.Op.sub q15 (1 / 2) q26) (Tropic.fork q15 16 (fun h => q8 - q11)
                                                              fun h => q29))))) (Tropic.fork q15 26 (Tropic.fork q15 21 (Tropic.fork q15 19 (Tropic.fork q15 18 (fun h => q38) fun h => x) (Tropic.fork q15 20 (fun h => q12) fun h => x'))
                            (Tropic.fork q15 23 (Tropic.fork q15 22 (fun h => q9) fun h => q39) (Tropic.fork q15 24 (fun h => q30) (Tropic.fork q15 25 (fun h => q31) fun h => q6)))) (Tropic.fork q15 30 (Tropic.fork q15 28
                            (Tropic.fork q15 27 (fun h => q40) fun h => q42) (Tropic.fork q15 29 (fun h => q41) fun h => q44)) (Tropic.fork q15 32 (Tropic.fork q15 31 (fun h => q43) fun h => q45) (Tropic.fork q15 33 (fun h =>
                            Tropic.Op.sub q15 q38 q45) (Tropic.fork q15 34 (fun h => q46) fun h => Tropic.Op.sub q15 q9 q29))))) }
                          have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl)
                          have q49 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q48) 4
                          have q50 := @Iff.mp _ (¬Tropic.Cmp q15 q16 q23 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                          have q51 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 3 q24 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q50)
                          have q52 := Tropic.Mag.ofUnit _ _ q22 _ (Tropic.Mag.negUnit _ _ _ q51)
                          let q55 := Tropic.Step.two q15
                          have q56 := @Iff.mp _ (¬Tropic.Cmp q15 q55 q33 q17) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                          have q57 := Tropic.Step.cmp_link q15 q16 q33 q17 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q56)
                          have q58 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 q22 _ _ (@Tropic.Mag.leftMark q15 q22 _ q21 (@Tropic.Mag.rootMark q15 q22)))
                          have q61 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q15 q17 2) (Tropic.Op.oneRow q15)
                          have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q15 q47 13 (1 / 2) 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 14 q35 35 rfl rfl) _ _ q61
                          have q63 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.radd q15 q47 _ _ (@Tropic.spot_intro q15 q47 15 _ 35 rfl rfl) q26 _ (Tropic.spot_intro q15 q47 5 q26 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 13
                            (1 / 2) 35 rfl rfl) (@Tropic.Op.subRow q15 _ q26))
                          have q65 := Tropic.spot_intro q15 q47 15 (Tropic.Op.sub q15 (1 / 2) q26) 35 rfl rfl
                          have q66 := @Iff.mp _ (Tropic.Good q15 true true (Tropic.Op.sub q15 (1 / 2) q26)) (Tropic.Op.leSub q15 (1 / 2) q26) (@And.left _ _ (@HPrime.log_bounds q5))
                          have q69 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q15 2)
                          have q71 := fun (q60 : ¬Tropic.Promo q15 true q35 q26) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q47 5 q26 35 rfl rfl) q60 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 5))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Lin.ofGood _ _ _ q35 _ _ _ q65 q66) :); have q68 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q35 _ q63) _ q67 :); (Tropic.Lin.finish q15 q47 true q35 true (Tropic.Pack.spot (Nat.pow 35 14)) (Tropic.spot_intro q15 q47 14 q35 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 14)) 1)))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 15)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 35 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))))) q68 0
                                                                                (@Tropic.checked q15 q47 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q69) :)
                          have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
                          have q75 := fun (q73 : Tropic.Good q15 false false q35) => Tropic.Op.scalePos _ _ _ _ q69 (Tropic.Step.of_zero _ _ true q73)
                          have q78 := fun (q76 : Tropic.Good q15 false false q24) => Tropic.Step.cmp_z _ _ _ _ q50 (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q23 q24 rfl _ _) q76)
                          have q79 := Tropic.Step.prod_nz q15 q26 q24 q27 (Tropic.Op.divRow q15 q26 q23) (Tropic.Step.cmp_link _ q55 _ _ q72 q75) q78
                          have q80 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q47 5 q26 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 3 q24 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) (Tropic.Op.divRow q15 q26 q23) q79
                          have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 5 q26 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q55 _ _ q72 q75) q58
                          have q84 := Tropic.Mag.ofUnit _ _ q22 _ (@Tropic.Mag.negUnit q15 q47 _ (@Tropic.Mag.ofPow q15 q47 _ _ (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) 4 rfl
                            (@Tropic.Step.cmp_z q15 q16 _ q17 q18)))
                          have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 20 q12 35 rfl rfl) (Tropic.Op.subRow q15 q12 x')
                          have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 x _ (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 16 _ 35 rfl rfl) q12 _
                            (@Tropic.spot_intro q15 q47 20 q12 35 rfl rfl) rfl)) _ q86
                          have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q47 _ _ (@Tropic.spot_intro q15 q47 16 _ 35 rfl rfl) q29 _ (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) q38 _
                            (@Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (@Tropic.Op.subRow q15 q38 q29)) _ q87
                          have q89 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 22 q9 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) (Tropic.Op.subRow q15 q30 q9)
                          have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 q9 _ (@Tropic.spot_intro q15 q47 22 q9 35 rfl rfl) x' _ (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) x _
                            (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) (@Tropic.Op.subRow q15 x x'))) _ q89
                          have q91 := Tropic.Lin.rzPlus _ _ _ q90 _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q30 _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) q27 _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q31 _
                            (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q47 q32 _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q31 _ (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) q29 _
                            (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) (@Tropic.Op.subRow q15 q29 q31)))
                          have q92 := Tropic.Lin.ofZero _ _ false q25 _ (Tropic.Lin.rzPlus _ _ _ q88 _ q91)
                          have q97 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q47 34 q46 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 31 q43 35 rfl rfl) (Tropic.Op.subRow q15 q43 q41)
                          have q98 := Tropic.Lin.rzPlus _ _ _ q97 _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q43 _ (Tropic.spot_intro q15 q47 31 q43 35 rfl rfl) q27 _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q45 _
                            (@Tropic.spot_intro q15 q47 32 q45 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q47 _ _ (@Tropic.spot_intro q15 q47 33 _ 35 rfl rfl) q45 _ (@Tropic.spot_intro q15 q47 32 q45 35 rfl rfl) q38 _
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (@Tropic.Op.subRow q15 q38 q45)))
                          have q99 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q41)
                          have q100 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q99
                          have q101 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q38 _ q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q100
                          have q104 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q38 _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q6 _
                            (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) (@Tropic.Op.subRow q15 q6 q38)) _ (@Tropic.Lin.radd q15 q47 q44 _ (@Tropic.spot_intro q15 q47 30 q44 35 rfl rfl) q6 _
                            (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) q43 _ (Tropic.spot_intro q15 q47 31 q43 35 rfl rfl) (@Tropic.Op.subRow q15 q43 q6))) _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q43 _
                            (Tropic.spot_intro q15 q47 31 q43 35 rfl rfl) q27 _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q45 _ (@Tropic.spot_intro q15 q47 32 q45 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q47 _ _
                            (@Tropic.spot_intro q15 q47 33 _ 35 rfl rfl) q45 _ (@Tropic.spot_intro q15 q47 32 q45 35 rfl rfl) q38 _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (@Tropic.Op.subRow q15 q38 q45)))
                          have q108 := Tropic.Mag.plus _ _ _ _ q84 _ (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _
                            (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4)
                          have q110 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 q6 _ (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) x _ (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) x' _
                            (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) (@Tropic.Op.subRow q15 x' x))) _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q38 _
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q6 _ (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) (@Tropic.Op.subRow q15 q6 q38)))
                          have q111 := Tropic.Lin.rzPlus _ _ _ q89 _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 q42 _ (@Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) q41 _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q30 _
                            (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) (@Tropic.Op.subRow q15 q30 q41)))
                          have q112 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 q9 _ (Tropic.spot_intro q15 q47 22 q9 35 rfl rfl) x' _ (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) x _
                            (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) (@Tropic.Op.subRow q15 x x'))) _ q111
                          have q113 := Tropic.Lin.ofZero _ _ true q38 _ (Tropic.Lin.rzPlus _ _ _ q110 _ q112)
                          have q114 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q41)
                          have q115 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q114
                          have q116 := Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.spot (Nat.pow 35 29)) q115
                          have q121 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 q47 _ _ (@Tropic.spot_intro q15 q47 16 _ 35 rfl rfl) q29 _ (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) q38 _
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (@Tropic.Op.subRow q15 q38 q29)) _ (@Tropic.Lin.rzNeg q15 q47 _ (@Tropic.Lin.radd q15 q47 x _ (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) _ _
                            (@Tropic.spot_intro q15 q47 16 _ 35 rfl rfl) q12 _ (Tropic.spot_intro q15 q47 20 q12 35 rfl rfl) rfl))
                          have q122 := Tropic.Lin.rzPlus _ _ _ q121 _ (@Tropic.Lin.rzPlus q15 q47 _ q86 _ (@Tropic.Lin.radd q15 q47 q6 _ (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) x _ (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) x' _
                            (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) (@Tropic.Op.subRow q15 x' x)))
                          have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q38 _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q6 _
                            (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) (@Tropic.Op.subRow q15 q6 q38)) _ (@Tropic.Lin.radd q15 q47 q42 _ (@Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) q41 _
                            (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q30 _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) (@Tropic.Op.subRow q15 q30 q41))) _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q30 _
                            (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) q27 _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q31 _ (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q47 q32 _
                            (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q31 _ (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) q29 _ (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) (@Tropic.Op.subRow q15 q29 q31)))
                          have q124 := Tropic.Lin.ofZero _ _ false q25 _ (Tropic.Lin.rzPlus _ _ _ q122 _ q123)
                          have q125 := Tropic.Lin.ofGood _ _ false q25 true _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) rfl
                          have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 _ _ (@Tropic.spot_intro q15 q47 35 _ 35 rfl rfl) q29 _ (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) q9 _
                            (Tropic.spot_intro q15 q47 22 q9 35 rfl rfl) (@Tropic.Op.subRow q15 q9 q29)) _ q89) _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q30 _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) q27 _
                            (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q31 _ (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q47 q32 _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q31 _
                            (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) q29 _ (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) (@Tropic.Op.subRow q15 q29 q31)))
                          have q139 := @Iff.mp _ (¬Tropic.Cmp q15 q4 q3.bar q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                          have q140 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 9 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (@Tropic.Step.cmp_z q15 q4 _ q17 q139)
                            (@Tropic.Mag.rightMark q15 q22 _ _ (@Tropic.Mag.leftMark q15 q22 _ q21 (@Tropic.Mag.rootMark q15 q22)))
                          have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 9 _ 35 rfl rfl) q139 q57 _ q140 (@Tropic.checked q15 q47 _ 35 rfl rfl)
                          have q142 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q47 11 _ 35 rfl rfl) (@Tropic.Mag.rightMark q15 q22 _ q21 (@Tropic.Mag.rootMark q15 q22))
                          have q143 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v q3.r) q21 q17) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                          have q144 := Tropic.Mag.weak _ _ _ q55 _ _ (Tropic.spot_intro q15 q47 10 q21 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 11 _ 35 rfl rfl) (Tropic.Step.cost_lb q15 q21) (Tropic.Step.cmp_z _ _ _ _ q143)
                            (Tropic.Mag.twoMark q15 q22)
                          have q145 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q22 _ q48) _ (Tropic.Mag.plus _ _ _ _ q142 _ q144)
                          have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 10 q21 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                            (@Settings.on_h q3))) q57 _ q145 (@Tropic.checked q15 q47 _ 35 rfl rfl)
                          have q148 := @Iff.mp _ (¬Tropic.Cmp q15 q21 q33 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G q3)))
                          have q149 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 q22 _ _ (@Tropic.Mag.leftMark q15 q22 _ q21 (@Tropic.Mag.rootMark q15 q22)))
                          have q150 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 12 q33 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3)))
                            (Tropic.Step.cmp_z _ _ _ _ q56) q149
                          have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 12 q33 35 rfl rfl) q148 q57 _ q150 (@Tropic.checked q15 q47 _ 35 rfl rfl)
                          have q155 := @Iff.mp (q8 ≤ q45) (Tropic.Good q15 true true (Tropic.Op.sub q15 q38 q45)) (Tropic.Op.leSub q15 q38 q45) (@And.right _ _ (@And.right _ _ (@fare_step_trigger q2 q5 q6)))
                          have q156 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (@Tropic.spot_intro q15 q47 33 _ 35 rfl rfl) q155
                          have q161 := @Iff.mp (q6 ≤ q8) (Tropic.Good q15 true true q40) (Tropic.Op.leSub q15 q6 q38) (@And.left _ _ (@And.right _ _ (@fare_step_trigger q2 q5 q6)))
                          have q175 := fun (q173 : ¬Tropic.Good q15 true false q26) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.sign_cover _ _ q173)
                          have q176 := Tropic.Step.prod_sign q15 q36 q26 q37 rfl false false (@And.left _ _ (@fare_step_trigger q2 q5 q6)) (Classical.byContradiction q175)
                          have q179 := fun (q177 : ¬Tropic.Good q15 true false q24) => @Iff.mp (q23 > 0) (¬Tropic.Good q15 true true q23) (Tropic.Op.ltNot q15 q41 q23) (@And.left _ _ (@Settings.on_n q3)) (@Iff.mp _ _
                            (@Tropic.Step.inv_good q15 q23 q24 rfl _ _) (@Tropic.Step.sign_cover q15 q24 q177))
                          have q180 := Tropic.Step.prod_sign q15 q37 q24 q38 (Tropic.Op.divRow q15 q37 q23) false false q176 (Classical.byContradiction q179)
                          have q205 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q47 22 q9 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 19 x 35 rfl rfl) (Tropic.Op.subRow q15 x x')
                          have q206 := Tropic.Lin.rzPlus _ _ _ q205 _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.rzNeg q15 q47 _ q89) _ (@Tropic.Lin.radd q15 q47 q42 _ (@Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) q41 _
                            (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q30 _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) (@Tropic.Op.subRow q15 q30 q41)))
                          have q207 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q6 _ (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) x _ (@Tropic.spot_intro q15 q47 19 x 35 rfl rfl) x' _
                            (Tropic.spot_intro q15 q47 21 x' 35 rfl rfl) (@Tropic.Op.subRow q15 x' x)) _ (@Tropic.Lin.radd q15 q47 q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q38 _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q6 _
                            (@Tropic.spot_intro q15 q47 26 q6 35 rfl rfl) (@Tropic.Op.subRow q15 q6 q38))) _ q206
                          have q208 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q99
                          have q209 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q207) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q208
                          have q233 := Tropic.Lin.ofGood _ _ true q40 false _ _ (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) (Tropic.Op.maxX q15 q9 q41)
                          have q258 := @Iff.mp (q9 ≤ q11) (Tropic.Good q15 true true (Tropic.Op.sub q15 q9 q29)) (Tropic.Op.leSub q15 q9 q29) (@And.left _ _ (@And.right _ _ (@fare_step_trigger q2 q5 q9)))
                          have q259 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (@Tropic.spot_intro q15 q47 35 _ 35 rfl rfl) q258
                          have q264 := @Iff.mp (q11 ≤ q31) (Tropic.Good q15 true true q32) (Tropic.Op.leSub q15 q29 q31) (@And.right _ _ (@And.right _ _ (@fare_step_trigger q2 q5 q9)))
                          have q283 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) (Tropic.Op.subRow q15 q30 q41)
                          have q284 := Tropic.Lin.rzPlus _ _ _ q283 _ (@Tropic.Lin.rzPlus q15 q47 _ (@Tropic.Lin.radd q15 q47 q30 _ (Tropic.spot_intro q15 q47 24 q30 35 rfl rfl) q27 _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q31 _
                            (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) rfl) _ (@Tropic.Lin.radd q15 q47 q32 _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q31 _ (@Tropic.spot_intro q15 q47 25 q31 35 rfl rfl) q29 _
                            (@Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) (@Tropic.Op.subRow q15 q29 q31)))
                          have q285 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q15 q47 29 q41 35 rfl rfl) q99
                          have q286 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q284) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q285
                          have q287 := Tropic.Step.prod_sign q15 (hintCast q10) q26 q28 rfl false false (@And.left _ _ (@fare_step_trigger q2 q5 q9)) (Classical.byContradiction q175)
                          have q288 := Tropic.Step.prod_sign q15 q28 q24 q29 (Tropic.Op.divRow q15 q28 q23) false false q287 (Classical.byContradiction q179)
                          have q289 := Tropic.Lin.ofGood _ _ _ q32 false _ _ (Tropic.spot_intro q15 q47 17 q29 35 rfl rfl) q288
                          have q311 := Tropic.Lin.ofGood _ _ true q38 false _ _ (Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) (Tropic.Op.maxY q15 q9 q41)
                          have q374 := Tropic.spot_intro q15 q47 0 ((hnatCast q3.T ^ 4 : (NSA.Obj.El (fixed ℝ))) :) 35 rfl rfl
                          have q375 := Tropic.checked q15 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 2)) 4) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 5)) (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 5)))) (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 7)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 0)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 35 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 4))))
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))))) 35 rfl rfl
                          have q379 := fun (q1 : ¬AlmostEq q4 q12 x') => have q54 := (fun (q53 : ¬Tropic.Cmp q15 q4 q17 q25) => q1 (@Iff.mpr _ _ (@Iff.refl _) q53) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) (Classical.byContradiction q54) q57 q58 :); have q81 := (Tropic.Mag.plus _ _ _ _ q59 _
                            (Tropic.Mag.ofUnit _ _ q22 _ q80) :); have q82 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q52) _ q81 :); have q94 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q57 :);
                            have q201 := (fun (q194 : Tropic.Cmp q15 q55 q25 q27) => have q195 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q194 q94
                            (Tropic.Mag.twoMark q15 q22) :); have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _
                            (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _ q195 :); have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q196 :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q197) (@Tropic.checked q15 q47 _ 35 rfl rfl) :);
                            have q199 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q198 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q151) :) :); have q202 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                            (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q201 :); have q268 := (fun (q126 : Tropic.Cmp q15 q55 q25 q40) => have q153 := (fun (q135 : Tropic.Cmp q15 q55 q40 q27) => have q136 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _
                            (@Tropic.Mag.plus q15 q47 q22 _ (@Tropic.Mag.weak q15 q47 q22 q55 q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q27 _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q135
                            (@Tropic.Step.cmp_link q15 q55 q25 q40 q126 q94) (Tropic.Mag.twoMark q15 q22)) _ (@Tropic.Mag.weak q15 q47 q22 q55 q25 _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) q40 _
                            (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q126 q94 (Tropic.Mag.twoMark q15 q22))) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q136 :);
                            have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q137)
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q138 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q147 q151) :) :);
                            have q154 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q153 :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q154
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q156 :); have q163 := (fun (q160 : Tropic.Good q15 true false q40) => Tropic.Step.cmp_link _ _ _ _ q126 q94 (Tropic.Step.sign_zero _ _ q160 q161) :);
                            have q165 := (fun (q134 : Tropic.Good q15 false false q44) => have q158 := (Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q15 q47 30 q44 35 rfl rfl) (Tropic.Step.of_zero _ _ true q134) :);
                            have q159 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q104) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30))) q158 :); (Tropic.Lin.finish q15 q47 true q40 false (Tropic.Pack.spot
                            (Nat.pow 35 27)) (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27))
                            (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 26)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))))
                            (Tropic.Lin.plus _ _ _ _ _ q159 _ q157) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q163 :) :); have q191 := (fun (q130 : Tropic.Cmp q15 q55 q25 q38) => have q131 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q130 q94 (Tropic.Mag.twoMark q15 q22) :); have q167 := (fun (q133 : Tropic.Cmp q15 q55 q38 q46) =>
                            Tropic.Step.cmp_link _ _ _ _ q133 (Tropic.Step.cmp_link _ _ _ _ q130 q94) (Tropic.Op.maxComp q15 q6 q41 q165) :); have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                            (Tropic.spot_intro q15 q47 34 q46 35 rfl rfl) q167 :); have q182 := (fun (q172 : Tropic.Good q15 true true q38) => Tropic.Step.cmp_link _ _ _ _ q130 q94 (Tropic.Step.sign_zero _ _ q180 q172) :); have q184 := (fun
                            (q132 : ¬Tropic.Cmp q15 q55 q38 q27) => have q169 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q132 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 6))) q169 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) (@Tropic.Lin.ofGood q15 q47 _ q38 _ _ _ (@Tropic.spot_intro q15 q47 33 _ 35 rfl rfl) q155) :);
                            have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))) q168 _ q170 :); (Tropic.Lin.finish q15 q47 true q38 true (Tropic.Pack.spot (Nat.pow 35 18))
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 29)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q171) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q182 :) :); have q185 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) (Classical.byContradiction q184) (Tropic.Step.cmp_link _ _ _ _ q130 q94) (Tropic.Mag.twoMark q15 q22) :);
                            have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _
                            (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _ (Tropic.Mag.plus _ _ _ _ q131 _ q185) :); have q187 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q186 :);
                            have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q187)
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) :); have q189 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q189 q151) :) :);
                            have q192 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q191 :); have q193 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot (Nat.pow 35 18)) q192 :);
                            have q231 := (fun (q210 : Tropic.Cmp q15 q55 q40 q38) => have q213 := (Tropic.Step.cmp_link _ _ _ _ q210 (Tropic.Step.cmp_link _ _ _ _ q126 q94) :); have q215 := (fun (q212 : Tropic.Cmp q15 q55 q38 q46) =>
                            Tropic.Step.cmp_link _ _ _ _ q212 q213 (Tropic.Op.maxComp q15 q6 q41 q165) :); have q216 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 34 q46 35 rfl rfl) q215 :); have q222 := (fun
                            (q220 : Tropic.Good q15 true true q38) => Tropic.Step.cmp_link _ _ _ _ q210 (Tropic.Step.cmp_link _ _ _ _ q126 q94) (Tropic.Step.sign_zero _ _ q180 q220) :); have q224 := (fun
                            (q211 : ¬Tropic.Cmp q15 q55 q38 q27) => have q217 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q211 :); have q218 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 6))) q217 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) (@Tropic.Lin.ofGood q15 q47 _ q38 _ _ _ (@Tropic.spot_intro q15 q47 33 _ 35 rfl rfl) q155) :);
                            have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))) q216 _ q218 :); (Tropic.Lin.finish q15 q47 true q38 true (Tropic.Pack.spot (Nat.pow 35 18))
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 29)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q219) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q222 :) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) (Classical.byContradiction q224) q213 (Tropic.Mag.twoMark q15 q22) :); have q226 := (Tropic.Mag.plus _ _ _ _ q225 _
                            (@Tropic.Mag.plus q15 q47 q22 _ (@Tropic.Mag.weak q15 q47 q22 q55 q25 _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q126 q94 (Tropic.Mag.twoMark q15 q22)) _
                            (@Tropic.Mag.weak q15 q47 q22 q55 q40 _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q38 _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q210 (Tropic.Step.cmp_link _ _ _ _ q126 q94)
                            (Tropic.Mag.twoMark q15 q22))) :); have q227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q47 q22 _ (Tropic.Mag.plus _ _ _ _ q49 _ q52) _ (@Tropic.Mag.plus q15 q47 q22 _ q59 _ (@Tropic.Mag.plus q15 q47 q22 _
                            (Tropic.Mag.ofUnit _ _ q22 _ q80) _ q83))) _ (Tropic.Mag.plus _ _ _ _ q108 _ q226) :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _
                            (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ q227 (@Tropic.checked q15 q47 _ 35 rfl rfl) :); have q229 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q228 q141) q146 :);
                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q229 q151) :) :); have q232 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q231 :); have q238 := (fun
                            (q204 : ¬Tropic.Cmp q15 q55 q40 q42) => have q234 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) q204 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                            (Nat.pow 35 23)) q233 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28))) q234 :); have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) q232 _ q235 :);
                            (Tropic.Lin.finish q15 q47 true q40 false (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22))
                            (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23))
                            (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot (Nat.pow 35 29)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28)))))) (Tropic.Lin.plus _ _ _ _ _ q209 _ q236) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q163 :) :); have q240 := (fun
                            (q203 : ¬Tropic.Good q15 false false q39) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q238) (Tropic.Step.cmp_link _ _ _ _ q126 q94) (Tropic.Op.maxComp q15 q9 q41 q203) :);
                            have q241 := (Tropic.Lin.ofGood _ _ false q25 true _ _ (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) (Classical.byContradiction q240) :); have q246 := (fun (q129 : ¬Tropic.Cmp q15 q55 q25 q32) =>
                            have q242 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q129 :); have q243 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q241
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q242 :); have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q202 _ q243 :); (Tropic.Lin.finish q15 q47 false q25 false
                            (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot
                            (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22))
                            (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 22)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))))
                            (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 8)))))) (Tropic.Lin.plus _ _ _ _ _ q193 _ q244) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q94 :) :); have q247 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) (Classical.byContradiction q246) q94 (Tropic.Mag.twoMark q15 q22) :); have q248 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q246) q94 :); have q255 := (fun (q128 : Tropic.Cmp q15 q55 q32 q27) => have q249 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) _ _
                            (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q128 q248 (Tropic.Mag.twoMark q15 q22) :); have q250 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _
                            (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _ (Tropic.Mag.plus _ _ _ _ q247 _ q249) :); have q251 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q250 :); have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _
                            (Tropic.Mag.plus _ _ _ _ q82 _ q251) (@Tropic.checked q15 q47 _ 35 rfl rfl) :); have q253 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q252 q141) q146 :); (Tropic.Mag.finish _ _
                            (Tropic.Mag.joinOut _ _ _ _ q253 q151) :) :); have q256 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q255 :); have q257 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q32 _ q127) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q256 :); have q260 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q240) :);
                            have q261 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))) q259
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q261 :); have q266 := (fun (q263 : Tropic.Good q15 true false q32) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q246) q94
                            (Tropic.Step.sign_zero _ _ q263 q264) :); (Tropic.Lin.finish q15 q47 true q32 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35)) (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8))
                            (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))))) (Tropic.Lin.plus _ _ _ _ _ q257 _ q262) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q266 :) :);
                            have q269 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q268 :); have q270 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) q125
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27))) q269 :); have q307 := (fun (q119 : ¬Tropic.Good q15 false false q39) => have q273 := (fun (q271 : Tropic.Cmp q15 q55 q25 q42) =>
                            Tropic.Step.cmp_link _ _ _ _ q271 q94 (Tropic.Op.maxComp q15 q9 q41 q119) :); have q274 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) q273 :); have q280 := (fun
                            (q120 : ¬Tropic.Cmp q15 q55 q25 q32) => have q275 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q120 :); have q276 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 28))) q274 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q275 :); have q277 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q202 _ q276 :);
                            have q278 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q124 _ q270) _ q277 :); (Tropic.Lin.finish q15 q47 false q25 false (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot (Nat.pow 35 17)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 35 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26)))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot
                            (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 27)))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8)))))) q278 0
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) q94 :) :); have q281 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl)
                            (Classical.byContradiction q280) q94 (Tropic.Mag.twoMark q15 q22) :); have q291 := (Tropic.Step.of_zero _ q42 true (Tropic.Op.maxComp q15 q9 q41 q119) :); have q292 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _
                            (Tropic.spot_intro q15 q47 28 q42 35 rfl rfl) q291 :); have q297 := (fun (q295 : Tropic.Good q15 true false q32) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q280) q94
                            (Tropic.Step.sign_zero _ _ q295 q264) :); have q299 := (fun (q282 : ¬Tropic.Cmp q15 q55 q32 q27) => have q290 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q282 :);
                            have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q290 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28))) q292 :); have q294 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.spot (Nat.pow 35 17)) q289 _ q293 :); (Tropic.Lin.finish q15 q47 true q32 false (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25)))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 28)))))) (Tropic.Lin.plus _ _ _ _ _ q286 _ q294) 0
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) q297 :) :); have q300 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q280) q94 :); have q301 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) (Classical.byContradiction q299) q300 (Tropic.Mag.twoMark q15 q22) :); have q302 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _
                            (Tropic.Mag.plus _ _ _ _ q281 _ q301) :); have q303 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q302 :); have q304 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q303) (@Tropic.checked q15 q47 _ 35 rfl rfl) :);
                            have q305 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q304 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q305 q151) :) :); have q349 := (fun
                            (q93 : Tropic.Cmp q15 q55 q25 q38) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q93 q94
                            (Tropic.Mag.twoMark q15 q22) :); have q309 := (fun (q118 : Tropic.Cmp q15 q55 q38 q39) => Tropic.Step.cmp_link _ _ _ _ q118 (Tropic.Step.cmp_link _ _ _ _ q93 q94) (Classical.byContradiction q307) :);
                            have q310 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) q309 :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q310
                            (Tropic.Pack.spot (Nat.pow 35 28)) q311 :); have q316 := (fun (q314 : Tropic.Good q15 true true q38) => Tropic.Step.cmp_link _ _ _ _ q93 q94 (Tropic.Step.sign_zero _ _ q180 q314) :); have q318 := (fun
                            (q109 : ¬Tropic.Cmp q15 q55 q38 q40) => have q117 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) q109 :); have q313 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                            (Nat.pow 35 27)) q117 _ q312 :); (Tropic.Lin.finish q15 q47 true q38 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 26)) (Tropic.Pack.spot (Nat.pow 35 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21)))))
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26)))))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))) (Tropic.Pack.swap (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 28)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24)))))))) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.spot (Nat.pow 35 28))))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q313) 0
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) q316 :) :); have q319 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl)
                            (Classical.byContradiction q318) (Tropic.Step.cmp_link _ _ _ _ q93 q94) (Tropic.Mag.twoMark q15 q22) :); have q320 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318)
                            (Tropic.Step.cmp_link _ _ _ _ q93 q94) :); have q327 := (fun (q107 : Tropic.Cmp q15 q55 q40 q27) => have q321 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) _ _
                            (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q107 q320 (Tropic.Mag.twoMark q15 q22) :); have q322 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q319 _ q321) :); have q323 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.plus q15 q47 q22 _ (Tropic.Mag.plus _ _ _ _ q49 _ q52) _ (@Tropic.Mag.plus q15 q47 q22 _ q59 _ (@Tropic.Mag.plus q15 q47 q22 _ (Tropic.Mag.ofUnit _ _ q22 _ q80) _ q83))) _
                            (Tropic.Mag.plus _ _ _ _ q108 _ q322) :); have q324 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ q323
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) :); have q325 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q324 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q325 q151) :) :);
                            have q328 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q327 :); have q329 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q328
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))) q156 :); have q332 := (fun (q330 : Tropic.Good q15 true false q40) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q318)
                            (Tropic.Step.cmp_link _ _ _ _ q93 q94) (Tropic.Step.sign_zero _ _ q330 q161) :); have q334 := (fun (q103 : Tropic.Good q15 false false q44) => have q105 := (Tropic.Lin.ofGood _ _ _ q40 _ _ _
                            (Tropic.spot_intro q15 q47 30 q44 35 rfl rfl) (Tropic.Step.of_zero _ _ true q103) :); have q106 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q40 _ q104) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 35 30))) q105 :); (Tropic.Lin.finish q15 q47 true q40 false (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.spot_intro q15 q47 27 q40 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 27)) (Tropic.Pack.spot (Nat.pow 35 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 26)))) (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 30)) (Tropic.Pack.spot (Nat.pow 35 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33))
                            (Tropic.Pack.spot (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33))))) (Tropic.Lin.plus _ _ _ _ _ q106 _ q329) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q332 :) :); have q336 := (fun
                            (q102 : Tropic.Cmp q15 q55 q38 q46) => Tropic.Step.cmp_link _ _ _ _ q102 (Tropic.Step.cmp_link _ _ _ _ q93 q94) (Tropic.Op.maxComp q15 q6 q41 q334) :); have q337 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                            (Tropic.spot_intro q15 q47 34 q46 35 rfl rfl) q336 :); have q342 := (fun (q96 : ¬Tropic.Cmp q15 q55 q38 q27) => have q338 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                            (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q96 :); have q339 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q338 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))
                            (@Tropic.Lin.ofGood q15 q47 _ q38 _ _ _ (@Tropic.spot_intro q15 q47 33 _ 35 rfl rfl) q155) :); have q340 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34))) q337 _ q339 :);
                            (Tropic.Lin.finish q15 q47 true q38 true (Tropic.Pack.spot (Nat.pow 35 18)) (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 35 34)) (Tropic.Pack.spot (Nat.pow 35 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 32)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 33)) (Tropic.Pack.spot
                            (Nat.pow 35 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 34)))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 33)))))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q340) 0
                            (@Tropic.checked q15 q47 _ 35 rfl rfl) q316 :) :); have q343 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl)
                            (Classical.byContradiction q342) (Tropic.Step.cmp_link _ _ _ _ q93 q94) (Tropic.Mag.twoMark q15 q22) :); have q344 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q47 q22 _
                            (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _ (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _ (Tropic.Mag.plus _ _ _ _ q95 _ q343) :);
                            have q345 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q344 :); have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 q47 0 _ 35 rfl rfl) _ _
                            (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q345) (@Tropic.checked q15 q47 _ 35 rfl rfl) :); have q347 := (Tropic.Mag.joinOut _ _ _ _
                            (Tropic.Mag.joinOut _ _ _ _ q346 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q347 q151) :) :); have q350 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                            (Tropic.spot_intro q15 q47 18 q38 35 rfl rfl) q349 :); have q351 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot (Nat.pow 35 18)) q350 :); have q352 := (Tropic.Lin.ofGood _ _ false q25 true _ _
                            (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) (Classical.byContradiction q307) :); have q357 := (fun (q85 : ¬Tropic.Cmp q15 q55 q25 q32) => have q353 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                            (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) q85 :); have q354 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q352 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q353 :);
                            have q355 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q202 _ q354 :); (Tropic.Lin.finish q15 q47 false q25 false (Tropic.Pack.spot (Nat.pow 35 4))
                            (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 16)) (Tropic.Pack.spot
                            (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 19)) (Tropic.Pack.spot
                            (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 22)) (Tropic.Pack.spot (Nat.pow 35 21)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 22))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 25))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))))) (Tropic.Pack.spot (Nat.pow 35 18)))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))))))
                            (Tropic.Lin.plus _ _ _ _ _ q351 _ q355) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q94 :) :); have q358 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 4 q25 35 rfl rfl) _ _
                            (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) (Classical.byContradiction q357) q94 (Tropic.Mag.twoMark q15 q22) :); have q360 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q307) :);
                            have q361 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q15 q47 23 q39 35 rfl rfl) q360 :); have q362 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))) q259
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23))) q361 :); have q367 := (fun (q365 : Tropic.Good q15 true false q32) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q357) q94
                            (Tropic.Step.sign_zero _ _ q365 q264) :); have q369 := (fun (q359 : ¬Tropic.Cmp q15 q55 q32 q27) => have q363 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) q359 :);
                            have q364 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q127) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q363 :); (Tropic.Lin.finish q15 q47 true q32 false (Tropic.Pack.spot
                            (Nat.pow 35 8)) (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 35))
                            (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 23)) (Tropic.Pack.spot (Nat.pow 35 22)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 24)) (Tropic.Pack.spot (Nat.pow 35 6))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 35 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 23)))))
                            (Tropic.Lin.plus _ _ _ _ _ q364 _ q362) 0 (@Tropic.checked q15 q47 _ 35 rfl rfl) q367 :) :); have q370 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q357) q94 :);
                            have q371 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q47 8 q32 35 rfl rfl) _ _ (Tropic.spot_intro q15 q47 6 q27 35 rfl rfl) (Classical.byContradiction q369) q370 (Tropic.Mag.twoMark q15 q22) :);
                            have q372 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 q47 q22 _ (@Tropic.Mag.strong q15 q47 q22 q16 q17 _ (Tropic.spot_intro q15 q47 2 q17 35 rfl rfl) _ _
                            (@Tropic.spot_intro q15 q47 7 _ 35 rfl rfl) q18 q57) 4) _ (Tropic.Mag.plus _ _ _ _ q358 _ q371) :); have q373 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) _ q372 :);
                            have q376 := (Tropic.Mag.forceOut _ _ _ _ _ _ q374 _ _ (Tropic.spot_intro q15 q47 1 q23 35 rfl rfl) q50 q20 _ (Tropic.Mag.plus _ _ _ _ q82 _ q373) q375 :); have q377 := (Tropic.Mag.joinOut _ _ _ _
                            (Tropic.Mag.joinOut _ _ _ _ q376 q141) q146 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q377 q151) :)
                          exact Classical.byContradiction q379)
  have de : z.d.Mod (z.load e) := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toParams
                                      let q3 := Params.d q2
                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                      let q6 := Tropic.Step.two q5
                                      let q7 := q2.toSettings
                                      let q8 := Tropic.Step.one q5
                                      have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                      have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                      let q12 := Scale.v q3
                                      let q13 : (Hy ℝ) := hnatCast q7.n
                                      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q18 := Tropic.Op.inv q5 2
                                      let q19 := q7.q
                                      let q20 := HPrime.log q19
                                      have q21 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q5 q8 2) (Tropic.Op.oneRow q5)
                                      let q22 := hintCast e * q20
                                      let q23 := q22 / q13
                                      let q24 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8) fun h => hintCast e / q13) (Tropic.fork q5 2 (fun h =>
                                                                         hintCast e) fun h => Tropic.Op.inv q5 q13)) (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => q20) fun h => q22) (Tropic.fork q5 6 (fun h => q23) fun h =>
                                                                         x + fare q2 q19 e - x'))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => 1 / 2) fun h => q18) (Tropic.fork q5 10 (fun h => Tropic.Op.sub q5
                                        (1 / 2) q20) fun h => x)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => x + fare q2 q19 e) fun h => x') (Tropic.fork q5 14 (fun h => q12) fun h => Tropic.Step.cost q5 q12))) }
                                      have q25 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q5 q24 8 (1 / 2) 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 9 q18 19 rfl rfl) _ _ q21
                                      have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q5 q24 10 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 4 q20 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 8 (1 / 2) 19 rfl rfl) (Tropic.Op.subRow q5
                                        (1 / 2) q20)
                                      have q27 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
                                      have q29 := Tropic.spot_intro q5 q24 10 (Tropic.Op.sub q5 (1 / 2) q20) 19 rfl rfl
                                      have q30 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (1 / 2) q20)) (Tropic.Op.leSub q5 (1 / 2) q20) (@And.left _ _ (@HPrime.log_bounds q19))
                                      have q32 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q5 2)
                                      have q34 := fun (q16 : ¬Tropic.Promo q5 true q18 q20) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q24 4 q20 19 rfl rfl) q16 :); have q31 := (Tropic.Lin.plus _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q29 q30) :);
                                        (Tropic.Lin.finish q5 q24 true q18 true (Tropic.Pack.spot (Nat.pow 19 9)) (@Tropic.spot_intro q5 _ 9 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10))
                                           (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 19 10))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q31) 0 (@Tropic.checked q5 q24 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q32) :)
                                      have q35 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q34)
                                      have q38 := fun (q36 : Tropic.Good q5 false false q18) => Tropic.Op.scalePos _ _ _ _ q32 (Tropic.Step.of_zero _ _ true q36)
                                      have q40 := Tropic.spot_intro q5 q24 2 (hintCast e) 19 rfl rfl
                                      have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.sharp) q13 (hnatCast q7.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q7))
                                      have q48 := fun (q45 : Tropic.Good q5 false false (Tropic.Op.inv q5 q13)) => have q47 := (Iff.mp (@Tropic.Step.inv_good q5 q13 _ rfl _ _) q45 :); (Tropic.Step.cmp_z _ _ _ _ q46 q47 :)
                                      have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q24 _ (@Tropic.Lin.radd q5 q24 x _ (@Tropic.spot_intro q5 q24 11 x 19 rfl rfl) q23 _ (Tropic.spot_intro q5 q24 6 q23 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q24 12 _ 19 rfl rfl) rfl)) _ (@Tropic.Lin.radd q5 q24 _ _ (@Tropic.spot_intro q5 q24 7 _ 19 rfl rfl) x' _ (@Tropic.spot_intro q5 q24 13 x' 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q24 12 _ 19 rfl rfl) (@Tropic.Op.subRow q5 _ x'))
                                      have q58 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q5 q24 _ (@Tropic.Lin.rscale q5 q24 q18 _ (Tropic.spot_intro q5 q24 9 q18 19 rfl rfl) q8 _
                                        (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) 2 1 q32) _ (@Tropic.Lin.rzPlus q5 q24 _ (@Tropic.Lin.rzTimes q5 q24 _ q25 2) _ (@Tropic.Lin.rzTimes q5 q24 _ q26 2)))
                                      have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) (@Tropic.Lin.ofGood q5 q24 _ q8 _ _ _ q29 q30) 2
                                      have q64 := fun (q57 : ¬Tropic.Cmp q5 q6 q8 q20) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q24 4 q20 19 rfl rfl) q57 :); have q60 := (Tropic.Lin.times _ _ _ _
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q59 2 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ q58 _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q61) :);
                                        (Tropic.Lin.finish q5 q24 true q8 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 19 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 9)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 19 4))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) 2))) q62 0 (@Tropic.checked q5 q24 _ 19 rfl rfl) (Tropic.Step.pos_one q5) :)
                                      have q65 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q12 (Scale.v q7.u))
                                      have q66 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 4 q20 19 rfl rfl) (Classical.byContradiction q64) q10 q65
                                      have q70 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.u) q12 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                      have q71 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q24 14 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 15 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q12) (Tropic.Step.cmp_z _ _ _ _ q70) q65
                                      have q72 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q24 _ q12 _ (@Tropic.spot_intro q5 q24 15 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) _ q71
                                      have q73 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q24 _ _ (@Tropic.Mag.ofOne q5 q24 _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl))) _ q72
                                      have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 14 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q10 _ q73
                                        (@Tropic.checked q5 q24 _ 19 rfl rfl)
                                      have q94 := Tropic.spot_intro q5 q24 1 (hintCast e / q13) 19 rfl rfl
                                      have q95 := Tropic.checked q5 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))))
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))))) 19 rfl rfl
                                      have q97 := fun (q1 : ¬Scale.Mod q3 (load q2 e)) => have q15 := (fun (q11 : Tropic.Good q5 false false (hintCast e)) => Tropic.Step.cmp_z q5 q12 (hintCast e / q13) q8 q1 (@Tropic.Step.prod_left q5 _ _ _
                                        (@Tropic.Op.divRow q5 _ _) q11) :); have q39 := (Tropic.Step.prod_nz q5 (hintCast e) q20 q22 rfl q15 (Tropic.Step.cmp_link _ q6 _ _ q35 q38) :); have q41 := (Tropic.Mag.ofMul _ _ _ _ q40 _ _
                                        (Tropic.spot_intro q5 q24 4 q20 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 5 q22 19 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q22) q39 :); have q42 := (Tropic.Mag.ofUnit _ _ q12 _
                                        (Tropic.Mag.negUnit _ _ _ q41) :); have q43 := (Tropic.Mag.ofUnit _ _ q12 _ (@Tropic.Mag.ofMul q5 q24 _ _ q40 _ _ (@Tropic.spot_intro q5 q24 3 _ 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q24 1 _ 19 rfl rfl) (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1)) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _
                                        (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q8 19 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q43 _ q42) :); have q49 := (Tropic.Step.prod_nz _ q22 _ q23 (Tropic.Op.divRow q5 q22 q13) q39 q48 :);
                                        have q50 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q5 q24 5 q22 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 6 q23 19 rfl rfl)
                                        (Tropic.Op.divRow q5 q22 q13) q49 :); have q51 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q50) :); have q76 := (fun (q54 : Tropic.Cmp q5 q6 q23 x) =>
                                        have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q24 _ _ (@Tropic.Mag.ofMul q5 q24 _ _ q40 _ _ (@Tropic.spot_intro q5 q24 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 1 _ 19 rfl rfl)
                                        (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1))) _ (@Tropic.Mag.weak q5 q24 _ _ x _ (Tropic.spot_intro q5 q24 11 x 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) hx
                                        (@Tropic.Step.cmp_link q5 q6 q23 x q54 q49) (@Tropic.Mag.rightMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) :); have q56 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q24 _ _
                                        (@Tropic.Mag.ofOne q5 q24 _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl))) _ q55 :); have q67 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q24 _ q6 q23 _
                                        (Tropic.spot_intro q5 q24 6 q23 19 rfl rfl) x _ (Tropic.spot_intro q5 q24 11 x 19 rfl rfl) q54 q49 (@Tropic.Mag.twoMark q5 _)) _ q66 :); have q68 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.plus q5 q24 _ _ (@Tropic.Mag.ofUnit q5 q24 _ _ (Tropic.Mag.negUnit _ _ _ q41)) _ (@Tropic.Mag.ofUnit q5 q24 _ _ (Tropic.Mag.negUnit _ _ _ q50))) _ q67 :);
                                        have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 1 _ 19 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q56 _ q68)
                                        (@Tropic.checked q5 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q74) :) :); have q77 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q5 q24 11 x 19 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q23 _ q53) (Tropic.Pack.spot (Nat.pow 19 11)) q77 :); have q85 := (fun
                                        (q79 : Tropic.Cmp q5 q6 q23 x') => have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q24 _ _ (@Tropic.Mag.ofMul q5 q24 _ _ q40 _ _ (@Tropic.spot_intro q5 q24 3 _ 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q24 1 _ 19 rfl rfl) (@Tropic.Op.divRow q5 _ q13) (@Tropic.Step.cmp_z q5 q12 _ q8 q1))) _ (@Tropic.Mag.weak q5 q24 _ _ x' _ (Tropic.spot_intro q5 q24 13 x' 19 rfl rfl) q8 _
                                        (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) hx' (@Tropic.Step.cmp_link q5 q6 q23 x' q79 q49) (@Tropic.Mag.rightMark q5 _ q12 _ (@Tropic.Mag.rootMark q5 _))) :); have q81 := (Tropic.Mag.plus _ _ _ _
                                        (@Tropic.Mag.ofUnit q5 q24 _ _ (@Tropic.Mag.ofOne q5 q24 _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl))) _ q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.plus q5 q24 _ _
                                        (@Tropic.Mag.plus q5 q24 _ _ (@Tropic.Mag.ofUnit q5 q24 _ _ (Tropic.Mag.negUnit _ _ _ q41)) _ (@Tropic.Mag.ofUnit q5 q24 _ _ (Tropic.Mag.negUnit _ _ _ q50))) _ (@Tropic.Mag.plus q5 q24 _ _
                                        (@Tropic.Mag.weak q5 q24 _ q6 q23 _ (Tropic.spot_intro q5 q24 6 q23 19 rfl rfl) x' _ (Tropic.spot_intro q5 q24 13 x' 19 rfl rfl) q79 q49 q65) _ q66)) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q24 1 _ 19 rfl rfl) q1 q10 _ q82 (@Tropic.checked q5 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
                                        (Tropic.Mag.joinOut _ _ _ _ q83 q74) :) :); have q86 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q24 13 x' 19 rfl rfl) q85 :); have q90 := (fun (q52 : ¬Tropic.Cmp q5 q6 q23
                                        (x + fare q2 q19 e - x')) => have q87 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q5 q24 7 _ 19 rfl rfl) q52 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 19 13))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q87 :); (Tropic.Lin.finish q5 q24 false q23 true (Tropic.Pack.spot (Nat.pow 19 6))
                                        (Tropic.spot_intro q5 q24 6 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11))
                                        (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 13)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q88) 0 (@Tropic.checked q5 q24 _ 19 rfl rfl) q49 :) :); have q91 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q90) q49 :);
                                        have q92 := (Tropic.Mag.strong _ _ q12 _ _ _ (@Tropic.spot_intro q5 q24 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) he) q91 :);
                                        have q93 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q92) _ (@Tropic.Mag.plus q5 q24 q12 _ (@Tropic.Mag.weak q5 q24 q12 q6 q23 _ (Tropic.spot_intro q5 q24 6 q23 19 rfl rfl) _ _
                                        (@Tropic.spot_intro q5 q24 7 _ 19 rfl rfl) (Classical.byContradiction q90) q49 (@Tropic.Mag.twoMark q5 q12)) _ (@Tropic.Mag.weak q5 q24 q12 q6 q8 _ (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) q20 _
                                        (Tropic.spot_intro q5 q24 4 q20 19 rfl rfl) (Classical.byContradiction q64) q10 (@Tropic.Mag.twoMark q5 q12))) :); have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                        (Tropic.spot_intro q5 q24 0 q8 19 rfl rfl) _ _ q94 q1 q10 _ (Tropic.Mag.plus _ _ _ _ q44 _ q93) q95 :); (Tropic.Mag.finish _ _ q96 :)
                                      exact Classical.byContradiction q97)
  have g := h e (hm.twist _ de) (hn.twist _ de)
  have a := z.slot_twist hs z.q_mem hx hx' hm he
  have ey : y + z.fare z.q e =ₐ[z.u.v] y' := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toParams
                                                 let q3 := q2.toSettings
                                                 let q4 := Scale.v q3.u
                                                 let q5 := fare q2 q3.q e
                                                 let q6 := y + q5
                                                 have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                 let q10 := Tropic.Step.two q9
                                                 let q11 := q6 - y'
                                                 let q12 := Tropic.Step.one q9
                                                 have q13 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 2 q11 25 rfl rfl
                                                 have q14 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 6 y' 25 rfl rfl
                                                 have q15 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 5 q6 25 rfl rfl
                                                 have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q9 q6 y')
                                                 have q17 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 7 (x' - x) 25 rfl rfl
                                                 have q18 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 8 x 25 rfl rfl
                                                 have q19 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 9 x' 25 rfl rfl
                                                 have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 (Tropic.Op.subRow q9 x' x)
                                                 have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q20
                                                 have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 _ y _ (@Tropic.spot_intro q9 _ 3 y 25 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 25 rfl rfl) q6 _
                                                   (@Tropic.spot_intro q9 _ 5 q6 25 rfl rfl) rfl) _ q21
                                                 have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 10 _ 25 rfl rfl) y _ (@Tropic.spot_intro q9 _ 3 y 25 rfl rfl) y' _ q14
                                                   (@Tropic.Op.subRow q9 y' y))) _ (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 10 _ 25 rfl rfl) _ _ q17 (@Tropic.Op.subRow q9 _ _))
                                                 have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 _ _ (@Tropic.Lin.radd q9 _ x _ q18 _ _ (@Tropic.spot_intro q9 _ 4 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 12 _ 25 rfl rfl) rfl)) _
                                                   (@Tropic.Lin.radd q9 _ _ _ (@Tropic.spot_intro q9 _ 0 _ 25 rfl rfl) x' _ q19 _ _ (@Tropic.spot_intro q9 _ 12 _ 25 rfl rfl) (@Tropic.Op.subRow q9 _ x'))
                                                 have q25 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q24)
                                                 have q29 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (Settings.roof q3).h) (Scale.v q3.G) q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                 have q30 := Tropic.Step.cmp_link q9 (Scale.v q3.sharp) (Scale.v q3.G) q12 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q29)
                                                 have q32 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 11 (x' - x - (y' - y)) 25 rfl rfl
                                                 have q33 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 1 q12 25 rfl rfl
                                                 have q34 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q12 (x' - x - (y' - y))) (@Iff.refl _) eq
                                                 have q36 := Tropic.checked q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                    (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8 (Tropic.fork q9 6
                                                   (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h => x' - x - (y' - y)) fun h =>
                                                   x + q5))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 25 2)))))) 25 rfl rfl
                                                 have q39 := Tropic.spot_intro q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                       (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8
                                                   (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h =>
                                                   x' - x - (y' - y)) fun h => x + q5))) }) 0 (x + q5 - x') 25 rfl rfl
                                                 have q45 := @Iff.mp _ (¬Tropic.Cmp q9 q4 q12 (x + q5 - x')) (@Iff.refl _) he
                                                 have q47 := Tropic.checked q9 ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11))
                                                                                    (Tropic.fork q9 3 (fun h => y) (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8 (Tropic.fork q9 6
                                                   (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h => x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h => x' - x - (y' - y)) fun h =>
                                                   x + q5))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 25 2)))))) 25 rfl rfl
                                                 have q49 := fun (q1 : ¬AlmostEq q4 q6 y') => have q28 := (fun (q27 : ¬Tropic.Cmp q9 q4 q12 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q27) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
                                                   (Classical.byContradiction q28) q30 :); have q38 := (fun (q26 : Tropic.Cmp q9 q10 q11 (x' - x - (y' - y))) => have q35 := (Tropic.Mag.plus _ _ _ _
                                                   (@Tropic.Mag.weak q9 _ q4 q4 q12 _ q33 q11 _ q13 (Classical.byContradiction q28) q30 (@Tropic.Mag.rootMark q9 q4)) _ (@Tropic.Mag.weak q9 _ q4 q10 q11 _ q13 _ _ q32 q26 q31
                                                   (@Tropic.Mag.twoMark q9 q4)) :); have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q32 _ _ q33 q34 (Tropic.Step.cmp_link _ _ _ _ q26 q31) _ q35 q36 :); (Tropic.Mag.finish _ _ q37 :) :);
                                                   have q43 := (fun (q7 : ¬Tropic.Cmp q9 q10 q11 (x + q5 - x')) => have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
                                                   (Tropic.Lin.ofSmall _ _ false _ true _ _ q32 q38) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q39 q7) :);
                                                   have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q11 _ q25) _ q40 :); (Tropic.Lin.finish q9
                                                   ({ base := 25, env := Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => x + q5 - x') (Tropic.fork q9 1 (fun h => q12) fun h => q11)) (Tropic.fork q9 3 (fun h => y)
                                                        (Tropic.fork q9 4 (fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n) fun h => q6))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => y') (Tropic.fork q9 7 (fun h => x' - x) fun h =>
                                                   x)) (Tropic.fork q9 10 (Tropic.fork q9 9 (fun h => x') fun h => y' - y) (Tropic.fork q9 11 (fun h => x' - x - (y' - y)) fun h => x + q5))) }) false q11 true (Tropic.Pack.spot
                                                   (Nat.pow 25 2)) (@Tropic.spot_intro q9 _ 2 q11 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
                                                   (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
                                                   (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) q41 0 (@Tropic.checked q9 _ _ 25 rfl rfl) q31 :) :); have q44 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q43) q31 :);
                                                   have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q4 q4 q12 _ q33 q11 _ q13 (Classical.byContradiction q28) q30 (@Tropic.Mag.rootMark q9 q4)) _
                                                   (@Tropic.Mag.weak q9 _ q4 q10 q11 _ q13 _ _ q39 (Classical.byContradiction q43) q31 (@Tropic.Mag.twoMark q9 q4)) :);
                                                   have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ q33 q45 q44 _ q46 q47 :); (Tropic.Mag.finish _ _ q48 :)
                                                 exact Classical.byContradiction q49)
  have b := z.slot_twist_back ht z.q_mem hy (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := z.toParams
                                                 let q3 := q2.toSettings
                                                 let q4 := q3.u
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 have q7 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Settings.roof q3).h) (Scale.v q3.G) (Tropic.Step.one q6)) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                                                 have q8 := Tropic.Step.cmp_link q6 (Scale.v q3.sharp) (Scale.v q3.G) (Tropic.Step.one q6) (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q7)
                                                 let q10 := Tropic.Step.two q6
                                                 let q11 := fare q2 q3.q e
                                                 have q12 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 3 x 19 rfl rfl
                                                 have q13 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 4 (hintCast e * HPrime.log q3.q / hnatCast q3.n) 19 rfl rfl
                                                 have q14 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 5 (x + q11) 19 rfl rfl
                                                 have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (x + q11))
                                                 have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) x' _ (@Tropic.spot_intro q6 _ 7 x' 19 rfl rfl) _ _ q14 (@Tropic.Op.subRow q6 _ x'))
                                                 have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ y _ (@Tropic.spot_intro q6 _ 8 y 19 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro q6 _ 9 _ 19 rfl rfl) rfl)) _
                                                   (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 19 rfl rfl) y' _ (@Tropic.spot_intro q6 _ 1 y' 19 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 9 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ y'))
                                                 have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ q17
                                                 have q21 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 0 (Tropic.Step.one q6) 19 rfl rfl
                                                 have q22 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 1 y' 19 rfl rfl
                                                 have q23 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h => y + q11 - y')
                                                                                    (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => x + q11) fun h =>
                                                   x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                 have q30 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 8 y 19 rfl rfl
                                                 have q37 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 7 x' 19 rfl rfl
                                                 have q40 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 6 (x + q11 - x') 19 rfl rfl
                                                 have q45 := Tropic.spot_intro q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h =>
                                                                                       y + q11 - y') (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h =>
                                                   x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) 2 (y + q11 - y') 19 rfl rfl
                                                 have q51 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q4) (Tropic.Step.one q6) (y + q11 - y')) (@Iff.refl _) ey
                                                 have q54 := Tropic.checked q6 ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h => y + q11 - y')
                                                                                    (Tropic.fork q6 3 (fun h => x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => x + q11) fun h =>
                                                   x + q11 - x') (Tropic.fork q6 7 (fun h => x') (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                                                 have q56 := fun (q1 : ¬Scale.Mod q4 y') => have q25 := (fun (q19 : Tropic.Cmp q6 q10 y' x) => have q20 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ x _ q12 _ _
                                                   (@Tropic.spot_intro q6 _ 0 _ 19 rfl rfl) hx (@Tropic.Step.cmp_link q6 q10 y' x q19 (@Tropic.Step.cmp_z q6 _ y' _ q1)) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q10 y' _
                                                   (@Tropic.spot_intro q6 _ 1 y' 19 rfl rfl) x _ q12 q19 (@Tropic.Step.cmp_z q6 _ y' _ q1) (@Tropic.Mag.twoMark q6 _)) :);
                                                   have q24 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q1 q8 _ q20 q23 :); (Tropic.Mag.finish _ _ q24 :) :); have q29 := (fun (q26 : Tropic.Cmp q6 q10 y' y) =>
                                                   have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ y _ (@Tropic.spot_intro q6 _ 8 y 19 rfl rfl) _ _ q21 hy (@Tropic.Step.cmp_link q6 q10 y' y q26
                                                   (@Tropic.Step.cmp_z q6 _ y' _ q1)) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q10 y' _ q22 y _ (@Tropic.spot_intro q6 _ 8 y 19 rfl rfl) q26 (@Tropic.Step.cmp_z q6 _ y' _ q1)
                                                   (@Tropic.Mag.twoMark q6 _)) :); have q28 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q1 q8 _ q27 (@Tropic.checked q6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q28 :) :);
                                                   have q31 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q12 q25) (Tropic.Pack.spot (Nat.pow 19 8))
                                                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q30 q29) :); have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false y' _ q18) _ q31 :); have q36 := (fun
                                                   (q33 : Tropic.Cmp q6 q10 y' x') => have q34 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ _ _ x' _ (@Tropic.spot_intro q6 _ 7 x' 19 rfl rfl) _ _ q21 hx'
                                                   (@Tropic.Step.cmp_link q6 q10 y' x' q33 (@Tropic.Step.cmp_z q6 _ y' _ q1)) (@Tropic.Mag.rootMark q6 _)) _ (@Tropic.Mag.weak q6 _ _ q10 y' _ q22 x' _
                                                   (@Tropic.spot_intro q6 _ 7 x' 19 rfl rfl) q33 (@Tropic.Step.cmp_z q6 _ y' _ q1) (@Tropic.Mag.twoMark q6 _)) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q1 q8 _ q34
                                                   (@Tropic.checked q6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q35 :) :); have q41 := (Tropic.Step.cmp_z q6 (Scale.v q4) y' (Tropic.Step.one q6) q1 :); have q44 := (fun
                                                   (q38 : Tropic.Cmp q6 q10 y' (x + q11 - x')) => have q39 := (Tropic.Mag.strong _ _ (Scale.v q4) _ _ _ (@Tropic.spot_intro q6 _ 6 _ 19 rfl rfl) _ _ q21 (@Iff.mp _ _ (@Iff.refl _) he)
                                                   (@Tropic.Step.cmp_link q6 q10 y' _ q38 (@Tropic.Step.cmp_z q6 _ y' _ q1)) :); have q42 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q40 q38 q41 (Tropic.Mag.twoMark q6 (Scale.v q4)) :);
                                                   have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q1 q8 _ (Tropic.Mag.plus _ _ _ _ q39 _ q42) (@Tropic.checked q6 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :);
                                                   have q49 := (fun (q9 : ¬Tropic.Cmp q6 q10 y' (y + q11 - y')) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q40 q44)
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q45 q9) :); have q47 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7))
                                                   (Tropic.Lin.ofSmall _ _ false _ false _ _ q37 q36) _ q46 :); (Tropic.Lin.finish q6
                                                   ({ base := 19, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => Tropic.Step.one q6) fun h => y') (Tropic.fork q6 2 (fun h => y + q11 - y') (Tropic.fork q6 3 (fun h =>
                                                        x) fun h => hintCast e * HPrime.log q3.q / hnatCast q3.n))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => x + q11) fun h => x + q11 - x') (Tropic.fork q6 7 (fun h => x')
                                                   (Tropic.fork q6 8 (fun h => y) fun h => y + q11))) }) false y' false (Tropic.Pack.spot (Nat.pow 19 1)) (@Tropic.spot_intro q6 _ 1 y' 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 19 9)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q47) 0
                                                   (@Tropic.checked q6 _ _ 19 rfl rfl) q41 :) :); have q50 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q49) q41 :); have q52 := (Tropic.Mag.strong _ _
                                                   (Scale.v q4) _ _ _ q45 _ _ q21 q51 q50 :); have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q6 _ _ q10 y' _ q22 _ _ q45 (Classical.byContradiction q49) q41
                                                   (Tropic.Mag.twoMark q6 (Scale.v q4))) :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ q21 _ _ q22 q1 q8 _ q53 q54 :); (Tropic.Mag.finish _ _ q55 :)
                                                 exact Classical.byContradiction q56)) hn ey
  have v := b.comp (g.comp a)
  rwa [sq e (by (set_option backward.isDefEq.respectTransparency false in
                 let q2 := z.toParams
                 let q3 := q2.toSettings
                 let q4 := q3.q
                 let q5 := powMat q2 q4 e
                 have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                 let q8 := Tropic.Step.one q7
                 have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Settings.roof q3).h) (Scale.v q3.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                 have q10 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q9)
                 let q12 := fare q2 q4 e
                 let q13 := Tropic.Op.sub q7 |q12| (hintCast e * HPrime.log q4 / hnatCast q3.n)
                 let q14 := x + q12 - x'
                 let q15 := price q2 q5
                 let q16 := Scale.v (Params.d q2)
                 let q17 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 6 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q8) (Tropic.fork q7 1 (fun h => q15) fun h => q14)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q13)
                                                    fun h => x) (Tropic.fork q7 5 (fun h => hintCast e * HPrime.log q4 / hnatCast q3.n) fun h => x + q12))) (Tropic.fork q7 10 (Tropic.fork q7 8 (Tropic.fork q7 7 (fun h => x') fun h =>
                   Tropic.Op.neg q7 (hintCast e * HPrime.log q4 / hnatCast q3.n)) (Tropic.fork q7 9 (fun h => Tropic.Step.zero q7) fun h => |q12|)) (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => Tropic.Op.sub q7 |q12| (Tropic.Op.neg q7
                   (hintCast e * HPrime.log q4 / hnatCast q3.n))) fun h => Tropic.Op.sub q7 q15 |q12|) (Tropic.fork q7 13 (fun h => q16) fun h => Tropic.Step.cost q7 q16))) }
                 have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 6 (x + q12) 31 rfl rfl) (Tropic.Op.subRow q7 (x + q12) x')
                 have q19 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) 2
                 have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q7 _ _ (@Tropic.Lin.radd q7 _ x _ (@Tropic.spot_intro q7 _ 4 x 31 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 5 _ 31 rfl rfl) _ _
                   (@Tropic.spot_intro q7 _ 6 _ 31 rfl rfl) rfl) 2) _ q19
                 have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q13 _ (@Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 31 rfl rfl) _ _
                   (@Tropic.spot_intro q7 q17 10 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 8 _ 31 rfl rfl) _ _
                   (@Tropic.spot_intro q7 q17 10 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                 have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 8 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 31 rfl rfl) _ _
                   (@Tropic.spot_intro q7 q17 9 _ 31 rfl rfl) (@Tropic.Op.negRow q7 _))) _ q21
                 have q23 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q22)
                 have q24 := Tropic.spot_intro q7 q17 9 (Tropic.Step.zero q7) 31 rfl rfl
                 have q25 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                 have q26 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q24 (Tropic.Step.of_zero _ _ true q25)
                 let q29 := Tropic.Step.two q7
                 have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 x _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 6
                   (x + q12) 31 rfl rfl) rfl)) _ q18
                 have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.radd q7 q17 q13 _ (@Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 5 _ 31 rfl rfl) _ _
                   (@Tropic.spot_intro q7 q17 10 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _)) _ (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q17 10 _ 31 rfl rfl) q15 _
                   (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) (@Tropic.Op.subRow q7 q15 _)))
                 have q35 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q16 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                 have q36 := Tropic.spot_intro q7 q17 14 (Tropic.Step.cost q7 q16) 31 rfl rfl
                 have q37 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 q16 (Scale.v q3.u))
                 have q38 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q17 13 q16 31 rfl rfl) _ _ q36 (Tropic.Step.cost_lb q7 q16) (Tropic.Step.cmp_z _ _ _ _ q35) q37
                 have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q17 _ q16 _ (@Tropic.spot_intro q7 q17 14 _ 31 rfl rfl) (@Tropic.Mag.leftMark q7 _ q16 _ (@Tropic.Mag.rootMark q7 _))) _ q38
                 have q40 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q17 _ _ (@Tropic.Mag.ofOne q7 q17 _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl))) _ q39
                 have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 13 q16 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q10 _ q40
                   (@Tropic.checked q7 q17 _ 31 rfl rfl)
                 have q60 := Tropic.spot_intro q7 q17 12 (Tropic.Op.sub q7 q15 |q12|) 31 rfl rfl
                 have q61 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q15 |q12|)) (@Tropic.Op.leSub q7 q15 _) (price_powMat q2 q4 e)
                 have q88 := Tropic.spot_intro q7 q17 11 (Tropic.Op.sub q7 |q12| (Tropic.Op.neg q7 (hintCast e * HPrime.log q4 / hnatCast q3.n))) 31 rfl rfl
                 have q99 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q8 q14) (@Iff.refl _) he
                 have q102 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
                 have q104 := fun (q1 : ¬Cheap q2 q5) => have q43 := (fun (q32 : Tropic.Promo q7 false q15 x) => have q33 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 _ _ x _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl) q8 _
                   (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) hx (@Tropic.Step.cmp_link q7 q29 q15 x (@Tropic.Step.promo_cmp q7 q15 x _ q32) (@Tropic.Step.cmp_z q7 q16 q15 q8 q1)) (@Tropic.Mag.rightMark q7 _ q16 _
                   (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q17 _ q29 q15 _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) x _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q15 x _ q32)
                   (@Tropic.Step.cmp_z q7 q16 q15 q8 q1) (@Tropic.Mag.twoMark q7 _)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q1 q10 _ q33
                   (@Tropic.checked q7 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q34 q41) :) :); have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl) q43 :);
                   have q49 := (fun (q45 : Tropic.Promo q7 true q15 x') => have q46 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 _ _ x' _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) hx'
                   (@Tropic.Step.cmp_link q7 q29 q15 x' (@Tropic.Step.promo_cmp q7 q15 x' _ q45) (@Tropic.Step.cmp_z q7 q16 q15 q8 q1)) (@Tropic.Mag.rightMark q7 _ q16 _ (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.weak q7 q17 _ q29 q15 _
                   (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) x' _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q15 x' _ q45) (@Tropic.Step.cmp_z q7 q16 q15 q8 q1) q37) :);
                   have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q1 q10 _ q46 (@Tropic.checked q7 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _
                   (Tropic.Mag.joinOut _ _ _ _ q47 q41) :) :); have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) q49 :); have q51 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 4)) q44
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q31) _ q51 :); have q57 := (fun (q53 : Tropic.Promo q7 true q15 q14) =>
                   have q54 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) (Tropic.Step.cmp_z q7 q16 q15 q8 q1)
                   (Tropic.Mag.twoMark q7 q16) :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q7 q17 q16 _ q14 _ (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) (@Iff.mp _ _
                   (@Iff.refl _) he) (@Tropic.Step.cmp_link q7 q29 q15 q14 (@Tropic.Step.promo_cmp q7 q15 q14 _ q53) (@Tropic.Step.cmp_z q7 q16 q15 q8 q1))) _ q54 :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q1 q10 _ q55 (@Tropic.checked q7 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q56 :) :);
                   have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) q57 :); have q66 := (fun (q64 : Tropic.Good q7 true true q15) => have q65 := (Tropic.Step.sign_zero q7 q15
                   (price_nonneg q2 q5) q64 :); (Tropic.Step.cmp_z q7 q16 q15 q8 q1 q65 :) :); have q68 := (fun (q28 : ¬Tropic.Cmp q7 q29 q15 q13) => have q59 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                   (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) q28 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))
                   (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q60 q61) :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q58 _ q62 :); (Tropic.Lin.finish q7 q17 true q15 true (Tropic.Pack.spot
                   (Nat.pow 31 1)) (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                   (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 31 12)))))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q63) 0 (@Tropic.checked q7 q17 _ 31 rfl rfl) q66 :) :); have q69 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68)
                   (Tropic.Step.cmp_z q7 q16 q15 q8 q1) :); have q75 := (fun (q27 : Tropic.Promo q7 true q13 x) => have q70 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.promo_cmp _ _ _ _ q27) q69 :);
                   have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) hx q70 (@Tropic.Mag.rightMark q7 _ q16 _ (@Tropic.Mag.rootMark q7 _)) :);
                   have q72 := (Tropic.Mag.plus _ _ _ _ q71 _ (@Tropic.Mag.plus q7 q17 _ _ (@Tropic.Mag.weak q7 q17 _ q29 q15 _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q13 _ (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl)
                   (Classical.byContradiction q68) (Tropic.Step.cmp_z q7 q16 q15 q8 q1) q37) _ (@Tropic.Mag.weak q7 q17 _ q29 q13 _ (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) x _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl)
                   (Tropic.Step.promo_cmp _ _ _ _ q27) q69 q37)) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q1 q10 _ q72
                   (@Tropic.checked q7 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q73 q41) :) :); have q76 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 4 x 31 rfl rfl) q75 :);
                   have q77 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q76 2 :); have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q26 _ q77 :); have q83 := (fun
                   (q79 : Tropic.Promo q7 false q13 x') => have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q17 _ _ x' _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) hx'
                   (@Tropic.Step.cmp_link q7 q29 q13 x' (@Tropic.Step.promo_cmp q7 q13 x' _ q79) q69) (@Tropic.Mag.rightMark q7 _ q16 _ (@Tropic.Mag.rootMark q7 _))) _ (@Tropic.Mag.plus q7 q17 _ _ (@Tropic.Mag.weak q7 q17 _ q29 q15 _
                   (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q13 _ (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) (Classical.byContradiction q68) (Tropic.Step.cmp_z q7 q16 q15 q8 q1) q37) _ (@Tropic.Mag.weak q7 q17 _ q29 q13 _
                   (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) x' _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q13 x' _ q79) q69 q37)) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
                   (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q1 q10 _ q80 (@Tropic.checked q7 q17 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q41) :) :);
                   have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 7 x' 31 rfl rfl) q83 :); have q85 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q84 2 :); have q89 := (Tropic.Step.of_zero _
                   (Tropic.Op.sub q7 |q12| (Tropic.Op.neg q7 (hintCast e * HPrime.log q4 / hnatCast q3.n))) true (@Tropic.Op.maxComp q7 _ _ q69) :); have q95 := (fun (q92 : Tropic.Good q7 true true q13) =>
                   have q93 := (Tropic.Step.sign_zero _ q13 (@Tropic.Op.maxX q7 _ _) q92 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q68) (Tropic.Step.cmp_z q7 q16 q15 q8 q1) q93 :) :); have q97 := (fun
                   (q11 : ¬Tropic.Promo q7 false q13 q14) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) q11 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                   (Nat.pow 31 2)) q86 2 :); have q90 := (Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q88 q89) :); have q91 := (Tropic.Lin.plus _ _ _ _ _
                   (Tropic.Lin.plus _ _ _ _ _ q23 _ q78) _ (Tropic.Lin.plus _ _ _ _ _ q85 _ q90) :); (Tropic.Lin.finish q7 q17 true q13 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro q7 _ 3 q13 31 rfl rfl) (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 31 6)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) 2))
                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.times
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 7)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 2)) 2)
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))))) q91 0 (@Tropic.checked q7 q17 _ 31 rfl rfl) q95 :) :); have q98 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q97) :);
                   have q100 := (Tropic.Mag.strong _ _ q16 _ _ _ (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) q99 (Tropic.Step.cmp_link _ q29 _ _ q98 q69) :);
                   have q101 := (Tropic.Mag.plus _ _ _ _ q100 _ (@Tropic.Mag.plus q7 q17 q16 _ (@Tropic.Mag.weak q7 q17 q16 q29 q15 _ (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q13 _ (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl)
                   (Classical.byContradiction q68) (Tropic.Step.cmp_z q7 q16 q15 q8 q1) (Tropic.Mag.twoMark q7 q16)) _ (@Tropic.Mag.weak q7 q17 q16 q29 q13 _ (Tropic.spot_intro q7 q17 3 q13 31 rfl rfl) q14 _
                   (Tropic.spot_intro q7 q17 2 q14 31 rfl rfl) q98 q69 (Tropic.Mag.twoMark q7 q16))) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 31 rfl rfl) _ _
                   (Tropic.spot_intro q7 q17 1 q15 31 rfl rfl) q1 q10 _ q101 q102 :); (Tropic.Mag.finish _ _ q103 :)
                 exact Classical.byContradiction q104)),← Hom.comp_assoc,
    (z.turn_inverse (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toParams
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := q2.toSettings
                         let q6 := slotCap q2
                         let q7 := Tropic.Step.one q4
                         have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                         have q9 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Settings.roof q5).h) (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q5))
                         have q10 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@And.right _ _ (@Settings.on_G q5))) (Tropic.Step.cmp_z _ _ _ _ q9)
                         have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                         let q13 := Tropic.Op.inv q4 2
                         have q14 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q7 2) (Tropic.Op.oneRow q4)
                         let q15 := Tropic.Op.sub q4 q6 q7
                         let q16 := (Slot.a t)⁻¹
                         let q17 := Tropic.Op.sub q4 (HB.b (Slot.I t)) q6
                         let q18 := Tropic.Op.sub q4 q16 q6
                         let q19 := HB.a (Slot.I t)
                         let q20 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => HPrime.log q5.q) fun h => q13))
                                                            (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q4 (1 / 2) (HPrime.log q5.q)) (Tropic.fork q4 6 (fun h => q15) fun h => q16))) (Tropic.fork q4 11
                           (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q17) fun h => HB.b (Slot.I t)) (Tropic.fork q4 10 (fun h => q18) fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) q19)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q19)
                           fun h => 2 * Slot.a t) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I t)) (2 * Slot.a t)) (Tropic.fork q4 15 (fun h => Tropic.Op.sub q4 (Slot.t t) q6) fun h => Slot.t t)))) }
                         have q21 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q20 4 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) _ _ q14
                         have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q20 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 2 _ 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 4 (1 / 2) 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)
                         have q23 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                         have q24 := Tropic.spot_intro q4 q20 5 (Tropic.Op.sub q4 (1 / 2) (HPrime.log q5.q)) 25 rfl rfl
                         have q25 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (HPrime.log q5.q))) (@Tropic.Op.leSub q4 _ _) (@And.left _ _ (@HPrime.log_bounds _))
                         have q27 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                         have q29 := fun (q11 : ¬Tropic.Promo q4 true q13 (HPrime.log q5.q)) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (@Tropic.Lin.ofNotPromo q4 q20 q13 _ _ _
                           (@Tropic.spot_intro q4 q20 2 _ 25 rfl rfl) q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q24 q25) :);
                           (Tropic.Lin.finish q4 q20 true q13 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q4 _ 3 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                              (Nat.pow 25 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 2)))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
                              (Tropic.Lin.plus _ _ _ _ _ q23 _ q26) 0 (@Tropic.checked q4 q20 _ 25 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q27) :)
                         have q30 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q29)
                         have q33 := fun (q31 : Tropic.Good q4 false false q13) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.of_zero _ _ true q31)
                         let q34 := Tropic.Step.two q4
                         have q35 := Tropic.spot_intro q4 q20 2 (HPrime.log q5.q) 25 rfl rfl
                         have q36 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (Settings.q_log q5) (Tropic.Step.cmp_link _ q34 _ _ q30 q33) (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                         have q38 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q4 q20 _ (@Tropic.Lin.radd q4 q20 q15 _ (@Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) q6 _
                           (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)) _ (@Tropic.Lin.rscale q4 q20 q13 _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) 2 1 q27))
                         let q41 := Tropic.Step.zero q4
                         have q45 := fun (q40 : Tropic.Good q4 false false q19) => have q42 := (Iff.mpr (Tropic.Step.inv_good q4 q19 q16 rfl false false) q40 :); have q43 := (Iff.mp (Tropic.Step.inv_good q4 q19 q16 rfl true true)
                           (Tropic.Step.of_zero q4 q16 true q42) :); (@Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q41 q19) (HB.a_pos (Slot.I t)) q43 :)
                         have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (@And.left _ _ ht) q45 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                         have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q17 _ (@Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _
                           (@Tropic.spot_intro q4 q20 9 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) q19 _
                           (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q19 _ 1 2 rfl (Tropic.Op.castRow q4 2))))
                         have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q15 _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) q6 _
                           (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.rscale q4 q20 q13 _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) q7 _
                           (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) 2 1 q27))
                         have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 9 _ 25 rfl rfl)
                           (@Tropic.Op.subRow q4 _ _)) _ q49
                         have q51 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
                         have q53 := Tropic.spot_intro q4 q20 16 (Slot.t t) 25 rfl rfl
                         have q56 := fun (q54 : Tropic.Good q4 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q4 true true (Slot.t t)) (Tropic.Op.ltNot q4 q41 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.of_zero q4
                           (Slot.t t) true q54)
                         have q57 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (@And.right _ _ (@And.right _ _ ht)) q56 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                         have q62 := fun (q59 : Tropic.Good q4 false false q15) => have q60 := (@Iff.mpr _ (Tropic.Good q4 true true q15) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q59) :);
                           (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q60 :)
                         have q65 := Tropic.spot_intro q4 q20 9 (HB.b (Slot.I t)) 25 rfl rfl
                         have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ q65 (Tropic.Op.subRow q4 (HB.b (Slot.I t)) q6)
                         have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 q18 _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q16 _
                           (@Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) (@Tropic.Op.subRow q4 q16 q6)))
                         have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 11 _ 25 rfl rfl) q19 _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) _ _ q65
                           (@Tropic.Op.subRow q4 _ q19))) 2
                         have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) q19 _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) 1 2
                           (@Tropic.Op.scaleMul q4 _ q19 _ 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 13 _ 25 rfl rfl) _ _ q65
                           (@Tropic.Op.subRow q4 _ _))
                         have q70 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
                         have q74 := fun (q72 : Tropic.Good q4 false false q16) => @Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q41 q19) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                           (Tropic.Step.inv_good q4 q19 q16 rfl true true) (@Tropic.Step.of_zero q4 q16 _ q72))
                         have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) (@And.left _ _ (@And.right _ _ ht)) q74 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                         have q85 := fun (q83 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I t)) q19)) => Iff.mp (Tropic.Op.ltNot q4 q19 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q19)
                           (@Tropic.Step.sign_cover q4 _ q83))
                         have q86 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q4 q20 11 _ 25 rfl rfl) (Classical.byContradiction q85)
                         have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q86 2
                         have q88 := Tropic.spot_intro q4 q20 14 (Tropic.Op.sub q4 (HB.b (Slot.I t)) (2 * Slot.a t)) 25 rfl rfl
                         have q89 := Tropic.Op.leSub q4 (HB.b (Slot.I t)) (2 * Slot.a t)
                         have q90 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I t)) (2 * Slot.a t))) q89 (b_le t)
                         have q91 := Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q88 q90)
                         have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) (Tropic.Op.subRow q4 q16 q6)
                         have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 15 _ 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ q53
                           (@Tropic.Op.subRow q4 _ q6)))
                         have q103 := fun (q101 : ¬Tropic.Good q4 true false q16) => @Iff.mp (0 < q19) (¬Tropic.Good q4 true true q19) (Tropic.Op.ltNot q4 q41 q19) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                           (Tropic.Step.inv_good q4 q19 q16 rfl true true) (@Tropic.Step.sign_cover q4 q16 q101))
                         have q104 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) (Classical.byContradiction q103)
                         have q105 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q100) (Tropic.Pack.spot (Nat.pow 25 7)) q104
                         have q125 := fun (q123 : ¬Tropic.Good q4 true false q13) => Tropic.Op.scalePos _ _ _ _ q27 (Tropic.Step.sign_cover _ _ q123)
                         have q126 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) (Classical.byContradiction q125)
                         have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q126 2
                         have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (@Tropic.Lin.ofGood q4 q20 _ q15 _ _ _ q88 q90) _ q127
                         have q132 := fun (q130 : Tropic.Good q4 true true q15) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q130)
                         have q148 := fun (q1 : ¬Live q2 t) => have q138 := (fun (q39 : Tropic.Cmp q4 q34 q6 q15) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q4 q20 _ q34 q6 _
                           (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q15 _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _
                           (@Tropic.Mag.weak q4 q20 _ q34 q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q15 _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u))) :);
                           have q118 := (fun (q52 : Tropic.Promo q4 false q15 q17) => have q63 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl)
                           (Tropic.Step.promo_cmp _ _ _ _ q52) q62 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q79 := (fun (q71 : Tropic.Cmp q4 q34 q17 q16) => have q77 := (Tropic.Mag.plus _ _ _ _ q76 _
                           (@Tropic.Mag.plus q4 q20 _ _ q63 _ (@Tropic.Mag.weak q4 q20 _ q34 q17 _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) q71 (@Tropic.Step.cmp_link q4 q34 q15 q17
                           (Tropic.Step.promo_cmp _ _ _ _ q52) q62) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :); have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) _ _
                           (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q8 q10 _ q77 (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                           (Tropic.spot_intro q4 q20 7 q16 25 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q80 :); have q94 := (fun
                           (q64 : ¬Tropic.Promo q4 false q17 q18) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) q64 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                           (Nat.pow 25 10)) q82 _ q91 :); (Tropic.Lin.finish q4 q20 true q17 false (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 25 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q92) 0
                           (@Tropic.checked q4 q20 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q52) :) :); have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q96 := (Tropic.Step.cmp_link _ q34 _ _
                           (Tropic.Step.promo_cmp _ _ _ _ q52) q62 :); have q97 := (Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) q95 q96 (Tropic.Mag.twoMark q4
                           (Scale.v q5.u)) :); have q109 := (fun (q106 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t t) q6)) => have q107 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q16 q6) (@Tropic.Step.sign_cover q4 q18
                           (@Tropic.Step.promo_sign q4 q17 q18 _ (Classical.byContradiction q94)))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 _ q106)) :); have q108 := (And.intro (@Iff.mpr _ _
                           (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q17 (Tropic.Step.promo_sign _ _ _ _ q52))) q107 :); (q1 q108 :) :); have q110 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
                           (@Tropic.spot_intro q4 q20 15 _ 25 rfl rfl) (Classical.byContradiction q109) :); have q112 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q94) :); have q114 := (fun (q98 : ¬Tropic.Cmp q4 q34 q18
                           (Slot.t t)) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q98) (Tropic.Pack.spot (Nat.pow 25 15)) q110 :);
                           (Tropic.Lin.finish q4 q20 true q18 false (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15))
                           (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))
                           (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q111) 0 (@Tropic.checked q4 q20 _ 25 rfl rfl) q112 :) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q4 q20 10 q18 25 rfl rfl) _ _ q53 (Classical.byContradiction q114) (Tropic.Step.cmp_link _ q34 _ _ q95 q96) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q116 := (Tropic.Mag.plus _ _ _ _ q63 _
                           (Tropic.Mag.plus _ _ _ _ q97 _ q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q8 q10 _
                           (Tropic.Mag.plus _ _ _ _ q58 _ q116) (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                           (Tropic.spot_intro q4 q20 8 q17 25 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 25 8)) q119 :); have q134 := (fun (q47 : ¬Tropic.Cmp q4 q34 q15 q19) =>
                           have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl) q47 :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q121 2 :);
                           have q129 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q122 _ q128) :); (Tropic.Lin.finish q4 q20 true q15 true (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl)
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2)))))
                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.plus
                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1))))))) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.times
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2)))) q129 0
                           (@Tropic.checked q4 q20 _ 25 rfl rfl) q132 :) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 12 q19 25 rfl rfl)
                           (Classical.byContradiction q134) q62 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q20 _ q34 q6 _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q15 _
                           (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (Tropic.spot_intro q4 q20 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) q8 q10 _ (Tropic.Mag.plus _ _ _ _ q46 _ q136) (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :) :);
                           have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q20 6 q15 25 rfl rfl) q138 :); have q144 := (fun (q37 : ¬Tropic.Cmp q4 q34 q6 q13) =>
                           have q140 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) q37 :); have q141 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q140 2 :);
                           have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q139 _ q141 :); (Tropic.Lin.finish q4 q20 false q6 true (Tropic.Pack.spot (Nat.pow 25 1))
                           (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1)))) (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) 2))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q142) 0 (@Tropic.checked q4 q20 _ 25 rfl rfl)
                           (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) (Classical.byContradiction q144)
                           (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q20 _ q34 q13 _ (Tropic.spot_intro q4 q20 3 q13 25 rfl rfl) _ _ q35 q30 q33
                           (@Tropic.Mag.twoMark q4 _)) _ q145 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q8 q10 _
                           (Tropic.Mag.plus _ _ _ _ q36 _ q146) (@Tropic.checked q4 q20 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
                         exact Classical.byContradiction q148)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := z.toParams
                                                                     let q3 := Params.d q2
                                                                     let q4 := q2.toSettings
                                                                     let q5 := q4.q
                                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                     let q8 := Tropic.Step.one q7
                                                                     have q9 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v (Settings.roof q4).h) (Scale.v q4.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q4))
                                                                     have q10 := Tropic.Step.cmp_link q7 (Scale.v q4.sharp) (Scale.v q4.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G q4))) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                     let q11 := Scale.v q3
                                                                     let q12 := Tropic.Mag.join q7 q11 (Scale.v q4.u)
                                                                     let q13 := HPrime.log q5
                                                                     let q14 := hintCast e * q13
                                                                     let q15 : (Hy ℝ) := hnatCast q4.n
                                                                     let q16 := q14 / q15
                                                                     have q17 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 0 q8 17 rfl rfl
                                                                     have q18 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q17)
                                                                     have q22 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 2 (hintCast e) 17 rfl rfl
                                                                     have q23 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 3 q13 17 rfl rfl
                                                                     have q24 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 4 q14 17 rfl rfl
                                                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q4.sharp) q15 (hnatCast q4.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q4))
                                                                     have q34 := fun (q31 : Tropic.Good q7 false false (Tropic.Op.inv q7 q15)) => have q33 := (Iff.mp (@Tropic.Step.inv_good q7 q15 _ rfl _ _) q31 :);
                                                                       (Tropic.Step.cmp_z _ _ _ _ q32 q33 :)
                                                                     have q44 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 1 q16 17 rfl rfl
                                                                     have q45 := Tropic.checked q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                        hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6 (fun h =>
                                                                       hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))))) 17 rfl rfl
                                                                     have q47 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q4.u) q11 q8) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                     have q48 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 7 q11 17 rfl rfl
                                                                     have q49 := Tropic.spot_intro q7 ({ base := 17, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q16) (Tropic.fork q7 2 (fun h =>
                                                                                                           hintCast e) fun h => q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q14) fun h => Tropic.Op.inv q7 q15) (Tropic.fork q7 6
                                                                       (fun h => hintCast e / q15) (Tropic.fork q7 7 (fun h => q11) fun h => Tropic.Step.cost q7 q11))) }) 8 (Tropic.Step.cost q7 q11) 17 rfl rfl
                                                                     have q50 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q7) _ _ q48 _ _ q49 (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q7 q12)
                                                                     have q51 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ q12 q11 _ (@Tropic.spot_intro q7 _ 8 _ 17 rfl rfl) (@Tropic.Mag.leftMark q7 q12 q11 _
                                                                       (@Tropic.Mag.rootMark q7 q12))) _ q50
                                                                     have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q12 _ (Tropic.Mag.ofOne _ _ _ q17)) _ q51
                                                                     have q53 := Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ (@Tropic.spot_intro q7 _ 7 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q10 _ q52
                                                                       (@Tropic.checked q7 _ _ 17 rfl rfl)
                                                                     have q55 := fun (q1 : ¬Scale.Mod q3 (fare q2 q5 e)) => have q21 := (fun (q19 : Tropic.Good q7 false false q14) => Tropic.Step.cmp_z q7 q11 q16 q8 q1
                                                                       (@Tropic.Step.prod_left q7 q14 _ q16 (@Tropic.Op.divRow q7 q14 q15) q19) :); have q25 := (Tropic.Mag.ofMul _ _ _ _ q22 _ _ q23 _ _ q24 (@Eq.refl (NSA.Obj.El
                                                                       (fixed ℝ)) q14) q21 :); have q26 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q25) _ (@Tropic.Mag.ofUnit q7 _ q12 _ (@Tropic.Mag.ofMul q7 _ q14 _ q24 _ _
                                                                       (@Tropic.spot_intro q7 _ 5 _ 17 rfl rfl) q16 _ (@Tropic.spot_intro q7 _ 1 q16 17 rfl rfl) (@Tropic.Op.divRow q7 q14 q15) (@Tropic.Step.cmp_z q7 q11 q16 q8 q1))) :);
                                                                       have q27 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q18) _ q26 :); have q30 := (fun (q28 : Tropic.Good q7 false false (hintCast e)) =>
                                                                       Tropic.Step.cmp_z q7 q11 q16 q8 q1 (@Tropic.Step.prod_left q7 q14 _ q16 (@Tropic.Op.divRow q7 q14 q15) (@Tropic.Step.prod_left q7 _ q13 q14 (@Eq.refl (NSA.Obj.El
                                                                       (fixed ℝ)) q14) q28)) :); have q35 := (Tropic.Step.prod_nz q7 (hintCast e) (Tropic.Op.inv q7 q15) (hintCast e / q15) (Tropic.Op.divRow q7 (hintCast e) q15) q30 q34 :);
                                                                       have q36 := (Tropic.Mag.ofMul _ _ _ _ q22 _ _ (@Tropic.spot_intro q7 _ 5 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 6 _ 17 rfl rfl) (Tropic.Op.divRow q7
                                                                       (hintCast e) q15) q35 :); have q37 := (Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q36) :); have q40 := (fun (q38 : Tropic.Good q7 false false q13) =>
                                                                       Tropic.Step.cmp_z q7 q11 q16 q8 q1 (@Tropic.Step.prod_left q7 q14 _ q16 (@Tropic.Op.divRow q7 q14 q15) (@Tropic.Step.prod_right q7 _ q13 q14 (@Eq.refl (NSA.Obj.El
                                                                       (fixed ℝ)) q14) q38)) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q17 (Settings.q_log q4) q40 (@Tropic.Mag.rightMark q7 q12 q11 _
                                                                       (@Tropic.Mag.rootMark q7 q12)) :); have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ q12 q11 _ _ (@Tropic.spot_intro q7 _ 6 _ 17 rfl rfl) q8 _ q17 de q35
                                                                       (@Tropic.Mag.leftMark q7 q12 q11 _ (@Tropic.Mag.rootMark q7 q12))) _ q41 :); have q43 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q37 _ q42) :);
                                                                       have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q44 q1 q10 _ q43 q45 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q46 q53) :)
                                                                     exact Classical.byContradiction q55))).2,Hom.id_comp,zero_add,add_zero] at v

set_option maxHeartbeats 4000000 in
theorem slot_br (hs : s.Mod z.u)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : z.Worn M) (hn : z.Worn N)
    (ha : z.OkB A) (w : x + z.htB A ≤ₐ[z.u.v] y) (k : z.Route s M N A) :
    (z.slot s x M).Budget z.u (z.slot s y N) (z.br s A) (6 * z.tax s) := by
  have hc : z.CheapB A := by (set_option backward.isDefEq.respectTransparency false in
                              let q2 := z.toParams
                              have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                              let q5 := Tropic.Step.two q4
                              let q6 := q2.toSettings
                              let q7 := Tropic.Step.one q4
                              have q8 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                              have q9 := Tropic.Step.cmp_link q4 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                              let q11 := priceB q2 A
                              let q12 := Scale.v (Params.d q2)
                              have q13 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 3
                                (Tropic.Op.sub q4 q11 (htB q2 A)) 19 rfl rfl
                              have q14 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 4
                                (htB q2 A) 19 rfl rfl
                              have q15 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h =>
                                Tropic.Step.cost q4 q12))) }) 1 q11 19 rfl rfl
                              have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q4 q11 (htB q2 A))
                              have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ x _ (@Tropic.spot_intro q4 _ 5 x 19 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q4 _ 6 _ 19 rfl rfl) rfl)
                              have q18 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 7
                                (x + htB q2 A - y) 19 rfl rfl
                              have q19 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h =>
                                Tropic.Step.cost q4 q12))) }) 8 y 19 rfl rfl
                              have q20 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 6
                                (x + htB q2 A) 19 rfl rfl
                              have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 (Tropic.Op.subRow q4 (x + htB q2 A) y)
                              have q22 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 _ _ _ (@Tropic.spot_intro q4 _ 9 _ 19 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q4 _ 2 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _))
                              have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q22)
                              have q27 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q6.u) q12 q7) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                              have q28 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h =>
                                Tropic.Step.cost q4 q12))) }) 10 q12 19 rfl rfl
                              have q29 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 11
                                (Tropic.Step.cost q4 q12) 19 rfl rfl
                              have q30 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q12 (Scale.v q6.u))
                              have q31 := Tropic.Mag.weak _ _ _ q5 _ _ q28 _ _ q29 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_z _ _ _ _ q27) q30
                              have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ q12 _ (@Tropic.spot_intro q4 _ 11 _ 19 rfl rfl) (@Tropic.Mag.leftMark q4 _ q12 _ (@Tropic.Mag.rootMark q4 _))) _ q31
                              have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 19 rfl rfl))) _ q32
                              have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 10 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q9 _ q33
                                (@Tropic.checked q4 _ _ 19 rfl rfl)
                              have q37 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h =>
                                Tropic.Step.cost q4 q12))) }) 5 x 19 rfl rfl
                              have q38 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q11 (htB q2 A))) (@Tropic.Op.leSub q4 q11 _) (priceB_le _ ha)
                              have q46 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 2
                                (max (x + htB q2 A - y) 0) 19 rfl rfl
                              have q47 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) 9
                                (Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) 19 rfl rfl
                              have q48 := Tropic.Op.maxX q4 (x + htB q2 A - y) (Tropic.Step.zero q4)
                              have q58 := Tropic.spot_intro q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                    (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h =>
                                Tropic.Step.cost q4 q12))) }) 0 q7 19 rfl rfl
                              have q59 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q6.u) q7 (max (x + htB q2 A - y) 0)) (@Iff.refl _) w
                              have q62 := Tropic.checked q4 ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3
                                                                 (fun h => Tropic.Op.sub q4 q11 (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7
                                (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) })
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) 19 rfl rfl
                              have q64 := fun (q1 : ¬CheapB q2 A) => have q36 := (fun (q24 : Tropic.Promo q4 false q11 x) => have q25 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ x _ (@Tropic.spot_intro q4 _ 5 x 19 rfl rfl) q7 _
                                (@Tropic.spot_intro q4 _ 0 q7 19 rfl rfl) hx (@Tropic.Step.cmp_link q4 q5 q11 x (@Tropic.Step.promo_cmp q4 q11 x _ q24) (@Tropic.Step.cmp_z q4 q12 q11 q7 q1)) (@Tropic.Mag.rightMark q4 _ q12 _
                                (@Tropic.Mag.rootMark q4 _))) _ (@Tropic.Mag.weak q4 _ _ q5 q11 _ q15 x _ (@Tropic.spot_intro q4 _ 5 x 19 rfl rfl) (@Tropic.Step.promo_cmp q4 q11 x _ q24) (@Tropic.Step.cmp_z q4 q12 q11 q7 q1)
                                (@Tropic.Mag.twoMark q4 _)) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 19 rfl rfl) _ _ q15 q1 q9 _ q25 (@Tropic.checked q4 _ _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
                                (Tropic.Mag.joinOut _ _ _ _ q26 q34) :) :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q13 q38) (Tropic.Pack.spot
                                (Nat.pow 19 5)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q36) :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q23) _ q39 :); have q45 := (fun (q41 : Tropic.Promo q4 true q11 y) =>
                                have q42 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ _ y _ q19 q7 _ (@Tropic.spot_intro q4 _ 0 q7 19 rfl rfl) hy (@Tropic.Step.cmp_link q4 q5 q11 y (@Tropic.Step.promo_cmp q4 q11 y _ q41)
                                (@Tropic.Step.cmp_z q4 q12 q11 q7 q1)) (@Tropic.Mag.rightMark q4 _ q12 _ (@Tropic.Mag.rootMark q4 _))) _ (@Tropic.Mag.weak q4 _ _ q5 q11 _ q15 y _ q19 (@Tropic.Step.promo_cmp q4 q11 y _ q41)
                                (@Tropic.Step.cmp_z q4 q12 q11 q7 q1) q30) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 19 rfl rfl) _ _ q15 q1 q9 _ q42 (@Tropic.checked q4 _ _ 19 rfl rfl) :);
                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q34) :) :); have q53 := (fun (q51 : Tropic.Good q4 true true q11) => have q52 := (Tropic.Step.sign_zero q4 q11 (priceB_nonneg q2 A) q51 :);
                                (Tropic.Step.cmp_z q4 q12 q11 q7 q1 q52 :) :); have q55 := (fun (q10 : ¬Tropic.Promo q4 true q11 (max (x + htB q2 A - y) 0)) => have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q46 q10) (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Lin.ofGood _ _ true q11 false _ _ q47 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q19 q45) _ q49 :); (Tropic.Lin.finish q4
                                ({ base := 19, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q7) (Tropic.fork q4 1 (fun h => q11) fun h => max (x + htB q2 A - y) 0)) (Tropic.fork q4 3 (fun h => Tropic.Op.sub q4 q11
                                     (htB q2 A)) (Tropic.fork q4 4 (fun h => htB q2 A) fun h => x))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => x + htB q2 A) (Tropic.fork q4 7 (fun h => x + htB q2 A - y) fun h => y)) (Tropic.fork q4 9
                                (fun h => Tropic.Op.sub q4 (max (x + htB q2 A - y) 0) (x + htB q2 A - y)) (Tropic.fork q4 10 (fun h => q12) fun h => Tropic.Step.cost q4 q12))) }) true q11 true (Tropic.Pack.spot (Nat.pow 19 1))
                                (@Tropic.spot_intro q4 _ 1 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 19 2))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q50) 0 (@Tropic.checked q4 _ _ 19 rfl rfl) q53 :) :);
                                have q56 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ q5 _ _ q56 (Tropic.Step.cmp_z q4 q12 q11 q7 q1) :);
                                have q60 := (Tropic.Mag.strong _ _ q12 _ _ _ q46 _ _ q58 q59 q57 :); have q61 := (Tropic.Mag.plus _ _ _ _ q60 _ (@Tropic.Mag.weak q4 _ q12 q5 q11 _ q15 _ _ q46 q56 (Tropic.Step.cmp_z q4 q12 q11 q7 q1)
                                (@Tropic.Mag.twoMark q4 q12)) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ q58 _ _ q15 q1 q9 _ q61 q62 :); (Tropic.Mag.finish _ _ q63 :)
                              exact Classical.byContradiction q64)
  refine z.slot_shift_to (x' := s.mu) (y' := s.mu - x + y)
    hs hs hx hy (by (set_option backward.isDefEq.respectTransparency false in
                     let q2 := z.toSettings
                     let q3 := q2.u
                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                     let q6 := Tropic.Step.one q5
                     have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                     have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                     let q9 := Scale.v q3
                     let q10 := HB.ell (Slot.I s)
                     have q11 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) 0 q6 11 rfl rfl
                     have q12 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q11)
                     let q14 := Tropic.Step.zero q5
                     have q16 := fun (q13 : Tropic.Good q5 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q5 true true (Slot.t s)) (Tropic.Op.ltNot q5 q14 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q5
                       (Slot.t s) true q13)
                     have q19 := fun (q17 : Tropic.Good q5 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q14 q10) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q5 q10 true q17)
                     have q20 := Tropic.Step.prod_nz q5 (Slot.t s) q10 (Slot.t s * Slot.ell s) rfl q16 q19
                     have q21 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) 2 (Slot.t s) 11 rfl rfl
                     have q22 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) 3 q10 11 rfl rfl
                     have q23 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) 1 (Slot.t s * Slot.ell s) 11 rfl rfl
                     have q24 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t s * Slot.ell s)
                     have q25 := Tropic.Mag.ofMul _ _ _ _ q21 _ _ q22 _ _ q23 q24 q20
                     have q26 := Tropic.Mag.ofUnit q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) q9 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q12
                     have q27 := Tropic.Mag.ofUnit _ _ q9 _ q25
                     have q29 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 4 _ 11 rfl rfl) q10 _ q22 q6 _ q11 (@Tropic.Op.subRow q5 q6 q10)))
                     have q32 := fun (q30 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q10)) => @Iff.mp (q10 < 1) _ (Tropic.Op.ltNot q5 q10 q6) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q10)
                       (@Tropic.Step.sign_cover q5 _ q30))
                     have q33 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) 4 (Tropic.Op.sub q5 q6 q10) 11 rfl rfl
                     have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q33 (Classical.byContradiction q32)
                     have q37 := fun (q28 : ¬Tropic.Cmp q5 (Tropic.Step.two q5) q10 q6) => have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q28)
                       (Tropic.Pack.spot (Nat.pow 11 4)) q34 :); (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s)
                                                                    (Tropic.fork q5 3 (fun h => q10) fun h => Tropic.Op.sub q5 q6 q10)) }) true q10 true (Tropic.Pack.spot (Nat.pow 11 3)) q22 (Tropic.Pack.plus (Tropic.Pack.swap
                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))))
                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q35) 0
                                                                    (@Tropic.checked q5 _ _ 11 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q14 q10) (HB.ell_pos (Slot.I s))) :)
                     have q38 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ q11 (Classical.byContradiction q37) q19 (Tropic.Mag.twoMark q5 q9)
                     have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q9 q9 _ _ q21 q6 _ q11 (@And.right _ _ (@And.right _ _ hs)) q16 (@Tropic.Mag.rootMark q5 q9)) _ q38
                     have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q26 _ q27) _ q39
                     have q41 := Tropic.checked q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => Slot.t s * Slot.ell s) (Tropic.fork q5 2 (fun h => Slot.t s) (Tropic.fork q5 3 (fun h => q10) fun h =>
                       Tropic.Op.sub q5 q6 q10)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                       (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))) (Tropic.Pack.plus
                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                       (Nat.pow 11 3))))))) 11 rfl rfl
                     have q43 := fun (q1 : ¬Scale.Mod q3 (Slot.mu s)) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q23 q1 q8 _ q40 q41 :); (Tropic.Mag.finish _ _ q42 :)
                     exact Classical.byContradiction q43)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := z.toSettings
                                                                let q3 := Scale.v q2.u
                                                                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                let q6 := Slot.mu s - x - (Slot.mu s - x + y - y)
                                                                have q7 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.mu s - x) fun h => y) (Tropic.fork q5 2 (fun h => Slot.mu s - x + y)
                                                                  (Tropic.fork q5 3 (fun h => Slot.mu s - x + y - y) fun h => q6)) }) 3 (Slot.mu s - x + y - y) 11 rfl rfl
                                                                have q8 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.mu s - x) fun h => y) (Tropic.fork q5 2 (fun h => Slot.mu s - x + y)
                                                                  (Tropic.fork q5 3 (fun h => Slot.mu s - x + y - y) fun h => q6)) }) 1 y 11 rfl rfl
                                                                have q9 := Tropic.spot_intro q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.mu s - x) fun h => y) (Tropic.fork q5 2 (fun h => Slot.mu s - x + y)
                                                                  (Tropic.fork q5 3 (fun h => Slot.mu s - x + y - y) fun h => q6)) }) 2 (Slot.mu s - x + y) 11 rfl rfl
                                                                have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q5 (Slot.mu s - x + y) y)
                                                                have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ q6 _ (@Tropic.spot_intro q5 _ 4 q6 11 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl)
                                                                  (@Tropic.Op.subRow q5 _ _))
                                                                have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 0 _ 11 rfl rfl) y _ q8 _ _ q9 rfl)
                                                                have q13 := Tropic.Lin.rzPlus _ _ _ q12 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                                                                let q15 := Tropic.Step.one q5
                                                                have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                                                have q18 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q15 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q17)
                                                                have q21 := fun (q1 : ¬AlmostEq q3 (Slot.mu s - x) (Slot.mu s - x + y - y)) => have q16 := (fun (q14 : ¬Tropic.Cmp q5 q3 q15 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :);
                                                                  have q19 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q18 :);
                                                                  (Tropic.Lin.finish q5 ({ base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Slot.mu s - x) fun h => y) (Tropic.fork q5 2 (fun h => Slot.mu s - x + y)
                                                                     (Tropic.fork q5 3 (fun h => Slot.mu s - x + y - y) fun h => q6)) }) false q6 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot
                                                                     (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))))) (Tropic.Lin.ofZero _ _ false q6 _ q13) 0 (@Tropic.checked q5 _ _ 11 rfl rfl) q19 :)
                                                                exact Classical.byContradiction q21)) hm hn ?_ ?_
  · intro e he
    exact z.br_scalar_comm (by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := z.toParams
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                let q5 := q2.toSettings
                                let q6 := slotCap q2
                                let q7 := Tropic.Step.one q4
                                have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q5.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                let q9 := Tropic.Step.two q4
                                have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q9 (Scale.v q5.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q5))
                                have q11 := Tropic.Step.cmp_link q4 (Scale.v q5.sharp) (Scale.v q5.G) q7 (@And.right _ _ (@Settings.on_sharp q5)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q14 := Tropic.Op.inv q4 2
                                have q15 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q4 q7 2) (Tropic.Op.oneRow q4)
                                let q16 := Tropic.Op.sub q4 q6 q7
                                let q17 := (Slot.a s)⁻¹
                                let q18 := Tropic.Op.sub q4 (HB.b (Slot.I s)) q6
                                let q19 := Tropic.Op.sub q4 q17 q6
                                let q20 := HB.a (Slot.I s)
                                let q21 : (Tropic.Basis q4) := { base := 25, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q6) (Tropic.fork q4 2 (fun h => HPrime.log q5.q) fun h =>
                                                                   q14)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => 1 / 2) fun h => Tropic.Op.sub q4 (1 / 2) (HPrime.log q5.q)) (Tropic.fork q4 6 (fun h => q16) fun h => q17)))
                                                                   (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q18) fun h => HB.b (Slot.I s)) (Tropic.fork q4 10 (fun h => q19) fun h => Tropic.Op.sub q4 (HB.b
                                  (Slot.I s)) q20)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => q20) fun h => 2 * Slot.a s) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)) (Tropic.fork q4 15 (fun h =>
                                  Tropic.Op.sub q4 (Slot.t s) q6) fun h => Slot.t s)))) }
                                have q22 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q4 q21 4 (1 / 2) 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) _ _ q15
                                have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q21 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 2 _ 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 4 (1 / 2) 25 rfl rfl) (@Tropic.Op.subRow q4 _ _)
                                have q24 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                have q25 := Tropic.spot_intro q4 q21 5 (Tropic.Op.sub q4 (1 / 2) (HPrime.log q5.q)) 25 rfl rfl
                                have q26 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (1 / 2) (HPrime.log q5.q))) (@Tropic.Op.leSub q4 _ _) (@And.left _ _ (@HPrime.log_bounds _))
                                have q28 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
                                have q30 := fun (q12 : ¬Tropic.Promo q4 true q14 (HPrime.log q5.q)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (@Tropic.Lin.ofNotPromo q4 q21 q14 _ _ _
                                  (@Tropic.spot_intro q4 q21 2 _ 25 rfl rfl) q12) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q25 q26) :);
                                  (Tropic.Lin.finish q4 q21 true q14 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q4 _ 3 q14 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                     (Tropic.Pack.spot (Nat.pow 25 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot
                                     (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))
                                     (Tropic.Lin.plus _ _ _ _ _ q24 _ q27) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q28) :)
                                have q31 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q30)
                                have q34 := fun (q32 : Tropic.Good q4 false false q14) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.of_zero _ _ true q32)
                                have q35 := Tropic.spot_intro q4 q21 2 (HPrime.log q5.q) 25 rfl rfl
                                have q36 := Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (Settings.q_log q5) (Tropic.Step.cmp_link _ q9 _ _ q31 q34) (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                have q38 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (@Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) q6 _
                                  (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7)) _ (@Tropic.Lin.rscale q4 q21 q14 _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) q7 _
                                  (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) 2 1 q28))
                                let q41 := Tropic.Step.zero q4
                                have q45 := fun (q40 : Tropic.Good q4 false false q20) => have q42 := (Iff.mpr (Tropic.Step.inv_good q4 q20 q17 rfl false false) q40 :); have q43 := (Iff.mp (Tropic.Step.inv_good q4 q20 q17 rfl true true)
                                  (Tropic.Step.of_zero q4 q17 true q42) :); (@Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q41 q20) (HB.a_pos (Slot.I s)) q43 :)
                                have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (@And.left _ _ hs) q45 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q18 _ (@Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _
                                  (@Tropic.spot_intro q4 q21 9 _ 25 rfl rfl) (@Tropic.Op.subRow q4 _ q6))) _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.rscale q4 q21 _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) q20 _
                                  (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) 1 2 (@Tropic.Op.scaleMul q4 _ q20 _ 1 2 rfl (Tropic.Op.castRow q4 2))))
                                have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q7 _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) q6 _
                                  (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) (@Tropic.Op.subRow q4 q6 q7))) _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.rscale q4 q21 q14 _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) q7 _
                                  (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) 2 1 q28))
                                have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 9 _ 25 rfl rfl)
                                  (@Tropic.Op.subRow q4 _ _)) _ q49
                                have q51 := Tropic.Lin.ofZero _ _ true q16 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q50)
                                have q53 := Tropic.spot_intro q4 q21 16 (Slot.t s) 25 rfl rfl
                                have q56 := fun (q54 : Tropic.Good q4 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q4 true true (Slot.t s)) (Tropic.Op.ltNot q4 q41 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q4
                                  (Slot.t s) true q54)
                                have q57 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q56 (Tropic.Mag.rootMark q4 (Scale.v q5.u))
                                have q62 := fun (q59 : Tropic.Good q4 false false q16) => have q60 := (@Iff.mpr _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 q6 q7) (Tropic.Step.of_zero _ _ true q59) :);
                                  (@Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) q60 :)
                                have q65 := Tropic.spot_intro q4 q21 9 (HB.b (Slot.I s)) 25 rfl rfl
                                have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ q65 (Tropic.Op.subRow q4 (HB.b (Slot.I s)) q6)
                                have q67 := Tropic.Lin.rzPlus _ _ _ q66 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 q19 _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q17 _
                                  (@Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) (@Tropic.Op.subRow q4 q17 q6)))
                                have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 11 _ 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) _ _ q65
                                  (@Tropic.Op.subRow q4 _ q20))) 2
                                have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.rscale q4 q21 _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) q20 _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) 1 2
                                  (@Tropic.Op.scaleMul q4 _ q20 _ 1 2 rfl (Tropic.Op.castRow q4 2)))) _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 14 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q4 q21 13 _ 25 rfl rfl) _ _ q65
                                  (@Tropic.Op.subRow q4 _ _))
                                have q70 := Tropic.Lin.rzPlus _ _ _ q67 _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69)
                                have q74 := fun (q72 : Tropic.Good q4 false false q17) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q41 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                  (Tropic.Step.inv_good q4 q20 q17 rfl true true) (@Tropic.Step.of_zero q4 q17 _ q72))
                                have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) (@And.left _ _ (@And.right _ _ hs)) q74 (Tropic.Mag.rootMark q4
                                  (Scale.v q5.u))
                                have q85 := fun (q83 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (HB.b (Slot.I s)) q20)) => Iff.mp (Tropic.Op.ltNot q4 q20 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q20)
                                  (@Tropic.Step.sign_cover q4 _ q83))
                                have q86 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q21 11 _ 25 rfl rfl) (Classical.byContradiction q85)
                                have q87 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q86 2
                                have q88 := Tropic.spot_intro q4 q21 14 (Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s)) 25 rfl rfl
                                have q89 := Tropic.Op.leSub q4 (HB.b (Slot.I s)) (2 * Slot.a s)
                                have q90 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (HB.b (Slot.I s)) (2 * Slot.a s))) q89 (b_le s)
                                have q91 := Tropic.Lin.plus _ _ _ _ _ q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q88 q90)
                                have q99 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) (Tropic.Op.subRow q4 q17 q6)
                                have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzNeg q4 q21 _ (@Tropic.Lin.radd q4 q21 _ _ (@Tropic.spot_intro q4 q21 15 _ 25 rfl rfl) q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ q53
                                  (@Tropic.Op.subRow q4 _ q6)))
                                have q103 := fun (q101 : ¬Tropic.Good q4 true false q17) => @Iff.mp (0 < q20) (¬Tropic.Good q4 true true q20) (Tropic.Op.ltNot q4 q41 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                  (Tropic.Step.inv_good q4 q20 q17 rfl true true) (@Tropic.Step.sign_cover q4 q17 q101))
                                have q104 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) (Classical.byContradiction q103)
                                have q105 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q100) (Tropic.Pack.spot (Nat.pow 25 7)) q104
                                have q125 := fun (q123 : ¬Tropic.Good q4 true false q14) => Tropic.Op.scalePos _ _ _ _ q28 (Tropic.Step.sign_cover _ _ q123)
                                have q126 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) (Classical.byContradiction q125)
                                have q127 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 3)) q126 2
                                have q128 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14))) (@Tropic.Lin.ofGood q4 q21 _ q16 _ _ _ q88 q90) _ q127
                                have q132 := fun (q130 : Tropic.Good q4 true true q16) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q4 q7 q6) (And.left (gaps_slotCap q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q4 q6 q7) q130)
                                have q148 := fun (q1 : ¬Live q2 s) => have q138 := (fun (q39 : Tropic.Cmp q4 q9 q6 q16) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.weak q4 q21 _ q9 q6 _
                                  (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (@Tropic.Mag.twoMark q4 _)) :); have q76 := (Tropic.Mag.plus _ _ _ _ q75 _
                                  (@Tropic.Mag.weak q4 q21 _ q9 q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8) (Tropic.Mag.twoMark q4
                                  (Scale.v q5.u))) :); have q118 := (fun (q52 : Tropic.Promo q4 false q16 q18) => have q63 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) _ _
                                  (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q52) q62 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q79 := (fun (q71 : Tropic.Cmp q4 q9 q18 q17) =>
                                  have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q4 q21 _ _ q63 _ (@Tropic.Mag.weak q4 q21 _ q9 q18 _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) q17 _
                                  (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) q71 (@Tropic.Step.cmp_link q4 q9 q16 q18 (Tropic.Step.promo_cmp _ _ _ _ q52) q62) (Tropic.Mag.twoMark q4 (Scale.v q5.u)))) :);
                                  have q78 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q8 q11 _ q77 (@Tropic.checked q4 q21 _ 25 rfl rfl) :);
                                  (Tropic.Mag.finish _ _ q78 :) :); have q80 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 7 q17 25 rfl rfl) q79 :); have q81 := (Tropic.Lin.plus _ _ _ _ _
                                  (Tropic.Lin.ofZero _ _ true q18 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q80 :); have q94 := (fun (q64 : ¬Tropic.Promo q4 false q18 q19) => have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                  (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) q64 :); have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) q82 _ q91 :); (Tropic.Lin.finish q4 q21 true q18 false (Tropic.Pack.spot
                                  (Nat.pow 25 8)) (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8))
                                  (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                  (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11))
                                  (Tropic.Pack.spot (Nat.pow 25 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1)
                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13))) (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 25 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 25 11)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 14)))))) (Tropic.Lin.plus _ _ _ _ _ q81 _ q92) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q52) :) :);
                                  have q95 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q94) :); have q96 := (Tropic.Step.cmp_link _ q9 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52) q62 :);
                                  have q97 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) q95 q96 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q109 := (fun
                                  (q106 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Slot.t s) q6)) => have q107 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q17 q6) (@Tropic.Step.sign_cover q4 q19
                                  (@Tropic.Step.promo_sign q4 q18 q19 _ (Classical.byContradiction q94)))) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 _ q106)) :); have q108 := (And.intro (@Iff.mpr _ _
                                  (@Tropic.Op.leSub q4 _ q6) (@Tropic.Step.sign_cover q4 q18 (Tropic.Step.promo_sign _ _ _ _ q52))) q107 :); (q1 q108 :) :); have q110 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _
                                  (@Tropic.spot_intro q4 q21 15 _ 25 rfl rfl) (Classical.byContradiction q109) :); have q112 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q94) :); have q114 := (fun
                                  (q98 : ¬Tropic.Cmp q4 q9 q19 (Slot.t s)) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q53 q98) (Tropic.Pack.spot
                                  (Nat.pow 25 15)) q110 :); (Tropic.Lin.finish q4 q21 true q19 false (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 15)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16)))))) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.plus
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 16))) (Tropic.Pack.spot (Nat.pow 25 15)))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q111) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q112 :) :);
                                  have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 10 q19 25 rfl rfl) _ _ q53 (Classical.byContradiction q114) (Tropic.Step.cmp_link _ q9 _ _ q95 q96) (Tropic.Mag.twoMark q4
                                  (Scale.v q5.u)) :); have q116 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q97 _ q115) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) _ _
                                  (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q8 q11 _ (Tropic.Mag.plus _ _ _ _ q58 _ q116) (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q117 :) :);
                                  have q119 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q21 8 q18 25 rfl rfl) q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.spot (Nat.pow 25 8)) q119 :); have q134 := (fun
                                  (q47 : ¬Tropic.Cmp q4 q9 q16 q20) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) q47 :); have q122 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 25 12))) q121 2 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q122 _ q128) :); (Tropic.Lin.finish q4 q21 true q16 true (Tropic.Pack.spot
                                  (Nat.pow 25 6)) (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 13)) 1)
                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 12)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 14)) (Tropic.Pack.spot (Nat.pow 25 13)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 25 0)) 1))))))) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                  (Tropic.Pack.spot (Nat.pow 25 14))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2)))) q129 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) q132 :) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
                                  (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 12 q20 25 rfl rfl) (Classical.byContradiction q134) q62 (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :);
                                  have q136 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q21 _ q9 q6 _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q16 _ (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q39 (@Tropic.Step.cmp_z q4 _ q6 q7 q8)
                                  (@Tropic.Mag.twoMark q4 _)) _ q135 :); have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q21 0 q7 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) q8 q11 _
                                  (Tropic.Mag.plus _ _ _ _ q46 _ q136) (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q137 :) :); have q139 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                  (Tropic.spot_intro q4 q21 6 q16 25 rfl rfl) q138 :); have q144 := (fun (q37 : ¬Tropic.Cmp q4 q9 q6 q14) => have q140 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                  (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) q37 :); have q141 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q140 2 :); have q142 := (Tropic.Lin.plus _ _ _ _
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q139 _ q141 :); (Tropic.Lin.finish q4 q21 false q6 true (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus
                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 3)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 0)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) 2))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q142) 0 (@Tropic.checked q4 q21 _ 25 rfl rfl) (@Tropic.Step.cmp_z q4 _ q6 q7 q8) :) :);
                                  have q145 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q21 1 q6 25 rfl rfl) _ _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) (Classical.byContradiction q144) (@Tropic.Step.cmp_z q4 _ q6 q7 q8)
                                  (Tropic.Mag.twoMark q4 (Scale.v q5.u)) :); have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 q21 _ q9 q14 _ (Tropic.spot_intro q4 q21 3 q14 25 rfl rfl) _ _ q35 q31 q34
                                  (@Tropic.Mag.twoMark q4 _)) _ q145 :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) q8 q11 _
                                  (Tropic.Mag.plus _ _ _ _ q36 _ q146) (@Tropic.checked q4 q21 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :)
                                exact Classical.byContradiction q148)) he hc
  · intro e hm' hn'
    exact z.via_dyad hs (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := z.toSettings
                             let q3 := q2.u
                             let q4 := Slot.mu s - x + y
                             have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                             let q7 := Tropic.Step.two q6
                             let q8 := Tropic.Step.one q6
                             have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Scale.v q2.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                             have q10 := Tropic.Step.cmp_link q6 (Scale.v q2.sharp) (Scale.v q2.G) q8 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q9)
                             let q12 := HB.ell (Slot.I s)
                             have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                             let q14 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q4) fun h => y)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                                                                Slot.mu s - x) fun h => x) (Tropic.fork q6 5 (fun h => Slot.t s * Slot.ell s) fun h => Slot.t s))) (Tropic.fork q6 9 (Tropic.fork q6 7 (fun h => q12) (Tropic.fork q6 8
                               (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)) (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Op.sub q6 q8 q12) fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) (Tropic.fork q6 12
                               (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))))) }
                             have q15 := Tropic.spot_intro q6 q14 3 (Slot.mu s - x) 23 rfl rfl
                             have q16 := Tropic.spot_intro q6 q14 5 (Slot.t s * Slot.ell s) 23 rfl rfl
                             have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 4 x 23 rfl rfl) _ _ q16 (Tropic.Op.subRow q6 (Slot.t s * Slot.ell s) x)
                             have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q6 q14 2 y 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) rfl
                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q18
                             let q22 := Tropic.Step.zero q6
                             have q24 := fun (q21 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q22 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6
                               (Slot.t s) true q21)
                             have q27 := fun (q25 : Tropic.Good q6 false false q12) => @Iff.mp (0 < q12) (¬Tropic.Good q6 true true q12) (Tropic.Op.ltNot q6 q22 q12) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q12 true q25)
                             have q28 := Tropic.Step.prod_nz q6 (Slot.t s) q12 (Slot.t s * Slot.ell s) rfl q24 q27
                             have q29 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q14 6 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 7 q12 23 rfl rfl) _ _ q16 rfl q28
                             let q30 := Scale.v q3
                             have q31 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 6 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) (@And.right _ _ (@And.right _ _ hs)) q24 (Tropic.Mag.rootMark q6 q30)
                             have q32 := Tropic.Mag.ofUnit _ _ q30 _ q29
                             have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ (@Tropic.Mag.negUnit q6 q14 _ (@Tropic.Mag.ofOne q6 q14 _ (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q32 _ q31)
                             have q34 := Tropic.spot_intro q6 q14 8 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                             have q36 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q14 9 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                             have q37 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) q12 _ (Tropic.spot_intro q6 q14 7 q12 23 rfl rfl) q8 _
                               (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q12))) 2
                             have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 11 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 9 2 23 rfl rfl) _ _
                               (@Tropic.spot_intro q6 q14 12 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 13 _ 23 rfl rfl) _ _ q34 _ _ (@Tropic.spot_intro q6 q14 12 _ 23 rfl rfl)
                               (@Tropic.Op.subRow q6 _ _))
                             have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37) _ q38
                             have q42 := fun (q40 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q12)) => @Iff.mp (q12 < 1) _ (Tropic.Op.ltNot q6 q12 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q12)
                               (@Tropic.Step.sign_cover q6 _ q40))
                             have q43 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q6 q14 10 _ 23 rfl rfl) (Classical.byContradiction q42)
                             have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q43 2
                             have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q39) _ q44
                             have q46 := Tropic.spot_intro q6 q14 11 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                             have q47 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                             have q48 := Tropic.spot_intro q6 q14 13 (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                             have q49 := Tropic.Op.eqSub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                             have q50 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q49 rfl
                             have q51 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ q48 (Tropic.Step.of_zero _ _ true q50)
                             have q55 := fun (q35 : ¬Tropic.Promo q6 true q12 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))
                               (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q34 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 11))
                               (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q46 q47) _ q52 :); (Tropic.Lin.finish q6 q14 true q12 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q6 q14 7 q12 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                        (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                                                                        (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 12)))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 23 12)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 10)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13)))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q53) 1
                                                                                        (@Tropic.checked q6 q14 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q22 q12) (HB.ell_pos (Slot.I s))) :)
                             have q56 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q55)
                             have q57 := Tropic.Mag.weak _ _ _ q7 _ _ q34 _ _ (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1)) (Tropic.Step.cmp_link _ q7 _ _ q56 q27)
                               (Tropic.Mag.twoMark q6 q30)
                             have q76 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))) 23 rfl rfl
                             have q78 := fun (q1 : ¬Scale.Mod q3 q4) => have q60 := (fun (q20 : Tropic.Cmp q6 q7 q4 (Slot.t s * Slot.ell s)) => have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q6 q14 q30 _
                               (@Tropic.Mag.weak q6 q14 q30 q7 q12 _ (Tropic.spot_intro q6 q14 7 q12 23 rfl rfl) _ _ q34 q56 q27 (Tropic.Mag.twoMark q6 q30)) _ (@Tropic.Mag.weak q6 q14 q30 q7 q4 _
                               (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) _ _ q16 q20 (@Tropic.Step.cmp_z q6 q30 q4 q8 q1) (Tropic.Mag.twoMark q6 q30))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q33 _ q58) (@Tropic.checked q6 q14 _ 23 rfl rfl) :);
                               (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.plus q6 q14 false q4 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
                               (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Lin.ofZero _ _ false q4 _ q19) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q60) :); have q67 := (fun
                               (q62 : Tropic.Cmp q6 q7 q4 x) => have q63 := (Tropic.Step.cmp_link _ _ _ _ q62 (Tropic.Step.cmp_z q6 q30 q4 q8 q1) :); have q64 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 x 23 rfl rfl) _ _
                               (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) hx q63 (Tropic.Mag.rootMark q6 q30) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) _ _
                               (Tropic.spot_intro q6 q14 4 x 23 rfl rfl) q62 (Tropic.Step.cmp_z q6 q30 q4 q8 q1) (Tropic.Mag.twoMark q6 q30) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) _ _
                               (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q64 _ q65) (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :) :);
                               have q68 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 4 x 23 rfl rfl) q67 :); have q72 := (fun (q11 : ¬Tropic.Cmp q6 q7 q4 y) => have q69 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                               (Tropic.spot_intro q6 q14 2 y 23 rfl rfl) q11 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q68 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q69 :);
                               (Tropic.Lin.finish q6 q14 false q4 true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q6 _ 1 q4 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q70) 0 (@Tropic.checked q6 q14 _ 23 rfl rfl) (Tropic.Step.cmp_z q6 q30 q4 q8 q1) :) :);
                               have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z q6 q30 q4 q8 q1) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 2 y 23 rfl rfl) _ _
                               (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) hy q73 (Tropic.Mag.rootMark q6 q30) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) _ _
                               (Tropic.spot_intro q6 q14 2 y 23 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z q6 q30 q4 q8 q1) (Tropic.Mag.twoMark q6 q30) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _
                               (Tropic.spot_intro q6 q14 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q4 23 rfl rfl) q1 q10 _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) q76 :); (Tropic.Mag.finish _ _ q77 :)
                             exact Classical.byContradiction q78)) hm' hn' ha hc (by (set_option backward.isDefEq.respectTransparency false in
                                                                                      let q2 := z.toParams
                                                                                      let q3 := q2.toSettings
                                                                                      let q4 := Scale.v q3.u
                                                                                      let q5 := htB q2 A
                                                                                      let q6 := Slot.mu s + q5
                                                                                      let q7 := q6 - (Slot.mu s - x + y)
                                                                                      let q8 := max q7 0
                                                                                      have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                      let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                      let q11 := Tropic.Op.sub q10 q8 (Tropic.Step.zero q10)
                                                                                      let q12 := Tropic.Step.one q10
                                                                                      let q13 : (Tropic.Basis q10) := { base := 33, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q11) fun h =>
                                                                                                                          Tropic.Step.zero q10) (Tropic.fork q10 2 (fun h => q8) fun h => max (x + q5 - y) 0)) (Tropic.fork q10 5
                                                                                                                          (Tropic.fork q10 4 (fun h => q12) fun h => Slot.t s * Slot.ell s) (Tropic.fork q10 6 (fun h => q5) fun h => q6)))
                                                                                                                          (Tropic.fork q10 11 (Tropic.fork q10 9 (Tropic.fork q10 8 (fun h => Slot.mu s - x) fun h => x) (Tropic.fork q10 10
                                                                                        (fun h => y) fun h => Slot.mu s - x + y)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h => q7) fun h => Tropic.Op.sub q10 q8 q7) (Tropic.fork q10 14
                                                                                        (fun h => x + q5) (Tropic.fork q10 15 (fun h => x + q5 - y) fun h => Tropic.Op.sub q10 (max (x + q5 - y) 0) (x + q5 - y))))) }
                                                                                      have q14 := Tropic.spot_intro q10 q13 1 (Tropic.Step.zero q10) 33 rfl rfl
                                                                                      have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl)
                                                                                        (Tropic.Op.subRow q10 q8 (Tropic.Step.zero q10))
                                                                                      have q16 := Tropic.Lin.ofZero _ _ false q8 _ (Tropic.Lin.rzNeg _ _ _ q15)
                                                                                      let q18 := Tropic.Step.two q10
                                                                                      have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q13 _ (@Tropic.Lin.radd q10 q13 _ _ (@Tropic.spot_intro q10 q13 8 _ 33 rfl rfl) y _
                                                                                        (@Tropic.spot_intro q10 q13 10 y 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 11 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q10 q13 _
                                                                                        (@Tropic.Lin.radd q10 q13 q7 _ (@Tropic.spot_intro q10 q13 12 q7 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 11 _ 33 rfl rfl) q6 _
                                                                                        (@Tropic.spot_intro q10 q13 7 q6 33 rfl rfl) (@Tropic.Op.subRow q10 q6 _)))
                                                                                      have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q13 _ (@Tropic.Lin.radd q10 q13 _ _ (@Tropic.spot_intro q10 q13 5 _ 33 rfl rfl) q5 _
                                                                                        (@Tropic.spot_intro q10 q13 6 q5 33 rfl rfl) q6 _ (@Tropic.spot_intro q10 q13 7 q6 33 rfl rfl) rfl) _ (@Tropic.Lin.radd q10 q13 _ _
                                                                                        (@Tropic.spot_intro q10 q13 8 _ 33 rfl rfl) x _ (@Tropic.spot_intro q10 q13 9 x 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 5 _ 33 rfl rfl)
                                                                                        (@Tropic.Op.subRow q10 _ x))) _ q20
                                                                                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q13 _ _ (@Tropic.spot_intro q10 q13 15 _ 33 rfl rfl) y _
                                                                                        (@Tropic.spot_intro q10 q13 10 y 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 14 _ 33 rfl rfl) (@Tropic.Op.subRow q10 _ y)) _
                                                                                        (@Tropic.Lin.rzNeg q10 q13 _ (@Tropic.Lin.radd q10 q13 _ _ (@Tropic.spot_intro q10 q13 16 _ 33 rfl rfl) _ _
                                                                                        (@Tropic.spot_intro q10 q13 15 _ 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 3 _ 33 rfl rfl) (@Tropic.Op.subRow q10 _ _)))
                                                                                      have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q13 _ (@Tropic.Lin.radd q10 q13 x _ (@Tropic.spot_intro q10 q13 9 x 33 rfl rfl) q5 _
                                                                                        (@Tropic.spot_intro q10 q13 6 q5 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 14 _ 33 rfl rfl) rfl)) _ q22
                                                                                      have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q13 _ (@Tropic.Lin.radd q10 q13 _ _ (@Tropic.spot_intro q10 q13 13 _ 33 rfl rfl) q7 _
                                                                                        (@Tropic.spot_intro q10 q13 12 q7 33 rfl rfl) q8 _ (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl) (@Tropic.Op.subRow q10 q8 q7)) _
                                                                                        (Tropic.Lin.rzNeg _ _ _ q15)) _ q23
                                                                                      have q25 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                                                                                      have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q10)
                                                                                      have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q14 (Tropic.Step.of_zero _ _ false q26)
                                                                                      have q28 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.spot (Nat.pow 33 1)) q27
                                                                                      have q35 := @Iff.mp _ (¬Tropic.Cmp q10 q18 (Scale.v q3.G) q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                                      have q36 := Tropic.Step.cmp_link q10 (Scale.v q3.sharp) (Scale.v q3.G) q12 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q35)
                                                                                      have q43 := Tropic.Lin.ofGood _ _ true q11 false _ _ (@Tropic.spot_intro q10 q13 16 _ 33 rfl rfl) (@Tropic.Op.maxX q10 _ _)
                                                                                      have q65 := fun (q1 : ¬AlmostLE q4 q6 (Slot.mu s - x + y)) => have q34 := (fun (q33 : ¬Tropic.Cmp q10 q4 q12 q8) => q1 (@Iff.mpr _ _
                                                                                        (@Iff.refl _) q33) :); have q37 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q36 :); have q39 := (fun
                                                                                        (q29 : ¬Tropic.Good q10 false false (Tropic.Op.sub q10 q8 q7)) => have q30 := (Tropic.Op.maxComp q10 q7 (Tropic.Step.zero q10) q29 :);
                                                                                        have q31 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) q30 :); have q32 := (Tropic.Lin.plus _ _ _ _
                                                                                        (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 33 0)) q31 :);
                                                                                        (Tropic.Lin.finish q10 q13 false q8 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q16 _ q32) 0 (@Tropic.checked q10 q13 _ 33 rfl rfl) q37 :) :); have q40 := (Tropic.Step.of_zero _ _ true
                                                                                        (Classical.byContradiction q39) :); have q41 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q10 q13 13 _ 33 rfl rfl) q40 :); have q51 := (fun
                                                                                        (q46 : Tropic.Good q10 true true q11) => have q47 := (Tropic.Step.sign_zero _ q11 (Tropic.Op.maxY q10 q7 (Tropic.Step.zero q10)) q46 :);
                                                                                        have q48 := (Tropic.Lin.ofGood _ _ false q8 false _ _ (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _
                                                                                        (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Lin.ofGood _ _ false q8 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 33 0)) q48 :);
                                                                                        (Tropic.Lin.finish q10 q13 false q8 false (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q16 _ q49) 0 (@Tropic.checked q10 q13 _ 33 rfl rfl) q37 :) :); have q53 := (fun (q19 : ¬Tropic.Promo q10 true q11 (max
                                                                                        (x + q5 - y) 0)) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q13 3 _ 33 rfl rfl) q19 :);
                                                                                        have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q42 (Tropic.Pack.spot (Nat.pow 33 16)) q43 :);
                                                                                        have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))) q41 _ q44 :); (Tropic.Lin.finish q10 q13 true q11 true
                                                                                        (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 9)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 12)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                        (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 15)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 16)) (Tropic.Pack.spot
                                                                                        (Nat.pow 33 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))))))))) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 33 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.spot (Nat.pow 33 16)))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q28 _ q45) 0 (@Tropic.checked q10 q13 _ 33 rfl rfl) q51 :) :); have q54 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                        (Classical.byContradiction q53) :); have q57 := (fun (q55 : Tropic.Good q10 false false q11) => Tropic.Lin.finish q10 q13 false q8 false
                                                                                        (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0)))) (@Tropic.Lin.plus q10 q13 _ q8 _ q16 _ (@Tropic.Lin.plus q10 q13 _ q8 _
                                                                                        (Tropic.Lin.ofGood _ _ false q8 false _ _ q14 rfl) _ (@Tropic.Lin.ofGood q10 q13 _ q8 _ q11 _ (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) q55))) 0
                                                                                        (@Tropic.checked q10 q13 _ 33 rfl rfl) q37 :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q13 4 q12 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl) (Classical.byContradiction q34) q36 (Tropic.Mag.rootMark q10 q4) :); have q61 := (fun
                                                                                        (q17 : Tropic.Cmp q10 q18 q8 q11) => have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q10 q13 q4 _ (@Tropic.Mag.weak q10 q13 q4 q18 q11 _
                                                                                        (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) _ _ (@Tropic.spot_intro q10 q13 3 _ 33 rfl rfl) q54 q57 (@Tropic.Mag.twoMark q10 q4)) _
                                                                                        (@Tropic.Mag.weak q10 q13 q4 q18 q8 _ (Tropic.spot_intro q10 q13 2 q8 33 rfl rfl) q11 _ (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) q17 q37
                                                                                        (@Tropic.Mag.twoMark q10 q4))) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q13 3 _ 33 rfl rfl) _ _
                                                                                        (Tropic.spot_intro q10 q13 4 q12 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) w) (Tropic.Step.cmp_link _ q18 _ _ q54 q57) _ q59
                                                                                        (@Tropic.checked q10 q13 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                        (Tropic.spot_intro q10 q13 0 q11 33 rfl rfl) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 1))
                                                                                        (Tropic.Lin.ofGood _ _ false q8 false _ _ q14 rfl) (Tropic.Pack.spot (Nat.pow 33 0)) q62 :);
                                                                                        (Tropic.Lin.finish q10 q13 false q8 false (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro _ _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q16 _ q63) 0
                                                                                           (@Tropic.checked q10 q13 _ 33 rfl rfl) q37 :)
                                                                                      exact Classical.byContradiction q65)) (k.twist _ _)

end Station
end OAI.NumberTheory.RankCircuits.Square
