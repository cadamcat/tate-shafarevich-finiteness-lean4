-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Shield.Lane
public import OAI.NumberTheory.RankCircuits.Rectangle.Rates

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Shield
open NSA Growth HX Pas
set_option synthInstance.maxSize 4096

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev can (s : Slot) := t.Y s .canon
abbrev sep (s : Slot) := t.Y s .sep
abbrev change (s : Slot) : t.can s ⟶ₕ t.sep s := z.changeY s t.p .canon .sep

abbrev steps := z.gapBill t.s t.p .sep .canon
abbrev clear := z.vertical t.p (z.powMat t.p t.steps)

abbrev R (s : Slot) : t.sep s ⟶ₕ t.can s := z.fly s t.p .sep .canon t.clear
abbrev walk (s : Slot) : (t.can s).End := z.powY s t.p .canon t.steps

abbrev wall := t.C.range

abbrev late (s : Slot) := (t.sep s).rollIm (z.B / 2)

lemma legal_change : Legal t.change := by unfold change; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_changeY z J) ‹Plot x›) (legal_auto t.p J)) (legal_auto Mode.canon J))
                                            (legal_auto Mode.sep J)
lemma legal_can : Legal t.can := by unfold can; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_y t J) ‹Plot x›) (legal_auto Mode.canon J)
lemma legal_sep : Legal t.sep := by unfold sep; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (legal_y t J) ‹Plot x›) (legal_auto Mode.sep J)
lemma legal_R : Legal t.R := by unfold R; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_fly z J) ‹Plot x›) (legal_auto t.p J)) (legal_auto Mode.sep J)) (legal_auto Mode.canon J))
                                  (legal_auto (clear t) J)
lemma legal_walk : Legal t.walk := by unfold walk; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_powY z J) ‹Plot x›) (legal_auto t.p J)) (legal_auto Mode.canon J)) (legal_auto (steps t) J)

lemma load_steps : z.d.Mod (z.load t.steps) :=
  z.mod_gapBill t.live t.has z.valid_sep z.valid_canon

variable [Pages z]

lemma flies_change (s) : z.Sub s t.p .canon .sep :=
  z.sub_shape Mode.sep.shape_min (by simp) s t.p

section
variable {s : Slot} (h : s ≤ t.s)
include h

lemma flies_R : z.Flies s t.p .sep .canon t.clear :=
  z.flies_res t.live h (z.flies_gapBill ..)

lemma R_change : (t.R s).comp (t.change s) = t.walk s :=
  z.fly_changeY (t.live.mono h) t.has z.valid_canon z.valid_sep z.valid_canon
    (t.flies_R h) (t.flies_change s)

lemma change_v {M} (g : z.k.IntegralAt t.p M) :
    (t.change s).comp (t.vv s .canon M) = (t.vv s .sep M).comp (t.change s) :=
  (z.changeY_fly (t.live.mono h) t.has z.valid_canon z.valid_canon z.valid_sep
    (t.flies_change s) (z.fliesV g ..)).trans
    (z.fly_changeY (t.live.mono h) t.has z.valid_canon z.valid_sep z.valid_sep
      (z.fliesV g ..) (t.flies_change s)).symm

lemma change_lane (A) :
    (t.change s).comp (t.lane s .canon A) = (t.lane s .sep A).comp (t.change s) :=
  t.change_v h ((z.ok_fromInt _).integralAt _)

lemma R_v {M} (g : z.k.IntegralAt t.p M) :
    (t.R s).comp (t.vv s .sep M) = (t.vv s .canon M).comp (t.R s) := by
  unfold R vv Plates.verY
  rw [← z.fly_mul (t.live.mono h) t.has z.valid_sep z.valid_sep z.valid_canon
      (t.flies_R h) (z.fliesV g ..),
    ← z.fly_mul (t.live.mono h) t.has z.valid_sep z.valid_canon z.valid_canon
      (z.fliesV g ..) (t.flies_R h), z.powComm]

lemma R_lane (A) :
    (t.R s).comp (t.lane s .sep A) = (t.lane s .canon A).comp (t.R s) :=
  t.R_v h ((z.ok_fromInt _).integralAt _)

lemma walk_lane (A) :
    (t.walk s).comp (t.lane s .canon A) = (t.lane s .canon A).comp (t.walk s) :=
  z.powY_fly (t.live.mono h) t.has z.valid_canon z.valid_canon (t.flies ..) _

lemma late_range : t.late s ≤ (t.change s).range :=
  le_trans (Obj.rollIm_anti _ (show z.B/10 ≤ z.B/2 by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                                        let q2 := z.toSettings
                                                                        let q3 := q2.G
                                                                        let q4 := q2.bar
                                                                        let q5 := Scale.res q3 q4
                                                                        have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                                        have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                        have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                        let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                        let q11 := Scale.v q3
                                                                        let q12 := Tropic.Step.one q10
                                                                        have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q2.u) q4 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                        let q14 := Scale.v q2.r
                                                                        have q15 := Tropic.Step.cmp_link q10 q14 q4 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                        let q16 := Scale.R.val q5
                                                                        let q17 := q4 - q16
                                                                        let q18 := Scale.v q2.h
                                                                        let q19 := Tropic.Step.cost q10 q18
                                                                        let q20 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q16 (@Scale.R.val q3 10)
                                                                        let q21 := @Tropic.Op.sub q10 q20 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q16 (@Scale.R.val q3 2))
                                                                        let q22 := @Tropic.Basis.mk q10 87 (@Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q17) fun h => q12) (Tropic.fork q10 2 (fun h => q4)
                                                                          (Tropic.fork q10 3 (fun h => q18) fun h => q19))) (@Tropic.fork q10 7 (Tropic.fork q10 5 (fun h => q11) (Tropic.fork q10 6 (fun h => Tropic.Step.cost q10 q11)
                                                                          fun h => q20)) (@Tropic.fork q10 8 (fun h => q16) (@Tropic.fork q10 9 (fun (x27 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                                                          (fixed ℝ)) _ q16 (@Scale.R.val q3 2)) (fun h => q21)))))
                                                                        let q23 := Tropic.Mag.join q10 (Tropic.Mag.join q10 q14 q18) q11
                                                                        have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q23)
                                                                        have q25 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q10 q22 4 q19 87 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q24)
                                                                        have q26 := @Iff.mp _ (¬Tropic.Cmp q10 q14 q18 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                        let q27 := Tropic.Step.two q10
                                                                        have q28 := Tropic.Mag.weak q10 q22 q23 q27 q18 (Tropic.Pack.spot (Nat.pow 87 3)) (Tropic.spot_intro q10 q22 3 q18 87 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 87 4))
                                                                          (Tropic.spot_intro q10 q22 4 q19 87 rfl rfl) (Tropic.Step.cost_lb q10 q18) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q10 q23)
                                                                        have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _ (@Tropic.spot_intro q10 _ 1 q12 87 rfl rfl))) _
                                                                          (Tropic.Mag.plus _ _ _ _ q25 _ q28)
                                                                        have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 1 q12 87 rfl rfl) _ _ (@Tropic.spot_intro q10 _ 3 _ 87 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.right _ _ (@Settings.on_h q2))) q15 _ q29 (@Tropic.checked q10 q22 _ 87 rfl rfl)
                                                                        have q31 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q22 1 q12 87 rfl rfl)
                                                                        have q32 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q22 6 _ 87 rfl rfl) (@Tropic.Mag.rightMark q10 q23 _ q11 (Tropic.Mag.rootMark q10 q23))
                                                                        have q33 := @Iff.mp _ (¬Tropic.Cmp q10 q18 q11 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                        have q34 := Tropic.spot_intro q10 q22 6 (Tropic.Step.cost q10 q11) 87 rfl rfl
                                                                        have q35 := Tropic.Mag.weak _ _ _ q27 _ _ (Tropic.spot_intro q10 q22 5 q11 87 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q10 q11) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                                          (Tropic.Mag.twoMark q10 q23)
                                                                        have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q31) _ (Tropic.Mag.plus _ _ _ _ q32 _ q35)
                                                                        have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q12 87 rfl rfl) _ _ (Tropic.spot_intro q10 q22 5 q11 87 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                          (@And.left _ _ (@Settings.on_h q2))) q15 _ q36 (@Tropic.checked q10 q22 _ 87 rfl rfl)
                                                                        have q38 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q22 2 q4 87 rfl rfl) _ _ (Tropic.spot_intro q10 q22 1 q12 87 rfl rfl) (@And.right _ _
                                                                          (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.leftMark _ _ _ _ q24)
                                                                        have q39 := Tropic.checked q10 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 1))))
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 2))))) 87 rfl rfl
                                                                        have q42 := fun (q8 : ¬Tropic.Cmp q10 q11 q4 q12) => have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q22 1 q12 87 rfl rfl) _ _
                                                                          (Tropic.spot_intro q10 q22 2 q4 87 rfl rfl) q8 q15 _ q38 q39 :); have q41 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q37) q40 :);
                                                                          (Tropic.Mag.finish _ _ q41 :)
                                                                        have q43 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q42)
                                                                        have q44 := @Iff.mp _ (¬Tropic.Cmp q10 q11 q12 q17) (@Iff.refl _) q43
                                                                        let q46 := Tropic.Op.inv q10 10
                                                                        have q47 := Tropic.Op.flipMul q10 q16 q46 q20 (Tropic.Op.divRow q10 q16 10)
                                                                        have q48 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 10)
                                                                        have q49 := Tropic.Lin.rscale q10 q22 q20 (Tropic.Pack.spot (Nat.pow 87 7)) (Tropic.spot_intro q10 q22 7 q20 87 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 87 8))
                                                                          (Tropic.spot_intro q10 q22 8 q16 87 rfl rfl) 10 1 (Tropic.Op.scaleMul q10 q46 q16 q20 10 1 q47 q48)
                                                                        have q50 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro q10 q22 9 _ 87 rfl rfl) _ _ (Tropic.spot_intro q10 q22 8 q16 87 rfl rfl) _ _
                                                                          (@Tropic.Op.scaleMul q10 _ q16 _ 2 1 (@Tropic.Op.flipMul q10 q16 _ _ (@Tropic.Op.divRow q10 q16 _)) (@Tropic.Op.scaleInv q10 _ 0 1 (@Tropic.Op.castRow q10 2)))
                                                                        have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q49) _ (Tropic.Lin.rzTimes _ _ _ q50 5)
                                                                        have q52 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q10 q22 _ (@Tropic.Lin.radd q10 q22 q21 _ (@Tropic.spot_intro q10 q22 10 q21 87 rfl rfl) _ _
                                                                          (@Tropic.spot_intro q10 q22 9 _ 87 rfl rfl) q20 _ (Tropic.spot_intro q10 q22 7 q20 87 rfl rfl) (@Tropic.Op.subRow q10 q20 _))) 10
                                                                        have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzTimes q10 q22 _ (@Tropic.Lin.radd q10 q22 q17 _ (@Tropic.spot_intro q10 q22 0 q17 87 rfl rfl) q16 _
                                                                          (Tropic.spot_intro q10 q22 8 q16 87 rfl rfl) q4 _ (Tropic.spot_intro q10 q22 2 q4 87 rfl rfl) (@Tropic.Op.subRow q10 q4 q16)) 4)
                                                                        have q54 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q53)
                                                                        have q63 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                        have q64 := @Iff.mp (0 < q4) (¬Tropic.Good q10 true true q4) (Tropic.Op.ltNot q10 (Tropic.Step.zero q10) q4) q63
                                                                        have q70 := fun (q1 : ¬q5 / 10 ≤ q5 / 2) => have q57 := (fun (q55 : ¬Tropic.Good q10 true false q21) => q1 (@Iff.mpr _ _ (@RTrop.le q3 _ _) (@Iff.mpr _ _
                                                                          (@Tropic.Op.leSub q10 q20 _) (@Tropic.Step.sign_cover q10 q21 q55))) :); have q58 := (Tropic.Lin.ofGood q10 q22 true q4 false q21 (Tropic.Pack.spot (Nat.pow 87 10))
                                                                          (Tropic.spot_intro q10 q22 10 q21 87 rfl rfl) (Classical.byContradiction q57) :); have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 87 10)) q58 10 :);
                                                                          have q66 := (fun (q45 : ¬Tropic.Promo q10 true q4 q17) => have q60 := (Tropic.Lin.ofNotPromo q10 q22 q4 true q17 (Tropic.Pack.spot (Nat.pow 87 0))
                                                                          (Tropic.spot_intro q10 q22 0 q17 87 rfl rfl) q45 :); have q61 := (Tropic.Lin.times q10 q22 true q4 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0))) q60 4 :);
                                                                          have q62 := (Tropic.Lin.plus q10 q22 true q4 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 10)) 10) q59 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 87 0))) 4) q61 :); (Tropic.Lin.finish q10 q22 true q4 true (Tropic.Pack.spot (Nat.pow 87 2)) (Tropic.spot_intro q10 q22 2 q4 87 rfl rfl) (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 7)) 10) (Tropic.Pack.swap (Tropic.Pack.times
                                                                          (Tropic.Pack.spot (Nat.pow 87 8)) 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 9)) 2) (Tropic.Pack.swap
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 8)) 1))) 5)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.spot (Nat.pow 87 10)) (Tropic.Pack.spot (Nat.pow 87 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 7))))) 10) (Tropic.Pack.times (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 87 0)) (Tropic.Pack.spot (Nat.pow 87 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 2)))) 4))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 87 10)) 10) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 87 0))) 4)))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q54 _ q62) 3 (@Tropic.checked q10 q22 _ 87 rfl rfl) q64 :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _
                                                                          (Classical.byContradiction q66) :); have q68 := (Tropic.Step.cmp_link _ q27 _ _ q67 (Tropic.Step.cmp_z _ _ _ _ q13) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                          (@Tropic.spot_intro _ _ 0 _ 87 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 87 rfl rfl) q44 q68 _ (@Tropic.Mag.plus q10 q22 q11 _ (@Tropic.Mag.strong q10 q22 q11 _ q12 _
                                                                          (Tropic.spot_intro q10 q22 1 q12 87 rfl rfl) q4 _ (Tropic.spot_intro q10 q22 2 q4 87 rfl rfl) q13 q15) _ (@Tropic.Mag.weak q10 q22 q11 q27 q4 _
                                                                          (Tropic.spot_intro q10 q22 2 q4 87 rfl rfl) q17 _ (Tropic.spot_intro q10 q22 0 q17 87 rfl rfl) q67 (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q10 q11)))
                                                                          (@Tropic.checked q10 q22 _ 87 rfl rfl) :); (Tropic.Mag.finish _ _ q69 :)
                                                                        exact Classical.byContradiction q70)))
    (z.change_bar (t.live.mono h) t.has z.valid_canon z.valid_sep (t.flies_change s))

set_option maxHeartbeats 4000000 in
lemma late_R : (t.can s).rollIm (z.B/2) ≤ (t.R s).range := by
  refine le_trans (b := (t.walk s).range) ?_ ?_
  · have hb : z.B/2 = z.G.res (z.bar/2) := by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                                let q2 := z.toSettings
                                                                let q3 := q2.G
                                                                let q4 := q2.bar
                                                                let q5 := Scale.res q3 q4
                                                                have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                let q7 := q5 / 2
                                                                let q8 := q4 / 2
                                                                let q9 := Scale.res q3 q8
                                                                have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                                                let q13 := Scale.v q3
                                                                let q14 := Tropic.Step.one q12
                                                                have q15 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q2.u) q4 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                                let q16 := Scale.v q2.r
                                                                have q17 := Tropic.Step.cmp_link q12 q16 q4 q14 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                let q18 := Scale.R.val q5
                                                                let q19 := q4 - q18
                                                                let q20 := Scale.v q2.h
                                                                let q21 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val q3 2)
                                                                let q22 := Scale.R.val q9
                                                                let q23 := Tropic.Op.sub q12 q21 q22
                                                                let q24 := q8 - q22
                                                                let q25 : (Tropic.Basis q12) := { base := 27, env := Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q19) (Tropic.fork q12 1 (fun h => q14) fun h => q4))
                                                                                                    (Tropic.fork q12 3 (fun h => q20) (Tropic.fork q12 4 (fun h => Tropic.Step.cost q12 q20) fun h => q13))) (Tropic.fork q12 8
                                                                  (Tropic.fork q12 6 (fun h => Tropic.Step.cost q12 q13) (Tropic.fork q12 7 (fun h => q18) fun h => q21)) (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q8) fun h => q23)
                                                                  (Tropic.fork q12 11 (fun h => q22) fun h => q24))) }
                                                                have q26 := Tropic.spot_intro q12 q25 4 (Tropic.Step.cost q12 q20) 27 rfl rfl
                                                                let q27 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q16 q20) q13
                                                                have q28 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q27)
                                                                have q29 := Tropic.Mag.marked _ _ _ _ _ q26 (Tropic.Mag.rightMark _ _ _ _ q28)
                                                                have q30 := @Iff.mp _ (¬Tropic.Cmp q12 q16 q20 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                                let q31 := Tropic.Step.two q12
                                                                have q32 := Tropic.Mag.weak q12 q25 q27 q31 q20 (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q12 q25 3 q20 27 rfl rfl) (Tropic.Step.cost q12 q20) (Tropic.Pack.spot
                                                                  (Nat.pow 27 4)) q26 (Tropic.Step.cost_lb q12 q20) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q12 q27)
                                                                have q33 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q14 27 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q29 _ q32)
                                                                have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 3 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                  (@Settings.on_h q2))) q17 _ q33 (@Tropic.checked q12 q25 _ 27 rfl rfl)
                                                                have q35 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl)
                                                                have q36 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q25 6 _ 27 rfl rfl) (@Tropic.Mag.rightMark q12 q27 _ q13 (Tropic.Mag.rootMark q12 q27))
                                                                have q37 := @Iff.mp _ (¬Tropic.Cmp q12 q20 q13 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                                have q38 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q12 q25 5 q13 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q25 6 _ 27 rfl rfl) (Tropic.Step.cost_lb q12 q13)
                                                                  (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q12 q27)
                                                                have q39 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q35) _ (Tropic.Mag.plus _ _ _ _ q36 _ q38)
                                                                have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 5 q13 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                  (@And.left _ _ (@Settings.on_h q2))) q17 _ q39 (@Tropic.checked q12 q25 _ 27 rfl rfl)
                                                                have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                                  (Tropic.Step.cmp_z _ _ _ _ q15) (Tropic.Mag.leftMark _ _ _ _ q28)
                                                                have q44 := fun (q10 : ¬Tropic.Cmp q12 q13 q4 q14) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) _ _
                                                                  (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) q10 q17 _ q41 (@Tropic.checked q12 q25 _ 27 rfl rfl) :); have q43 := (Tropic.Mag.joinOut _ _ _ _
                                                                  (Tropic.Mag.joinOut _ _ _ _ q34 q40) q42 :); (Tropic.Mag.finish _ _ q43 :)
                                                                have q45 := Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q44)
                                                                have q46 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q19) (@Iff.refl _) q45
                                                                let q59 := Tropic.Op.inv q12 2
                                                                have q60 := Tropic.Op.flipMul q12 q18 q59 q21 (Tropic.Op.divRow q12 q18 2)
                                                                have q61 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                                                have q62 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q60 q61)
                                                                have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) _ _
                                                                  (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) (Tropic.Op.subRow q12 q4 q18)
                                                                have q64 := Tropic.Op.flipMul q12 q4 q59 q8 (Tropic.Op.divRow q12 q4 2)
                                                                have q65 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q64 q61)
                                                                have q66 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzNeg _ _ _ q65)
                                                                have q67 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q66)
                                                                have q75 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzPlus q12 q25 _ (@Tropic.Lin.rzNeg q12 q25 _ q62) _ (@Tropic.Lin.rzPlus q12 q25 _
                                                                  (@Tropic.Lin.rzNeg q12 q25 _ q63) _ q65))
                                                                have q87 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                                have q88 := @Iff.mp (0 < q4) (¬Tropic.Good q12 true true q4) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q4) q87
                                                                have q125 := Tropic.Lin.rzPlus _ _ _ q62 _ (@Tropic.Lin.rzTimes q12 q25 _ (@Tropic.Lin.radd q12 q25 q23 _ (Tropic.spot_intro q12 q25 10 q23 27 rfl rfl) q22 _
                                                                  (@Tropic.spot_intro q12 q25 11 q22 27 rfl rfl) q21 _ (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) (@Tropic.Op.subRow q12 q21 q22)) 2)
                                                                have q126 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q25 _ (@Tropic.Lin.radd q12 q25 q24 _ (Tropic.spot_intro q12 q25 12 q24 27 rfl rfl) q22 _
                                                                  (@Tropic.spot_intro q12 q25 11 q22 27 rfl rfl) q8 _ (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) (@Tropic.Op.subRow q12 q8 q22))) 2
                                                                have q127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q65) _ q126
                                                                have q128 := Tropic.Lin.rzPlus _ _ _ q125 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q127)
                                                                let q135 := Scale.R.val q7
                                                                have q163 := fun (q1 : ¬q7 = q9) => have q132 := (fun (q130 : Tropic.Good q12 false false q23) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q7 q9) (@Iff.mpr _ _
                                                                  (@Tropic.Op.eqSub q12 q21 q22) q130)) :); have q136 := (fun (q134 : q135 = q22) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q7 q9) q134) :); have q137 := (Tropic.Op.impApp _ _
                                                                  (@Scale.R.gap q3 q7 q9) (Iff.mpr (@Iff.refl _) q136) :); have q139 := (fun (q133 : ¬Tropic.Cmp q12 q13 q14 q23) => @Iff.mp _ (¬¬Grow q13 1 (q135 - q22)) (@Iff.refl _) q137
                                                                  (@Iff.mpr _ _ (@Iff.refl _) q133) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 10 q23 27 rfl rfl)
                                                                  (Classical.byContradiction q139) q17 (Tropic.Mag.rootMark q12 q13) :); have q153 := (fun (q48 : Tropic.Promo q12 true q4 q18) => have q51 := (Tropic.Step.cmp_link _ q31 _ _
                                                                  (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.cmp_z _ _ _ _ q15) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) _ _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) (@Scale.R.mod q3 q5) q51 (Tropic.Mag.rootMark q12 q13) :); have q53 := (Tropic.Mag.weak _ _ _ q31 _ _
                                                                  (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                  (Tropic.Mag.twoMark q12 q13) :); have q55 := (fun (q50 : ¬Tropic.Cmp q12 q13 q4 q14) => have q54 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) q50 q17 _ (Tropic.Mag.plus _ _ _ _ q52 _ q53)
                                                                  (@Tropic.checked q12 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q54 :) :); have q56 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q55) :);
                                                                  have q57 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q19) (@Iff.refl _) q56 :); have q71 := (fun (q69 : ¬Tropic.Promo q12 true q18 q21) => Tropic.Lin.finish q12 q25 true q18 true
                                                                  (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)
                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2))
                                                                  (@Tropic.Lin.plus q12 q25 _ q18 _ (@Tropic.Lin.ofZero q12 q25 _ q18 _ q62) _ (@Tropic.Lin.times q12 q25 _ q18 _ (@Tropic.Lin.ofNotPromo q12 q25 q18 _ q21 _
                                                                  (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) q69) 2)) 0 (@Tropic.checked q12 q25 _ 27 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q48) :);
                                                                  have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) _ _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) (@Scale.R.mod q3 q7) (Tropic.Step.cmp_link _ q31 _ _ q72 q51) (Tropic.Mag.rootMark q12 q13) :); have q99 := (fun
                                                                  (q76 : Tropic.Promo q12 false q21 q19) => have q82 := (Tropic.Step.sign_cover _ _ (Tropic.Step.promo_sign _ _ _ _ q76) :); have q83 := (fun
                                                                  (q81 : Tropic.Promo q12 true q4 q19) => Tropic.Step.promo_sign _ _ _ _ q81 q82 :); have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q83 :); have q90 := (fun (q78 : ¬Tropic.Promo q12 true q4 q21) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) q78 :); have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q79 2 :);
                                                                  have q85 := (Tropic.Lin.plus _ _ _ _ _ q80 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ _
                                                                  (@Tropic.Lin.ofZero q12 q25 _ q4 _ (@Tropic.Lin.rzPlus q12 q25 _ q62 _ q63)) _ q85 :); (Tropic.Lin.finish q12 q25 true q4 true (Tropic.Pack.spot (Nat.pow 27 2))
                                                                  (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap
                                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7)))
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 27 0))))) q86 0 (@Tropic.checked q12 q25 _ 27 rfl rfl) q88 :) :); have q91 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90) :);
                                                                  have q92 := (Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) q91 (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                  (Tropic.Mag.twoMark q12 q13) :); have q94 := (fun (q77 : ¬Tropic.Cmp q12 q13 q4 q14) => have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) q77 q17 _ (Tropic.Mag.plus _ _ _ _ q73 _ q92)
                                                                  (@Tropic.checked q12 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :); have q95 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q94) :);
                                                                  have q96 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q19) (@Iff.refl _) q95 :); have q97 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q76)
                                                                  (Tropic.Step.cmp_link _ q31 _ _ q72 q51) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) _ _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q96 q97 _ (@Tropic.Mag.plus q12 q25 q13 _ (@Tropic.Mag.strong q12 q25 q13 _ q14 _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q4 _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) q15 q17) _ (@Tropic.Mag.plus q12 q25 q13 _ q92 _
                                                                  (@Tropic.Mag.weak q12 q25 q13 q31 q21 _ (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) q19 _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q76)
                                                                  (Tropic.Step.cmp_link _ q31 _ _ q72 q51) (Tropic.Mag.twoMark q12 q13)))) (@Tropic.checked q12 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :);
                                                                  have q100 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q99 :); have q104 := (Tropic.Step.promo_sign _ _ _ _
                                                                  (Classical.byContradiction q71) :); have q106 := (fun (q74 : ¬Tropic.Promo q12 true q21 q8) => have q101 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) q74 :); have q102 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q101 2 :);
                                                                  have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 0)) q100 _ q102 :); (Tropic.Lin.finish q12 q25 true q21 true (Tropic.Pack.spot (Nat.pow 27 8))
                                                                  (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)
                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                  (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                  (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.times
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2))) (Tropic.Lin.plus _ _ _ _ _ q75 _ q103) 1 (@Tropic.checked q12 q25 _ 27 rfl rfl) q104 :) :);
                                                                  have q107 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q106) :); have q108 := (Tropic.Step.cmp_link _ q31 _ _ q107
                                                                  (Tropic.Step.cmp_link _ q31 _ _ q72 q51) :); have q116 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q106) :); have q121 := (fun
                                                                  (q49 : ¬Tropic.Cmp q12 q13 q8 q14) => have q111 := (fun (q68 : Tropic.Cmp q12 q31 q8 q21) => have q109 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) q68 q108 (Tropic.Mag.twoMark q12 q13) :);
                                                                  have q110 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) q49 q17 _
                                                                  (Tropic.Mag.plus _ _ _ _ q73 _ q109) (@Tropic.checked q12 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q110 :) :); have q112 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                  (Tropic.spot_intro q12 q25 8 q21 27 rfl rfl) q111 :); have q113 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q112 2 :); have q118 := (fun
                                                                  (q58 : ¬Tropic.Promo q12 true q8 q19) => have q114 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q58 :);
                                                                  have q115 := (Tropic.Lin.plus _ _ _ _ _ q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q114 :); (Tropic.Lin.finish q12 q25 true q8 true (Tropic.Pack.spot
                                                                  (Nat.pow 27 9)) (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2)
                                                                  (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                                                  (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                  (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 27 8))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Lin.plus _ _ _ _ _ q67 _ q115) 1 (@Tropic.checked q12 q25 _ 27 rfl rfl) q116 :) :);
                                                                  have q119 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                  (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q57 (Tropic.Step.cmp_link _ q31 _ _ q119 q108) _ (@Tropic.Mag.plus q12 q25 q13 _
                                                                  (@Tropic.Mag.strong q12 q25 q13 q13 q14 _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q8 _ (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) q49 q17) _
                                                                  (@Tropic.Mag.weak q12 q25 q13 q31 q8 _ (Tropic.spot_intro q12 q25 9 q8 27 rfl rfl) q19 _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q119 q108 (Tropic.Mag.twoMark q12 q13)))
                                                                  (@Tropic.checked q12 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8)
                                                                  (Classical.byContradiction q121) :); have q123 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q24) (@Iff.refl _) q122 :); have q143 := (fun (q129 : Tropic.Cmp q12 q31 q23 q19) =>
                                                                  have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q25 10 q23 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q129 q132
                                                                  (Tropic.Mag.twoMark q12 q13) :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) _ _
                                                                  (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q57 (Tropic.Step.cmp_link _ _ _ _ q129 q132) _ (Tropic.Mag.plus _ _ _ _ q140 _ q141) (@Tropic.checked q12 q25 _ 27 rfl rfl) :);
                                                                  (Tropic.Mag.finish _ _ q142 :) :); have q144 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q143 :); have q150 := (fun
                                                                  (q124 : ¬Tropic.Cmp q12 q31 q23 q24) => have q145 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q25 12 q24 27 rfl rfl) q124 :);
                                                                  have q146 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q145 2 :); have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 27 0))) q144 _ q146 :); have q148 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q23 _ q128) _ q147 :); (Tropic.Lin.finish q12 q25 false q23 false
                                                                  (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q12 q25 10 q23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                  (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 2)) 1))))
                                                                  (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 27 9))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                  (Nat.pow 27 12)) 2))) q148 1 (@Tropic.checked q12 q25 _ 27 rfl rfl) q132 :) :); have q151 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q150) q132 :);
                                                                  have q152 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q25 12 q24 27 rfl rfl) _ _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q123 q151 _
                                                                  (@Tropic.Mag.plus q12 q25 q13 _ q140 _ (@Tropic.Mag.weak q12 q25 q13 q31 q23 _ (Tropic.spot_intro q12 q25 10 q23 27 rfl rfl) q24 _
                                                                  (Tropic.spot_intro q12 q25 12 q24 27 rfl rfl) (Classical.byContradiction q150) q132 (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q25 _ 27 rfl rfl) :);
                                                                  (Tropic.Mag.finish _ _ q152 :) :); have q154 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) q153 :); have q159 := (fun
                                                                  (q47 : ¬Tropic.Promo q12 true q4 q19) => have q155 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q47 :);
                                                                  have q156 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q154 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q155 :);
                                                                  have q157 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q25 _ q4 _ (@Tropic.Lin.radd q12 q25 q19 _ (@Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q18 _
                                                                  (@Tropic.spot_intro q12 q25 7 q18 27 rfl rfl) q4 _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) (@Tropic.Op.subRow q12 q4 q18))) _ q156 :);
                                                                  (Tropic.Lin.finish q12 q25 true q4 true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) q157 0 (@Tropic.checked q12 q25 _ 27 rfl rfl) q88 :) :);
                                                                  have q160 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q159) :); have q161 := (Tropic.Step.cmp_link _ q31 _ _ q160 (Tropic.Step.cmp_z _ _ _ _ q15) :);
                                                                  have q162 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q46 q161 _ (@Tropic.Mag.plus q12 q25 q13 _
                                                                  (@Tropic.Mag.strong q12 q25 q13 _ q14 _ (Tropic.spot_intro q12 q25 1 q14 27 rfl rfl) q4 _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) q15 q17) _
                                                                  (@Tropic.Mag.weak q12 q25 q13 q31 q4 _ (Tropic.spot_intro q12 q25 2 q4 27 rfl rfl) q19 _ (Tropic.spot_intro q12 q25 0 q19 27 rfl rfl) q160 (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                  (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q25 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q162 :)
                                                                exact Classical.byContradiction q163)
    rw [hb]
    have hs := t.live.mono h
    have hp := t.has
    apply z.le_powY_range hs hp z.valid_canon (by (set_option backward.isDefEq.respectTransparency false in
                                                   let q2 := z.toSettings
                                                   let q3 := q2.G
                                                   let q4 := q2.bar
                                                   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q6 := q4 / 2
                                                   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                   let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                   let q9 := Tropic.Step.one q8
                                                   have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d z.toParams)) q4 q9) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))
                                                   let q11 := Scale.v q2.r
                                                   have q12 := Tropic.Step.cmp_link q8 q11 q4 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                   let q13 := Scale.v q2.h
                                                   let q14 := Scale.v q3
                                                   let q15 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q6) fun h => q4)) (Tropic.fork q8 4 (Tropic.fork q8 3
                                                     (fun h => q13) fun h => Tropic.Step.cost q8 q13) (Tropic.fork q8 5 (fun h => q14) fun h => Tropic.Step.cost q8 q14)) }
                                                   let q16 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q11) q13
                                                   have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q16)
                                                   have q18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl) (And.right (Settings.on_r q2))
                                                     (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q17)
                                                   let q20 := Tropic.Step.two q8
                                                   have q21 := Tropic.Op.flipMul q8 q4 (Tropic.Op.inv q8 2) q6 (Tropic.Op.divRow q8 q4 2)
                                                   have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                   have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q21 q22)
                                                   have q24 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q23)
                                                   have q30 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                   have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl)
                                                   have q33 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q15 4 _ 7 rfl rfl) (@Tropic.Mag.rightMark q8 q16 _ q13 (Tropic.Mag.rootMark q8 q16))
                                                   have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q11 q13 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                   have q35 := Tropic.spot_intro q8 q15 4 (Tropic.Step.cost q8 q13) 7 rfl rfl
                                                   have q36 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q8 q15 3 q13 7 rfl rfl) _ _ q35 (Tropic.Step.cost_lb q8 q13) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q8 q16)
                                                   have q37 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q32) _ (Tropic.Mag.plus _ _ _ _ q33 _ q36)
                                                   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 3 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                     (@Settings.on_h q2))) q12 _ q37 (@Tropic.checked q8 q15 _ 7 rfl rfl)
                                                   have q39 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q15 6 _ 7 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q17)
                                                   have q40 := @Iff.mp _ (¬Tropic.Cmp q8 q13 q14 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                   have q41 := Tropic.spot_intro q8 q15 6 (Tropic.Step.cost q8 q14) 7 rfl rfl
                                                   have q42 := Tropic.Mag.weak _ _ _ q20 _ _ (Tropic.spot_intro q8 q15 5 q14 7 rfl rfl) _ _ q41 (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q40) (Tropic.Mag.twoMark q8 q16)
                                                   have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q32) _ (Tropic.Mag.plus _ _ _ _ q39 _ q42)
                                                   have q44 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 5 q14 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                     (@Settings.on_h q2))) q12 _ q43 (@Tropic.checked q8 q15 _ 7 rfl rfl)
                                                   have q46 := fun (q1 : ¬Scale.Mod q3 q6) => have q28 := (fun (q19 : ¬Tropic.Cmp q8 q20 q6 q4) => have q25 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                     (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) q19 :); have q26 := (Tropic.Lin.plus q8 q15 false q6 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2)
                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 2)) 1)))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q25 :); (Tropic.Lin.finish _ _ _ _ true _
                                                     (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) _ q26 1 (@Tropic.checked q8 q15 _ 7 rfl rfl) (Tropic.Step.cmp_z q8 q14 q6 q9 q1) :) :); have q29 := (Tropic.Mag.weak q8 q15 q16 q20 q6
                                                     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) (Classical.byContradiction q28)
                                                     (Tropic.Step.cmp_z q8 q14 q6 q9 q1) (Tropic.Mag.twoMark q8 q16) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl) _ _
                                                     (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q18 _ q29) q30 :); have q45 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q38) q44 :);
                                                     (Tropic.Mag.finish _ _ q45 :)
                                                   exact Classical.byContradiction q46))
    unfold Mode.flag; split <;> (first
                                 | (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 _ _
                                    let q2 := z.toParams
                                    let q3 := q2.toSettings
                                    let q4 := Scale.v q3.sharp
                                    let q5 := Params.fare q2 t.p (hnatCast (steps t)) + Slot.t s * HPrime.log t.p * 0
                                    let q6 := q3.bar
                                    have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q8 := q6 / 2
                                    let q9 := q8 * Slot.a s
                                    have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                    let q13 := (Slot.a s)⁻¹
                                    let q14 := Params.slotCap q2
                                    let q15 := Scale.v q3.u
                                    let q16 := Tropic.Step.one q12
                                    have q17 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q6 q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                    have q18 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q6 q16 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                                    let q19 := Scale.v (Params.d q2)
                                    let q20 := Params.floorWide q2
                                    let q21 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q19 q14) q20) q15
                                    let q22 : (Hy ℝ) := hintCast (hnatCast (steps t))
                                    let q23 := q22 * HPrime.log t.p
                                    let q24 : (Hy ℝ) := hnatCast q3.n
                                    let q25 := q5 - q9
                                    let q26 := max q25 0
                                    let q27 := HB.a (Slot.I s)
                                    let q28 := Tropic.Op.inv q12 2
                                    let q29 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 14 (Tropic.fork q12 6 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => Tropic.Op.sub q12 q13 q14) (Tropic.fork q12 1 (fun h => q14)
                                                                        fun h => q13)) (Tropic.fork q12 4 (Tropic.fork q12 3 (fun h => Slot.t s * HPrime.log t.p * 0) fun h => Slot.t s * HPrime.log t.p) (Tropic.fork q12 5 (fun h =>
                                                                        q23 / q24) fun h => q5))) (Tropic.fork q12 10 (Tropic.fork q12 8 (Tropic.fork q12 7 (fun h => q25) fun h => q9) (Tropic.fork q12 9 (fun h => Tropic.Op.sub q12 q26 q25)
                                                                        fun h => q26)) (Tropic.fork q12 12 (Tropic.fork q12 11 (fun h => Tropic.Op.sub q12 q26 (Tropic.Step.zero q12)) fun h => Tropic.Step.zero q12) (Tropic.fork q12 13
                                                                        (fun h => q8) fun h => q6)))) (Tropic.fork q12 21 (Tropic.fork q12 17 (Tropic.fork q12 15 (fun h => q16) (Tropic.fork q12 16 (fun h => q22) fun h => HPrime.log t.p))
                                      (Tropic.fork q12 19 (Tropic.fork q12 18 (fun h => q23) fun h => Tropic.Op.inv q12 q24) (Tropic.fork q12 20 (fun h => q27) fun h => q22 / q24))) (Tropic.fork q12 25 (Tropic.fork q12 23
                                      (Tropic.fork q12 22 (fun h => Tropic.Step.cost q12 q14) fun h => q20) (Tropic.fork q12 24 (fun h => Tropic.Step.cost q12 q20) fun h => q19)) (Tropic.fork q12 27 (Tropic.fork q12 26 (fun h =>
                                      Tropic.Step.cost q12 q19) fun h => 1 / 2) (Tropic.fork q12 28 (fun h => q28) fun h => Tropic.Op.sub q12 (1 / 2) (HPrime.log t.p))))) }
                                    have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl)
                                    have q31 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q30)
                                    have q32 := Tropic.spot_intro q12 q29 17 (HPrime.log t.p) 31 rfl rfl
                                    let q35 := Tropic.Step.two q12
                                    have q36 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q29 _ _ (@Tropic.spot_intro q12 q29 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 4 _ 31 rfl rfl) 1 0 (@Tropic.Op.scaleMul q12 _ _ _ 1 0
                                      (@Tropic.Op.flipMul q12 _ _ _ rfl) (@Tropic.Op.zeroRow q12)))
                                    have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 5 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 3 _ 31 rfl rfl) q5 _
                                      (@Tropic.spot_intro q12 q29 6 q5 31 rfl rfl) rfl)
                                    have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 9 _ 31 rfl rfl) q25 _ (@Tropic.spot_intro q12 q29 7 q25 31 rfl rfl) q26 _
                                      (@Tropic.spot_intro q12 q29 10 q26 31 rfl rfl) (@Tropic.Op.subRow q12 q26 q25)) _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 11 _ 31 rfl rfl) _ _
                                      (@Tropic.spot_intro q12 q29 12 _ 31 rfl rfl) q26 _ (@Tropic.spot_intro q12 q29 10 q26 31 rfl rfl) (@Tropic.Op.subRow q12 q26 _)))
                                    have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 q25 _ (@Tropic.spot_intro q12 q29 7 q25 31 rfl rfl) q9 _ (Tropic.spot_intro q12 q29 8 q9 31 rfl rfl) q5 _
                                      (@Tropic.spot_intro q12 q29 6 q5 31 rfl rfl) (@Tropic.Op.subRow q12 q5 q9))) _ q38
                                    have q40 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39)
                                    have q41 := Tropic.spot_intro q12 q29 12 (Tropic.Step.zero q12) 31 rfl rfl
                                    have q42 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q12)
                                    have q43 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q41 (Tropic.Step.of_zero _ _ false q42)
                                    have q44 := Tropic.Lin.plus _ _ _ _ _ q40 (Tropic.Pack.spot (Nat.pow 31 12)) q43
                                    have q46 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ q41 (Tropic.Step.of_zero _ _ true q42)
                                    have q47 := Tropic.spot_intro q12 q29 11 (Tropic.Op.sub q12 q26 (Tropic.Step.zero q12)) 31 rfl rfl
                                    have q56 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzNeg q12 q29 _ (@Tropic.Lin.radd q12 q29 _ _ q47 _ _ q41 q26 _ (Tropic.spot_intro q12 q29 10 q26 31 rfl rfl) (@Tropic.Op.subRow q12 q26 _)))
                                    have q57 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ q41 (Tropic.Step.of_zero _ _ false q42)
                                    have q58 := Tropic.Lin.ofGood _ _ true q26 false _ _ q47 (Tropic.Op.maxY q12 q25 (Tropic.Step.zero q12))
                                    have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q57 (Tropic.Pack.spot (Nat.pow 31 11)) q58
                                    have q61 := fun (q55 : ¬Tropic.Good q12 true false q26) => Tropic.Lin.finish q12 q29 true q26 false (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q12 q29 10 q26 31 rfl rfl) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 11)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q59) 0 (@Tropic.checked q12 q29 _ 31 rfl rfl) q55
                                    have q69 := Tropic.Lin.ofGood _ _ true q9 false _ _ q47 (Tropic.Op.maxY q12 q25 (Tropic.Step.zero q12))
                                    have q75 := Tropic.Op.flipMul q12 q6 q28 q8 (Tropic.Op.divRow q12 q6 2)
                                    have q76 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                    have q77 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q29 13 q8 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 14 q6 31 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q75 q76)
                                    have q81 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                    have q82 := @Iff.mp (0 < q6) (¬Tropic.Good q12 true true q6) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q6) q81
                                    have q84 := fun (q74 : ¬Tropic.Promo q12 true q6 q8) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q29 13 q8 31 rfl rfl) q74 :); have q79 := (Tropic.Lin.times _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) q78 2 :); have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q77) _ q79 :);
                                      (Tropic.Lin.finish q12 q29 true q6 true (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.spot_intro q12 q29 14 q6 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 31 13)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 14)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))) 2)) q80 0
                                         (@Tropic.checked q12 q29 _ 31 rfl rfl) q82 :)
                                    have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
                                    have q86 := Tropic.Step.cmp_link _ q35 _ _ q85 (Tropic.Step.cmp_z _ _ _ _ q17)
                                    have q91 := fun (q87 : Tropic.Good q12 false false q27) => have q88 := (Iff.mpr (Tropic.Step.inv_good q12 q27 q13 rfl false false) q87 :); have q89 := (Iff.mp
                                      (Tropic.Step.inv_good q12 q27 q13 rfl true true) (Tropic.Step.of_zero q12 q13 true q88) :);
                                      (@Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q27) (HB.a_pos (Slot.I s)) q89 :)
                                    have q94 := fun (q92 : ¬Tropic.Good q12 true false q8) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q84) (Tropic.Step.sign_cover _ _ q92)
                                    have q97 := fun (q95 : ¬Tropic.Good q12 true false q13) => @Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q27) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q12 q27 q13 rfl true true) (@Tropic.Step.sign_cover q12 q13 q95))
                                    have q98 := Iff.mp (Tropic.Step.inv_good q12 q27 q13 rfl true false) (Classical.byContradiction q97)
                                    have q99 := Tropic.Step.prod_sign q12 q8 q27 q9 rfl false false (Classical.byContradiction q94) q98
                                    have q101 := fun (q73 : Tropic.Good q12 true true q9) => Tropic.Step.prod_nz q12 q8 q27 q9 rfl q86 q91 (Tropic.Step.sign_zero _ _ q99 q73)
                                    have q108 := Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.negUnit q12 q29 _ (@Tropic.Mag.ofMul q12 q29 q8 _ (Tropic.spot_intro q12 q29 13 q8 31 rfl rfl) q27 _
                                      (@Tropic.spot_intro q12 q29 20 q27 31 rfl rfl) q9 _ (Tropic.spot_intro q12 q29 8 q9 31 rfl rfl) rfl (Tropic.Step.prod_nz q12 q8 q27 q9 rfl q86 q91)))
                                    have q113 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q24 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                    have q115 := fun (q112 : Tropic.Good q12 false false (Tropic.Op.inv q12 q24)) => have q114 := (Iff.mp (@Tropic.Step.inv_good q12 q24 _ rfl _ _) q112 :); (Tropic.Step.cmp_z _ _ _ _ q113 q114 :)
                                    have q119 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q21 _ q20 (@Tropic.Mag.leftMark q12 q21 _ q15 (@Tropic.Mag.rootMark q12 q21)))
                                    have q123 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q29 20 q27 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 2 q13 31 rfl rfl) rfl q91
                                    have q124 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q21 _ q20 (@Tropic.Mag.leftMark q12 q21 _ q15 (@Tropic.Mag.rootMark q12 q21)))
                                    have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q29 22 _ 31 rfl rfl) q124
                                    have q126 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q14 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                    have q127 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q12 q29 1 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 22 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q14) (Tropic.Step.cmp_z _ _ _ _ q126)
                                      (Tropic.Mag.twoMark q12 q21)
                                    have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q123) _ (Tropic.Mag.plus _ _ _ _ q125 _ q127)
                                    have q130 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q16 2) (Tropic.Op.oneRow q12)
                                    have q131 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q29 27 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 28 q28 31 rfl rfl) _ _ q130
                                    have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.radd q12 q29 _ _ (@Tropic.spot_intro q12 q29 29 _ 31 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro q12 q29 27 (1 / 2) 31 rfl rfl)
                                      (@Tropic.Op.subRow q12 _ _))
                                    have q133 := Tropic.spot_intro q12 q29 29 (Tropic.Op.sub q12 (1 / 2) (HPrime.log t.p)) 31 rfl rfl
                                    have q134 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (1 / 2) (HPrime.log t.p))) (Tropic.Op.leSub q12 (1 / 2) (HPrime.log t.p)) (@And.left _ _ (@HPrime.log_bounds _))
                                    have q138 := fun (q129 : ¬Tropic.Promo q12 true q28 (HPrime.log t.p)) => have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))
                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q32 q129) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q133 q134) :); have q136 := (Tropic.Lin.plus _ _ _ _ _
                                      (Tropic.Lin.ofZero _ _ true q28 _ q132) _ q135 :); (Tropic.Lin.finish q12 q29 true q28 true (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.spot_intro q12 q29 28 q28 31 rfl rfl) (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 31 28)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 31 27))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 31 29))))) q136 0 (@Tropic.checked q12 q29 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q76) :)
                                    have q139 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q138)
                                    have q142 := fun (q140 : Tropic.Good q12 false false q28) => Tropic.Op.scalePos _ _ _ _ q76 (Tropic.Step.of_zero _ _ true q140)
                                    have q143 := Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 _) hp) (Tropic.Step.cmp_link _ q35 _ _ q139 q142)
                                      (@Tropic.Mag.rightMark q12 q21 _ q15 (@Tropic.Mag.rootMark q12 q21))
                                    have q144 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q12 q29 14 q6 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 13 q8 31 rfl rfl) q85 (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q12 q21)
                                    have q147 := fun (q145 : Tropic.Good q12 false false q13) => @Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q27) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q12 q27 q13 rfl true true) (@Tropic.Step.of_zero q12 q13 _ q145))
                                    have q152 := @Iff.mp _ (¬Tropic.Cmp q12 q19 q6 q16) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))
                                    have q153 := Tropic.checked q12 q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 17)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 18)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 20))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 21))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 31 20)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 22)) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17)))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))))))) 31 rfl rfl
                                    have q155 := @Iff.mp _ (¬Tropic.Cmp q12 q14 q20 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                    have q156 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q29 24 _ 31 rfl rfl) (@Tropic.Mag.rightMark q12 q21 _ q20 (@Tropic.Mag.leftMark q12 q21 _ q15 (@Tropic.Mag.rootMark q12 q21)))
                                    have q157 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q20 q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                    have q158 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q12 q29 23 q20 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 24 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q20) (Tropic.Step.cmp_z _ _ _ _ q157)
                                      (Tropic.Mag.twoMark q12 q21)
                                    have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q30) _ (Tropic.Mag.plus _ _ _ _ q156 _ q158)
                                    have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 23 q20 31 rfl rfl) q155 q18 _ q159 (@Tropic.checked q12 q29 _ 31 rfl rfl)
                                    have q161 := @Iff.mp _ (¬Tropic.Cmp q12 q20 q19 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                    have q162 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q30) _ (@Tropic.Mag.plus q12 q29 q21 _ (@Tropic.Mag.marked q12 q29 q21 q19 _ (@Tropic.spot_intro q12 q29 26 _ 31 rfl rfl) q119) _
                                      (@Tropic.Mag.weak q12 q29 q21 q35 q19 _ (Tropic.spot_intro q12 q29 25 q19 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 26 _ 31 rfl rfl) (@Tropic.Step.cost_lb q12 q19)
                                      (@Tropic.Step.cmp_z q12 q20 q19 q16 q161) (Tropic.Mag.twoMark q12 q21)))
                                    have q163 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 25 q19 31 rfl rfl) q161 q18 _ q162 (@Tropic.checked q12 q29 _ 31 rfl rfl)
                                    have q165 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 25 q19 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                      (@Params.gaps_d q2))) q18 _ q162 (@Tropic.checked q12 q29 _ 31 rfl rfl)
                                    have q169 := Tropic.spot_intro q12 q29 0 (Tropic.Op.sub q12 q13 q14) 31 rfl rfl
                                    have q170 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q13 q14)) (Tropic.Op.leSub q12 q13 q14) (@And.left _ _ (@And.right _ _ hs))
                                    have q172 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.radd q12 q29 _ _ q169 q14 _ (Tropic.spot_intro q12 q29 1 q14 31 rfl rfl) q13 _ (Tropic.spot_intro q12 q29 2 q13 31 rfl rfl)
                                      (@Tropic.Op.subRow q12 q13 q14))
                                    have q175 := fun (q173 : Tropic.Good q12 true true q13) => @Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q27) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q12 q27 q13 rfl true true) q173)
                                    have q177 := fun (q1 : ¬AlmostLE q4 q5 q9) => have q54 := (fun (q53 : ¬Tropic.Cmp q12 q4 q16 q26) => q1 (@Iff.mpr _ _ (@Iff.refl _) q53) :); have q64 := (fun (q52 : Tropic.Good q12 true true q26) =>
                                      have q62 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q61) q52 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54) q18 q62 :) :); have q66 := (fun
                                      (q45 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q26 q25)) => have q48 := (Tropic.Op.maxComp q12 q25 (Tropic.Step.zero q12) q45 :); have q49 := (Tropic.Step.of_zero _ (Tropic.Op.sub q12 q26
                                      (Tropic.Step.zero q12)) true q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) q46 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))
                                      (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q47 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q29 _ q26 _ (@Tropic.Lin.radd q12 q29 _ _
                                      (@Tropic.spot_intro q12 q29 11 _ 31 rfl rfl) _ _ q41 q26 _ (Tropic.spot_intro q12 q29 10 q26 31 rfl rfl) (@Tropic.Op.subRow q12 q26 _))) _ q50 :); (Tropic.Lin.finish q12 q29 true q26 true
                                      (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro q12 q29 10 q26 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot
                                      (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 11))))) q51 0 (@Tropic.checked q12 q29 _ 31 rfl rfl) q64 :) :); have q67 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q66) :); have q68 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                      (@Tropic.spot_intro q12 q29 9 _ 31 rfl rfl) q67 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q68 (Tropic.Pack.spot (Nat.pow 31 11)) q69 :);
                                      have q103 := (fun (q34 : ¬Tropic.Cmp q12 q35 q9 (q23 / q24)) => have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q12 q29 5 _ 31 rfl rfl) q34 :);
                                      have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q71 _ q70 :); (Tropic.Lin.finish q12 q29 true q9 true (Tropic.Pack.spot (Nat.pow 31 8))
                                      (Tropic.spot_intro q12 q29 8 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                      (Nat.pow 31 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 4)) 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 3)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 31 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 10)))))))) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))
                                      (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q72) 0 (@Tropic.checked q12 q29 _ 31 rfl rfl) q101 :) :); have q105 := (fun (q33 : Tropic.Good q12 false false q23) =>
                                      Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) (Tropic.Step.prod_nz q12 q8 q27 q9 rfl q86 q91) (@Tropic.Step.prod_left q12 q23 _ _ (@Tropic.Op.divRow q12 q23 q24) q33) :);
                                      have q106 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q29 16 q22 31 rfl rfl) _ _ q32 _ _ (Tropic.spot_intro q12 q29 18 q23 31 rfl rfl) rfl q105 :); have q107 := (Tropic.Mag.plus _ _ _ _
                                      (Tropic.Mag.ofUnit _ _ q21 _ q106) _ (@Tropic.Mag.ofUnit q12 q29 q21 _ (@Tropic.Mag.ofMul q12 q29 q23 _ (Tropic.spot_intro q12 q29 18 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 19 _ 31 rfl rfl) _ _
                                      (@Tropic.spot_intro q12 q29 5 _ 31 rfl rfl) (@Tropic.Op.divRow q12 q23 q24) (@Tropic.Step.cmp_link q12 q35 q9 _ (Classical.byContradiction q103) (Tropic.Step.prod_nz q12 q8 q27 q9 rfl q86 q91)))) :);
                                      have q111 := (fun (q109 : Tropic.Good q12 false false q22) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q103) (Tropic.Step.prod_nz q12 q8 q27 q9 rfl q86 q91)
                                      (@Tropic.Step.prod_left q12 q23 _ _ (@Tropic.Op.divRow q12 q23 q24) (@Tropic.Step.prod_left q12 q22 _ q23 rfl q109)) :); have q116 := (Tropic.Step.prod_nz q12 q22 (Tropic.Op.inv q12 q24) (q22 / q24)
                                      (Tropic.Op.divRow q12 q22 q24) q111 q115 :); have q117 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q29 16 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 19 _ 31 rfl rfl) _ _
                                      (@Tropic.spot_intro q12 q29 21 _ 31 rfl rfl) (Tropic.Op.divRow q12 q22 q24) q116 :); have q118 := (Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q117) :);
                                      have q120 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q29 21 _ 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl) (@load_steps plain z qi1 t) q116 q119 :);
                                      have q121 := (Tropic.Mag.plus _ _ _ _ q108 _ (Tropic.Mag.plus _ _ _ _ q118 _ q120) :); have q122 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q107) _ q121 :); have q167 := (fun
                                      (q10 : Tropic.Promo q12 true q13 q14) => have q148 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q12 q29 2 q13 31 rfl rfl) _ _ (Tropic.spot_intro q12 q29 1 q14 31 rfl rfl)
                                      (Tropic.Step.promo_cmp _ _ _ _ q10) q147 (Tropic.Mag.twoMark q12 q21) :); have q149 := (Tropic.Mag.plus _ _ _ _ q148 _ (@Tropic.Mag.weak q12 q29 q21 q35 q9 _
                                      (Tropic.spot_intro q12 q29 8 q9 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q29 5 _ 31 rfl rfl) (Classical.byContradiction q103) (Tropic.Step.prod_nz q12 q8 q27 q9 rfl q86 q91)
                                      (Tropic.Mag.twoMark q12 q21)) :); have q150 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q143 _ q144) _ q149 :); have q151 := (Tropic.Mag.plus _ _ _ _ q122 _
                                      (Tropic.Mag.plus _ _ _ _ q128 _ q150) :); have q154 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q29 15 q16 31 rfl rfl) _ _
                                      (Tropic.spot_intro q12 q29 14 q6 31 rfl rfl) q152 q18 _ q151 q153 :); have q164 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q154 q160) q163 :); (Tropic.Mag.finish _ _
                                      (Tropic.Mag.joinOut _ _ _ _ q164 q165) :) :); have q168 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q29 1 q14 31 rfl rfl) q167 :); have q171 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q169 q170) :);
                                      (Tropic.Lin.finish q12 q29 true q13 true (Tropic.Pack.spot (Nat.pow 31 2)) (@Tropic.spot_intro _ _ 2 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
                                         (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 0))))) (Tropic.Lin.plus _ _ _ _ _ q172 _ q171) 0 (@Tropic.checked q12 q29 _ 31 rfl rfl) q175 :)
                                    exact Classical.byContradiction q177)
                                 | (set_option backward.isDefEq.respectTransparency false in
                                    rename_i qi1 _ _
                                    let q2 := z.toParams
                                    let q3 := q2.toSettings
                                    let q4 := Scale.v q3.sharp
                                    let q5 := Slot.t s * HPrime.log t.p
                                    let q6 := Params.fare q2 t.p (hnatCast (steps t)) + q5 * 1
                                    let q7 := q3.bar
                                    have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q9 := q7 / 2
                                    let q10 := q9 * Slot.a s
                                    have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                                    let q13 : (Hy ℝ) := hintCast (hnatCast (steps t))
                                    let q14 := q13 * HPrime.log t.p
                                    let q15 : (Hy ℝ) := hnatCast q3.n
                                    let q16 := q6 - q10
                                    let q17 := max q16 0
                                    let q18 := Tropic.Step.zero q12
                                    let q19 := Tropic.Step.one q12
                                    let q20 := HB.a (Slot.I s)
                                    let q21 := (Slot.a s)⁻¹
                                    let q22 := Params.slotCap q2
                                    let q23 := Params.floorWide q2
                                    let q24 := Scale.v (Params.d q2)
                                    let q25 := Tropic.Op.inv q12 2
                                    let q26 : (Tropic.Basis q12) := { base := 31, env := Tropic.fork q12 15 (Tropic.fork q12 7 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q5 * 1) fun h => q5) (Tropic.fork q12 2
                                                                        (fun h => q14 / q15) fun h => q6)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q16) fun h => q10) (Tropic.fork q12 6 (fun h => Tropic.Op.sub q12 q17 q16) fun h =>
                                                                        q17))) (Tropic.fork q12 11 (Tropic.fork q12 9 (Tropic.fork q12 8 (fun h => Tropic.Op.sub q12 q17 q18) fun h => q18) (Tropic.fork q12 10 (fun h => q9) fun h => q7))
                                                                        (Tropic.fork q12 13 (Tropic.fork q12 12 (fun h => q19) fun h => q13) (Tropic.fork q12 14 (fun h => HPrime.log t.p) fun h => q14)))) (Tropic.fork q12 23
                                      (Tropic.fork q12 19 (Tropic.fork q12 17 (Tropic.fork q12 16 (fun h => Tropic.Op.inv q12 q15) fun h => q20) (Tropic.fork q12 18 (fun h => q13 / q15) fun h => q21)) (Tropic.fork q12 21 (Tropic.fork q12 20
                                      (fun h => Tropic.Step.cost q12 q22) fun h => q22) (Tropic.fork q12 22 (fun h => q23) fun h => Tropic.Step.cost q12 q23))) (Tropic.fork q12 27 (Tropic.fork q12 25 (Tropic.fork q12 24 (fun h => q24)
                                      fun h => Tropic.Step.cost q12 q24) (Tropic.fork q12 26 (fun h => 1 / 2) fun h => q25)) (Tropic.fork q12 29 (Tropic.fork q12 28 (fun h => Tropic.Op.sub q12 (1 / 2) (HPrime.log t.p)) fun h =>
                                      Tropic.Op.sub q12 q21 q22) (Tropic.fork q12 30 (fun h => Tropic.Op.sub q12 (Slot.t s) q22) fun h => Slot.t s)))) }
                                    have q27 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q12 q5 q19 (q5 * 1) rfl) (Tropic.Op.oneRow q12)
                                    have q28 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q26 0 (q5 * 1) 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q5 31 rfl rfl) _ _ q27
                                    have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 2 _ 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 0 (q5 * 1) 31 rfl rfl) q6 _
                                      (@Tropic.spot_intro q12 q26 3 q6 31 rfl rfl) rfl)
                                    have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 6 _ 31 rfl rfl) q16 _ (@Tropic.spot_intro q12 q26 4 q16 31 rfl rfl) q17 _
                                      (@Tropic.spot_intro q12 q26 7 q17 31 rfl rfl) (@Tropic.Op.subRow q12 q17 q16)) _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 8 _ 31 rfl rfl) q18 _
                                      (@Tropic.spot_intro q12 q26 9 q18 31 rfl rfl) q17 _ (@Tropic.spot_intro q12 q26 7 q17 31 rfl rfl) (@Tropic.Op.subRow q12 q17 q18)))
                                    have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 q16 _ (@Tropic.spot_intro q12 q26 4 q16 31 rfl rfl) q10 _ (@Tropic.spot_intro q12 q26 5 q10 31 rfl rfl) q6 _
                                      (@Tropic.spot_intro q12 q26 3 q6 31 rfl rfl) (@Tropic.Op.subRow q12 q6 q10))) _ q30
                                    have q32 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
                                    have q33 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                                    have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q12 q26 9 q18 31 rfl rfl) q33
                                    let q36 := Tropic.Step.two q12
                                    let q37 := Scale.v q3.u
                                    have q38 := @Iff.mp _ (¬Tropic.Cmp q12 q37 q7 q19) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                    have q39 := Tropic.Step.cmp_link q12 (Scale.v q3.r) q7 q19 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q38)
                                    have q40 := Tropic.spot_intro q12 q26 14 (HPrime.log t.p) 31 rfl rfl
                                    have q43 := Tropic.Op.flipMul q12 q7 q25 q9 (Tropic.Op.divRow q12 q7 2)
                                    have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
                                    have q45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q26 10 q9 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 11 q7 31 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q43 q44)
                                    have q49 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                    have q50 := @Iff.mp (0 < q7) (¬Tropic.Good q12 true true q7) (Tropic.Op.ltNot q12 q18 q7) q49
                                    have q52 := fun (q42 : ¬Tropic.Promo q12 true q7 q9) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 10 q9 31 rfl rfl) q42 :); have q47 := (Tropic.Lin.times _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q46 2 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q45) _ q47 :);
                                      (Tropic.Lin.finish q12 q26 true q7 true (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro q12 q26 11 q7 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                         (Nat.pow 31 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 11)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) 2)) q48 0
                                         (@Tropic.checked q12 q26 _ 31 rfl rfl) q50 :)
                                    have q53 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52)
                                    have q54 := Tropic.Step.cmp_link _ q36 _ _ q53 (Tropic.Step.cmp_z _ _ _ _ q38)
                                    have q59 := fun (q55 : Tropic.Good q12 false false q20) => have q56 := (Iff.mpr (Tropic.Step.inv_good q12 q20 q21 rfl false false) q55 :); have q57 := (Iff.mp
                                      (Tropic.Step.inv_good q12 q20 q21 rfl true true) (Tropic.Step.of_zero q12 q21 true q56) :); (@Iff.mp (0 < q20) (¬Tropic.Good q12 true true q20) (Tropic.Op.ltNot q12 q18 q20) (HB.a_pos (Slot.I s)) q57 :)
                                    let q63 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q24 q22) q23) q37
                                    have q66 := Tropic.Mag.ofUnit _ _ q63 _ (@Tropic.Mag.negUnit q12 q26 _ (@Tropic.Mag.ofMul q12 q26 q9 _ (Tropic.spot_intro q12 q26 10 q9 31 rfl rfl) q20 _
                                      (@Tropic.spot_intro q12 q26 17 q20 31 rfl rfl) q10 _ (@Tropic.spot_intro q12 q26 5 q10 31 rfl rfl) rfl (Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59)))
                                    have q71 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q15 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                    have q73 := fun (q70 : Tropic.Good q12 false false (Tropic.Op.inv q12 q15)) => have q72 := (Iff.mp (@Tropic.Step.inv_good q12 q15 _ rfl _ _) q70 :); (Tropic.Step.cmp_z _ _ _ _ q71 q72 :)
                                    have q77 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q63 _ q23 (@Tropic.Mag.leftMark q12 q63 _ q37 (@Tropic.Mag.rootMark q12 q63)))
                                    have q80 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q26 17 q20 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 19 q21 31 rfl rfl) rfl q59
                                    have q81 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q63 _ q23 (@Tropic.Mag.leftMark q12 q63 _ q37 (@Tropic.Mag.rootMark q12 q63)))
                                    have q82 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q26 20 _ 31 rfl rfl) q81
                                    have q83 := @Iff.mp _ (¬Tropic.Cmp q12 q37 q22 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                    have q84 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q22) (Tropic.Step.cmp_z _ _ _ _ q83)
                                      (Tropic.Mag.twoMark q12 q63)
                                    have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q80) _ (Tropic.Mag.plus _ _ _ _ q82 _ q84)
                                    have q87 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q19 2) (Tropic.Op.oneRow q12)
                                    have q88 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q26 26 (1 / 2) 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 27 q25 31 rfl rfl) _ _ q87
                                    have q89 := Tropic.Lin.rzPlus _ _ _ q88 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 28 _ 31 rfl rfl) _ _ q40 _ _ (Tropic.spot_intro q12 q26 26 (1 / 2) 31 rfl rfl)
                                      (@Tropic.Op.subRow q12 _ _))
                                    have q90 := Tropic.spot_intro q12 q26 28 (Tropic.Op.sub q12 (1 / 2) (HPrime.log t.p)) 31 rfl rfl
                                    have q91 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (1 / 2) (HPrime.log t.p))) (Tropic.Op.leSub q12 (1 / 2) (HPrime.log t.p)) (@And.left _ _ (@HPrime.log_bounds _))
                                    have q95 := fun (q86 : ¬Tropic.Promo q12 true q25 (HPrime.log t.p)) => have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))
                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q90 q91) :); have q93 := (Tropic.Lin.plus _ _ _ _ _
                                      (Tropic.Lin.ofZero _ _ true q25 _ q89) _ q92 :); (Tropic.Lin.finish q12 q26 true q25 true (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.spot_intro q12 q26 27 q25 31 rfl rfl) (Tropic.Pack.plus
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                          (Nat.pow 31 27)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap
                                                                                          (Tropic.Pack.spot (Nat.pow 31 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 31 28))))) q93 0 (@Tropic.checked q12 q26 _ 31 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q44) :)
                                    have q96 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q95)
                                    have q99 := fun (q97 : Tropic.Good q12 false false q25) => Tropic.Op.scalePos _ _ _ _ q44 (Tropic.Step.of_zero _ _ true q97)
                                    have q100 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 _) hp) (Tropic.Step.cmp_link _ q36 _ _ q96 q99)
                                      (@Tropic.Mag.rightMark q12 q63 _ q37 (@Tropic.Mag.rootMark q12 q63))
                                    have q101 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q12 q26 11 q7 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 10 q9 31 rfl rfl) q53 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q12 q63)
                                    have q104 := Tropic.spot_intro q12 q26 29 (Tropic.Op.sub q12 q21 q22) 31 rfl rfl
                                    have q105 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q21 q22)) (Tropic.Op.leSub q12 q21 q22) (@And.left _ _ (@And.right _ _ hs))
                                    have q110 := fun (q108 : Tropic.Good q12 true true q21) => @Iff.mp (0 < q20) (¬Tropic.Good q12 true true q20) (Tropic.Op.ltNot q12 q18 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q12 q20 q21 rfl true true) q108)
                                    have q112 := fun (q102 : ¬Tropic.Cmp q12 q36 q21 q22) => have q103 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) q102 :); have q106 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q104 q105) :); have q107 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q12 q26 _ q21 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 29 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) q21 _
                                      (Tropic.spot_intro q12 q26 19 q21 31 rfl rfl) (@Tropic.Op.subRow q12 q21 q22))) _ q106 :);
                                      (Tropic.Lin.finish q12 q26 true q21 true (Tropic.Pack.spot (Nat.pow 31 19)) (Tropic.spot_intro q12 q26 19 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 31 29)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 31 29))))) q107 0 (@Tropic.checked q12 q26 _ 31 rfl rfl) q110 :)
                                    have q115 := fun (q113 : Tropic.Good q12 false false q21) => @Iff.mp (0 < q20) (¬Tropic.Good q12 true true q20) (Tropic.Op.ltNot q12 q18 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q12 q20 q21 rfl true true) (@Tropic.Step.of_zero q12 q21 _ q113))
                                    have q116 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q26 19 q21 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) (Classical.byContradiction q112) q115 (Tropic.Mag.twoMark q12 q63)
                                    have q121 := @Iff.mp _ (¬Tropic.Cmp q12 q22 q23 q19) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                    have q122 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl)
                                    have q123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q26 23 _ 31 rfl rfl) (@Tropic.Mag.rightMark q12 q63 _ q23 (@Tropic.Mag.leftMark q12 q63 _ q37 (@Tropic.Mag.rootMark q12 q63)))
                                    have q124 := @Iff.mp _ (¬Tropic.Cmp q12 q37 q23 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                    have q125 := Tropic.Mag.weak _ _ _ q36 _ _ (Tropic.spot_intro q12 q26 22 q23 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 23 _ 31 rfl rfl) (Tropic.Step.cost_lb q12 q23) (Tropic.Step.cmp_z _ _ _ _ q124)
                                      (Tropic.Mag.twoMark q12 q63)
                                    have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q122) _ (Tropic.Mag.plus _ _ _ _ q123 _ q125)
                                    have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 22 q23 31 rfl rfl) q121 q39 _ q126 (@Tropic.checked q12 q26 _ 31 rfl rfl)
                                    have q128 := @Iff.mp _ (¬Tropic.Cmp q12 q23 q24 q19) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                    have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q122) _ (@Tropic.Mag.plus q12 q26 q63 _ (@Tropic.Mag.marked q12 q26 q63 q24 _ (@Tropic.spot_intro q12 q26 25 _ 31 rfl rfl) q77) _
                                      (@Tropic.Mag.weak q12 q26 q63 q36 q24 _ (Tropic.spot_intro q12 q26 24 q24 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 25 _ 31 rfl rfl) (@Tropic.Step.cost_lb q12 q24)
                                      (@Tropic.Step.cmp_z q12 q23 q24 q19 q128) (Tropic.Mag.twoMark q12 q63)))
                                    have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 24 q24 31 rfl rfl) q128 q39 _ q129 (@Tropic.checked q12 q26 _ 31 rfl rfl)
                                    have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 24 q24 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                      (@Params.gaps_d q2))) q39 _ q129 (@Tropic.checked q12 q26 _ 31 rfl rfl)
                                    have q134 := fun (q35 : Tropic.Cmp q12 q36 q10 (q14 / q15)) => have q61 := (fun (q41 : Tropic.Good q12 false false q14) => Tropic.Step.cmp_link _ _ _ _ q35 (Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59)
                                      (@Tropic.Step.prod_left q12 q14 _ _ (@Tropic.Op.divRow q12 q14 q15) q41) :); have q62 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q26 13 q13 31 rfl rfl) _ _ q40 _ _
                                      (Tropic.spot_intro q12 q26 15 q14 31 rfl rfl) rfl q61 :); have q64 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q62) _ (@Tropic.Mag.ofUnit q12 q26 q63 _ (@Tropic.Mag.ofMul q12 q26 q14 _
                                      (Tropic.spot_intro q12 q26 15 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 16 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 2 _ 31 rfl rfl) (@Tropic.Op.divRow q12 q14 q15)
                                      (@Tropic.Step.cmp_link q12 q36 q10 _ q35 (Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59)))) :); have q65 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q26 _ _ (@Tropic.Mag.negUnit q12 q26 _
                                      (@Tropic.Mag.ofOne q12 q26 _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl)))) _ q64 :); have q69 := (fun (q67 : Tropic.Good q12 false false q13) => Tropic.Step.cmp_link _ _ _ _ q35
                                      (Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59) (@Tropic.Step.prod_left q12 q14 _ _ (@Tropic.Op.divRow q12 q14 q15) (@Tropic.Step.prod_left q12 q13 _ q14 rfl q67)) :);
                                      have q74 := (Tropic.Step.prod_nz q12 q13 (Tropic.Op.inv q12 q15) (q13 / q15) (Tropic.Op.divRow q12 q13 q15) q69 q73 :); have q75 := (Tropic.Mag.ofMul _ _ _ _
                                      (Tropic.spot_intro q12 q26 13 q13 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 16 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 18 _ 31 rfl rfl) (Tropic.Op.divRow q12 q13 q15) q74 :);
                                      have q76 := (Tropic.Mag.ofUnit _ _ q63 _ (Tropic.Mag.negUnit _ _ _ q75) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q26 18 _ 31 rfl rfl) _ _
                                      (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) (@load_steps plain z qi1 t) q74 q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q76 _ q78) :);
                                      have q117 := (Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q12 q26 q63 q36 q10 _ (@Tropic.spot_intro q12 q26 5 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q12 q26 2 _ 31 rfl rfl) q35
                                      (Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59) (Tropic.Mag.twoMark q12 q63)) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) _ q117 :);
                                      have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q65 _ q79) _ (Tropic.Mag.plus _ _ _ _ q85 _ q118) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                      (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 11 q7 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q39 _ q119
                                      (@Tropic.checked q12 q26 _ 31 rfl rfl) :); have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q127) q130 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q132) :)
                                    have q135 := Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q12 q26 2 _ 31 rfl rfl) q134
                                    have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q135
                                    have q138 := Tropic.spot_intro q12 q26 31 (Slot.t s) 31 rfl rfl
                                    have q141 := fun (q139 : Tropic.Good q12 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q12 true true (Slot.t s)) (Tropic.Op.ltNot q12 q18 (Slot.t s)) (Slot.t_pos s)
                                      (Tropic.Step.of_zero q12 (Slot.t s) true q139)
                                    have q142 := Tropic.Step.prod_nz q12 (Slot.t s) (HPrime.log t.p) q5 rfl q141 (Tropic.Step.cmp_link _ q36 _ _ q96 q99)
                                    have q143 := Tropic.Mag.ofMul _ _ _ _ q138 _ _ q40 _ _ (Tropic.spot_intro q12 q26 1 q5 31 rfl rfl) rfl q142
                                    have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q63 _ q143) _ q66
                                    have q145 := Tropic.Mag.plus _ _ _ _ q144 _ (@Tropic.Mag.plus q12 q26 q63 _ (Tropic.Mag.ofUnit _ _ q63 _ q80) _ (@Tropic.Mag.plus q12 q26 q63 _ (@Tropic.Mag.times q12 q26 q63 _ q82 2) _
                                      (@Tropic.Mag.times q12 q26 q63 _ q84 2)))
                                    have q149 := Tropic.spot_intro q12 q26 30 (Tropic.Op.sub q12 (Slot.t s) q22) 31 rfl rfl
                                    have q150 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (Slot.t s) q22)) (Tropic.Op.leSub q12 (Slot.t s) q22) (@And.right _ _ (@And.right _ _ hs))
                                    have q151 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ q149 q150
                                    have q155 := fun (q147 : ¬Tropic.Promo q12 true (Slot.t s) q22) => have q148 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) q147 :);
                                      have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _
                                      (@Tropic.Lin.ofZero q12 q26 _ _ _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 30 _ 31 rfl rfl) q22 _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) _ _ q138
                                      (@Tropic.Op.subRow q12 _ q22))) _ q152 :); (Tropic.Lin.finish q12 q26 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 31 31)) q138 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 31 30)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 30))))) q153 0 (@Tropic.checked q12 q26 _ 31 rfl rfl) (@Iff.mp _ _
                                      (Tropic.Op.ltNot q12 q18 (Slot.t s)) (Slot.t_pos s)) :)
                                    have q156 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q155)
                                    have q157 := Tropic.Mag.weak _ _ _ q36 _ _ q138 _ _ (Tropic.spot_intro q12 q26 21 q22 31 rfl rfl) q156 q141 (Tropic.Mag.twoMark q12 q63)
                                    have q163 := fun (q137 : Tropic.Cmp q12 q36 q10 q5) => have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q26 5 q10 31 rfl rfl) _ _ (Tropic.spot_intro q12 q26 1 q5 31 rfl rfl) q137
                                      (Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59) (Tropic.Mag.twoMark q12 q63) :); have q158 := (Tropic.Mag.plus _ _ _ _ q146 _ (Tropic.Mag.plus _ _ _ _ q157 _ q116) :);
                                      have q159 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q101) _ q158 :); have q160 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q26 12 q19 31 rfl rfl) _ _
                                      (Tropic.spot_intro q12 q26 11 q7 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q39 _ (Tropic.Mag.plus _ _ _ _ q145 _ q159) (@Tropic.checked q12 q26 _ 31 rfl rfl) :);
                                      have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q160 q127) q130 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q132) :)
                                    have q164 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q26 1 q5 31 rfl rfl) q163
                                    have q166 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q18)
                                    have q167 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q26 9 q18 31 rfl rfl) q166
                                    have q168 := Tropic.spot_intro q12 q26 8 (Tropic.Op.sub q12 q17 q18) 31 rfl rfl
                                    have q176 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q12 q26 _ (@Tropic.Lin.radd q12 q26 _ _ q168 q18 _ (Tropic.spot_intro q12 q26 9 q18 31 rfl rfl) q17 _
                                      (Tropic.spot_intro q12 q26 7 q17 31 rfl rfl) (@Tropic.Op.subRow q12 q17 q18)))
                                    have q177 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q12 q26 9 q18 31 rfl rfl) q33
                                    have q178 := Tropic.Lin.ofGood _ _ true q17 false _ _ q168 (Tropic.Op.maxY q12 q16 q18)
                                    have q179 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q177 (Tropic.Pack.spot (Nat.pow 31 8)) q178
                                    have q181 := fun (q175 : ¬Tropic.Good q12 true false q17) => Tropic.Lin.finish q12 q26 true q17 false (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q12 q26 7 q17 31 rfl rfl) (Tropic.Pack.plus
                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8)))) (Tropic.Lin.plus _ _ _ _ _ q176 _ q179) 0 (@Tropic.checked q12 q26 _ 31 rfl rfl) q175
                                    have q189 := Tropic.Lin.ofGood _ _ true q10 false _ _ q168 (Tropic.Op.maxY q12 q16 q18)
                                    have q196 := fun (q194 : ¬Tropic.Good q12 true false q9) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q52) (Tropic.Step.sign_cover _ _ q194)
                                    have q199 := fun (q197 : ¬Tropic.Good q12 true false q21) => @Iff.mp (0 < q20) (¬Tropic.Good q12 true true q20) (Tropic.Op.ltNot q12 q18 q20) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                      (Tropic.Step.inv_good q12 q20 q21 rfl true true) (@Tropic.Step.sign_cover q12 q21 q197))
                                    have q200 := Iff.mp (Tropic.Step.inv_good q12 q20 q21 rfl true false) (Classical.byContradiction q199)
                                    have q201 := Tropic.Step.prod_sign q12 q9 q20 q10 rfl false false (Classical.byContradiction q196) q200
                                    have q203 := fun (q193 : Tropic.Good q12 true true q10) => Tropic.Step.prod_nz q12 q9 q20 q10 rfl q54 q59 (Tropic.Step.sign_zero _ _ q201 q193)
                                    have q204 := Tropic.checked q12 q26 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                      (Nat.pow 31 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 0)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5)))
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 7)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))
                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 31 5))) 1))) 31 rfl rfl
                                    have q206 := fun (q1 : ¬AlmostLE q4 q6 q10) => have q174 := (fun (q173 : ¬Tropic.Cmp q12 q4 q19 q17) => q1 (@Iff.mpr _ _ (@Iff.refl _) q173) :); have q184 := (fun (q172 : Tropic.Good q12 true true q17) =>
                                      have q182 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q181) q172 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q174) q39 q182 :) :); have q186 := (fun
                                      (q165 : ¬Tropic.Good q12 false false (Tropic.Op.sub q12 q17 q16)) => have q169 := (Tropic.Step.of_zero _ (Tropic.Op.sub q12 q17 q18) true (Tropic.Op.maxComp q12 q16 q18 q165) :);
                                      have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q168 q169) :);
                                      have q171 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q26 _ q17 _ (@Tropic.Lin.radd q12 q26 _ _ (@Tropic.spot_intro q12 q26 8 _ 31 rfl rfl) q18 _
                                      (Tropic.spot_intro q12 q26 9 q18 31 rfl rfl) q17 _ (Tropic.spot_intro q12 q26 7 q17 31 rfl rfl) (@Tropic.Op.subRow q12 q17 q18))) _ q170 :); (Tropic.Lin.finish q12 q26 true q17 true (Tropic.Pack.spot
                                      (Nat.pow 31 7)) (Tropic.spot_intro q12 q26 7 q17 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap
                                      (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) q171 0
                                      (@Tropic.checked q12 q26 _ 31 rfl rfl) q184 :) :); have q187 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q186) :); have q188 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                      (@Tropic.spot_intro q12 q26 6 _ 31 rfl rfl) q187 :); have q190 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) q188 (Tropic.Pack.spot (Nat.pow 31 8)) q189 :);
                                      have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q164 _ q190 :); have q192 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q32 _ q136) _ q191 :);
                                      (Tropic.Lin.finish q12 q26 true q10 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q12 q26 5 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 1)))) (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.spot
                                         (Nat.pow 31 8))))) q192 0 q204 q203 :)
                                    exact Classical.byContradiction q206))
  · rw [← t.R_change h, Hom.range, Hom.image_comp]
    exact Hom.image_le_range ..

lemma free_can : (t.can s).Free z.B (z.unit * z.G.res s.mu) :=
  z.free_Y_mass (t.live.mono h) t.has z.valid_canon

lemma free_sep : (t.sep s).Free z.B (z.unit * z.G.res s.mu) :=
  z.free_Y_mass (t.live.mono h) t.has z.valid_sep

lemma R_ker : (t.R s).ker ≤ t.late s := by
  have k := Hom.ker_suffix (t.free_sep h) (t.free_can h) (t.late_R h)
  rwa [sub_half] at k

end

lemma late_wall : t.late t.s ≤ t.wall := t.late_range le_rfl

lemma v_wall {M} (g : z.k.IntegralAt t.p M) (h : (t.vert M).Bijective) :
    (t.vert M).image t.wall = t.wall := by
  refine Obj.Sub.eq_of_le_of_dim_ge ?_ (h.1.dim_image _).ge
  change (t.vv _ _ _).image ((t.change _).image ⊤) ≤ _
  rw [← Hom.image_comp, ← t.change_v le_rfl g, Hom.image_comp]
  exact Hom.image_le_range ..

end Deck

namespace Deck
variable {plain : Bool} {z : Plates plain} [HIdx z.L] (t : Deck z)

abbrev cut := z.notch t.s
abbrev trim (i : ℕˢ) := z.resY t.s (t.cut i) t.p .canon

abbrev tail (i : ℕˢ) := z.tailY t.s t.p .canon i
abbrev endSep (i : ℕˢ) := z.tailY t.s t.p .sep i
abbrev tailMass (i : ℕˢ) :=
  z.unit * z.G.res t.s.mu - z.unit * z.G.res (t.cut i).mu

lemma legal_cut : Legal t.cut := by unfold cut; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × Stamp) × ℕ) × ℕ) (fun ρ => Stamp) (fun ρ => Stamp.notch ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : (_ : PUnit.{1}) × Stamp) × ℕ) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Stamp) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Stamp)
  (fixed Stamp) Transfer.Prog.empty t.s) z.toSettings.9) J) ‹Plot x›)
lemma legal_trim : Legal t.trim := by unfold trim; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plates.legal_resY z J) (legal_auto t.s J)) (Plot.app (legal_cut t J) ‹Plot x›)) (legal_auto t.p J))
                                        (legal_auto Mode.canon J)

lemma cut_le (i) : t.cut i ≤ t.s := z.notch_le ..

lemma cut_live (i) : z.Live (t.cut i) := t.live.mono (t.cut_le i)

variable [Pages z]

lemma trim_surj (i) : (t.trim i).Surjective :=
  z.resY_surj_canon t.live (t.cut_le i) t.has

lemma free_tail (i) : (t.tail i).Free z.B (t.tailMass i) := by
  have r := Obj.Sub.Free.kernel (t.free_can le_rfl) (t.trim i)
    (k := z.unit * z.G.res (t.cut i).mu)
  rw [Hom.image_top, (t.trim_surj i).range, top_inf_eq] at r
  exact r (t.free_can (t.cut_le i))

lemma R_endSep (i) : (t.R t.s).image (t.endSep i) ≤ t.tail i :=
  z.fly_tailY t.live t.has z.valid_sep z.valid_canon (t.flies_R le_rfl) i

lemma return_suffix {i} {U : t.Sep.Sub} (h : U ≤ t.endSep i)
    (k : U.Free z.B (t.tailMass i)) :
    (t.R t.s).preimage (t.tail i) ≤ U ⊔ t.late t.s := by
  have r := Hom.preimage_suffix (t.free_sep le_rfl) (t.free_can le_rfl)
    k (t.free_tail i) (t.late_R le_rfl)
    ((Hom.image_mono _ h).trans (t.R_endSep i))
  rwa [sub_half] at r

lemma trim_lane (i A) :
    (t.trim i).comp (t.lane t.s .canon A) =
      (t.lane (t.cut i) .canon A).comp (t.trim i) :=
  z.resY_fly t.live (t.cut_le i) t.has z.valid_canon z.valid_canon (t.flies ..)

lemma v_tail (i) {M} (g : z.k.IntegralAt t.p M) {x : t.Can.El ⊤} (hx : x ∈ₕ t.tail i) :
    t.vv t.s .canon M x ∈ₕ t.tail i :=
  Hom.image_le_iff.mp
    (z.fly_tailY t.live t.has z.valid_canon z.valid_canon (z.fliesV g ..) i) hx

lemma lane_tail (A) {i} {x : t.Can.El ⊤} (hx : x ∈ₕ t.tail i) :
    t.lane t.s .canon A x ∈ₕ t.tail i :=
  t.v_tail i ((z.ok_fromInt _).integralAt _) hx

lemma tail_anti {i j} (h : i ≤ j) : t.tail j ≤ t.tail i :=
  z.tailY_anti t.live t.has z.valid_canon h
