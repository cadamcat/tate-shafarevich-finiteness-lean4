-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.EllipticRank.Rebase.Sky
public import OAI.NumberTheory.RankCircuits.HX.BarSaturation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

section
variable {G : Scale} {κ : Sig G} {C : HX G κ} [C.Rolls]
variable {X Y : C.Obj} {U : X.Sub} {V : Y.Sub}

/-- Index invariance through a square of near-full maps. -/
theorem tilt
    {B k m} (fx : X.Free B k) (fy : Y.Free B k) (fu : U.Free B m) (fv : V.Free B m)
    {f : X ⟶ₕ X} {g : Y ⟶ₕ Y} {a : X ⟶ₕ Y}
    (e : g.comp a = a.comp f)
    (a' : a.image U ≤ V) (g' : g.image V ≤ V)
    (hf : X.rollIm (B/2) ≤ f.range)
    (hg : Y.rollIm (B/2) ≤ g.range) (ha : Y.rollIm (B/2) ≤ a.range) :
    V.leak g.range = U.leak f.range := by
  have e' : g.image a.range = a.image f.range := by
    rw [Hom.range, ← Hom.image_comp,e,Hom.image_comp,Hom.image_top]
  have h := Hom.tiling fy fy fv fv hg g'
    (show Y.rollIm (B - B/2) ≤ a.range by rwa [show B-B/2=B/2 by ring])
  rw [e',Hom.tiling fx fy fu fv ha a'
    (show X.rollIm (B-B/2) ≤ f.range by rwa [show B-B/2=B/2 by ring])] at h
  linarith

end

namespace Plates
variable (z : Plates true) [Rooted z]
variable {s p m n} (hs : z.Live s) (hp : z.Has p)
variable (hm : z.Valid m) (hn : z.Valid n)
include hs hp hm

set_option maxHeartbeats 4000000 in
theorem pow_half {e} (he : z.Seat e) :
    (z.Y s p m).rollIm (z.B/2) ≤ (z.powY s p m e).range := by
  have : m.flag ≤ 1 := by rw [Mode.flag]; split <;> norm_num
  rw [show z.B/2 = z.G.res (z.bar/2) by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                                                          let q2 := z.toSettings
                                                          let q3 := q2.G
                                                          let q4 := q2.bar
                                                          let q5 := Scale.res q3 q4
                                                          have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                          let q7 := q5 / 2
                                                          let q8 := q4 / 2
                                                          let q9 := Scale.res q3 q8
                                                          have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                          let q12 := Tropic.Step.one q11
                                                          have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q2.u) q4 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                          let q14 := Scale.v q2.r
                                                          have q15 := Tropic.Step.cmp_link q11 q14 q4 q12 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                          let q16 := Scale.v q2.h
                                                          let q17 := Scale.v q3
                                                          let q18 := Scale.R.val q5
                                                          let q19 := q4 - q18
                                                          let q20 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q18 (@Scale.R.val q3 2)
                                                          let q21 := Scale.R.val q9
                                                          let q22 := Tropic.Op.sub q11 q20 q21
                                                          let q23 := q8 - q21
                                                          let q24 : (Tropic.Basis q11) := { base := 27, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q12) (Tropic.fork q11 1 (fun h => q16) fun h =>
                                                                                              Tropic.Step.cost q11 q16)) (Tropic.fork q11 3 (fun h => q17) (Tropic.fork q11 4 (fun h => Tropic.Step.cost q11 q17) fun h => q4)))
                                                                                              (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => q19) (Tropic.fork q11 7 (fun h => q18) fun h => q20)) (Tropic.fork q11 10 (Tropic.fork q11 9
                                                            (fun h => q8) fun h => q22) (Tropic.fork q11 11 (fun h => q21) fun h => q23))) }
                                                          have q25 := Tropic.spot_intro q11 q24 2 (Tropic.Step.cost q11 q16) 27 rfl rfl
                                                          let q26 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q14 q16) q17
                                                          have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q26)
                                                          have q28 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q27)
                                                          have q29 := @Iff.mp _ (¬Tropic.Cmp q11 q14 q16 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                          let q30 := Tropic.Step.two q11
                                                          have q31 := Tropic.Mag.weak q11 q24 q26 q30 q16 (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q11 q24 1 q16 27 rfl rfl) (Tropic.Step.cost q11 q16) (Tropic.Pack.spot
                                                            (Nat.pow 27 2)) q25 (Tropic.Step.cost_lb q11 q16) (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q11 q26)
                                                          have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 0 q12 27 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q28 _ q31)
                                                          have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Settings.on_h q2))) q15 _ q32 (@Tropic.checked q11 q24 _ 27 rfl rfl)
                                                          have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl)
                                                          have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q24 4 _ 27 rfl rfl) (@Tropic.Mag.rightMark q11 q26 _ q17 (Tropic.Mag.rootMark q11 q26))
                                                          have q36 := @Iff.mp _ (¬Tropic.Cmp q11 q16 q17 q12) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q2))
                                                          have q37 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q11 q24 3 q17 27 rfl rfl) _ _ (@Tropic.spot_intro q11 q24 4 _ 27 rfl rfl) (Tropic.Step.cost_lb q11 q17)
                                                            (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q11 q26)
                                                          have q38 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q34) _ (Tropic.Mag.plus _ _ _ _ q35 _ q37)
                                                          have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 3 q17 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                            (@Settings.on_h q2))) q15 _ q38 (@Tropic.checked q11 q24 _ 27 rfl rfl)
                                                          let q47 := Tropic.Op.inv q11 2
                                                          have q48 := Tropic.Op.flipMul q11 q18 q47 q20 (Tropic.Op.divRow q11 q18 2)
                                                          have q49 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q11 2)
                                                          have q50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q48 q49)
                                                          have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl)
                                                            (Tropic.Op.subRow q11 q4 q18)
                                                          have q66 := Tropic.Op.flipMul q11 q4 q47 q8 (Tropic.Op.divRow q11 q4 2)
                                                          have q67 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q66 q49)
                                                          have q68 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzNeg _ _ _ q67)
                                                          have q69 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q68)
                                                          have q72 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q11 q24 _ (@Tropic.Lin.rzNeg q11 q24 _ q50) _ (@Tropic.Lin.rzPlus q11 q24 _ (@Tropic.Lin.rzNeg q11 q24 _ q65) _ q67))
                                                          have q103 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzTimes q11 q24 _ (@Tropic.Lin.radd q11 q24 q22 _ (Tropic.spot_intro q11 q24 10 q22 27 rfl rfl) q21 _
                                                            (@Tropic.spot_intro q11 q24 11 q21 27 rfl rfl) q20 _ (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) (@Tropic.Op.subRow q11 q20 q21)) 2)
                                                          have q104 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q11 q24 _ (@Tropic.Lin.radd q11 q24 q23 _ (Tropic.spot_intro q11 q24 12 q23 27 rfl rfl) q21 _
                                                            (@Tropic.spot_intro q11 q24 11 q21 27 rfl rfl) q8 _ (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) (@Tropic.Op.subRow q11 q8 q21))) 2
                                                          have q105 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q67) _ q104
                                                          have q106 := Tropic.Lin.rzPlus _ _ _ q103 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q105)
                                                          let q113 := Scale.R.val q7
                                                          have q136 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                                          have q137 := @Iff.mp (0 < q4) (¬Tropic.Good q11 true true q4) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q4) q136
                                                          have q142 := Tropic.Mag.strong _ _ q17 _ _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@Params.gaps_d _))) q15
                                                          have q148 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) (@And.right _ _ (@Settings.on_r q2))
                                                            (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.leftMark _ _ _ _ q27)
                                                          have q151 := fun (q1 : ¬q7 = q9) => have q110 := (fun (q108 : Tropic.Good q11 false false q22) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q7 q9) (@Iff.mpr _ _
                                                            (@Tropic.Op.eqSub q11 q20 q21) q108)) :); have q114 := (fun (q112 : q113 = q21) => q1 (@Iff.mpr _ _ (@RTrop.eq q3 q7 q9) q112) :); have q115 := (Tropic.Op.impApp _ _
                                                            (@Scale.R.gap q3 q7 q9) (Iff.mpr (@Iff.refl _) q114) :); have q117 := (fun (q111 : ¬Tropic.Cmp q11 q17 q12 q22) => @Iff.mp _ (¬¬Grow q17 1 (q113 - q21)) (@Iff.refl _) q115
                                                            (@Iff.mpr _ _ (@Iff.refl _) q111) :); have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 10 q22 27 rfl rfl)
                                                            (Classical.byContradiction q117) q15 (Tropic.Mag.rootMark q11 q17) :); have q131 := (fun (q43 : Tropic.Promo q11 true q4 q18) => have q55 := (fun
                                                            (q46 : ¬Tropic.Promo q11 true q18 q20) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) q46 :); have q52 := (Tropic.Lin.times _ _ _ _
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q51 2 :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q50) _ q52 :);
                                                            (Tropic.Lin.finish q11 q24 true q18 true (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                            (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 27 8))) 2)) q53 0 (@Tropic.checked q11 q24 _ 27 rfl rfl) (Tropic.Step.promo_sign _ _ _ _ q43) :) :); have q56 := (Tropic.Step.promo_cmp _ _ _ _
                                                            (Classical.byContradiction q55) :); have q57 := (Tropic.Step.cmp_link _ q30 _ _ (Tropic.Step.promo_cmp _ _ _ _ q43) (Tropic.Step.cmp_z _ _ _ _ q13) :);
                                                            have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) (@Scale.R.mod q3 q7)
                                                            (Tropic.Step.cmp_link _ q30 _ _ q56 q57) (Tropic.Mag.rootMark q11 q17) :); have q59 := (Tropic.Mag.plus _ _ _ _ q58 _ (@Tropic.Mag.plus q11 q24 q17 _
                                                            (@Tropic.Mag.weak q11 q24 q17 q30 q4 _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) q18 _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q43)
                                                            (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q11 q17)) _ (@Tropic.Mag.weak q11 q24 q17 q30 q18 _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) q20 _
                                                            (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) q56 q57 (@Tropic.Mag.twoMark q11 q17))) :); have q61 := (fun (q45 : ¬Tropic.Cmp q11 q17 q4 q12) =>
                                                            have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) q45 q15 _ q59
                                                            (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) (Classical.byContradiction q61) :);
                                                            have q63 := (@Iff.mp _ (¬Tropic.Cmp q11 q17 q12 q19) (@Iff.refl _) q62 :); have q77 := (fun (q73 : Tropic.Promo q11 false q20 q19) => have q74 := (Tropic.Step.cmp_link _ q30 _ _
                                                            (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_link _ q30 _ _ q56 q57) :); have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q24 q17 _
                                                            (@Tropic.Mag.strong q11 q24 q17 _ q12 _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q4 _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) q13 q15) _
                                                            (@Tropic.Mag.weak q11 q24 q17 q30 q4 _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) q18 _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q43)
                                                            (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.twoMark q11 q17))) _ (@Tropic.Mag.plus q11 q24 q17 _ (@Tropic.Mag.weak q11 q24 q17 q30 q20 _
                                                            (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) q19 _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q73) (Tropic.Step.cmp_link _ q30 _ _ q56 q57)
                                                            (@Tropic.Mag.twoMark q11 q17)) _ (@Tropic.Mag.weak q11 q24 q17 q30 q18 _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) q20 _ (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) q56 q57
                                                            (@Tropic.Mag.twoMark q11 q17))) :); have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) _ _
                                                            (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q63 q74 _ q75 (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q76 :) :);
                                                            have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q77 :); have q82 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q55) :);
                                                            have q84 := (fun (q71 : ¬Tropic.Promo q11 true q20 q8) => have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) q71 :);
                                                            have q80 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q79 2 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                            (Nat.pow 27 6)) q78 _ q80 :); (Tropic.Lin.finish q11 q24 true q20 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 27 7)) 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 27 5)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) 2)))
                                                            (Tropic.Lin.plus _ _ _ _ _ q72 _ q81) 1 (@Tropic.checked q11 q24 _ 27 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84) :);
                                                            have q86 := (Tropic.Step.cmp_link _ q30 _ _ q85 (Tropic.Step.cmp_link _ q30 _ _ q56 q57) :); have q94 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q84) :);
                                                            have q99 := (fun (q44 : ¬Tropic.Cmp q11 q17 q8 q12) => have q89 := (fun (q70 : Tropic.Cmp q11 q30 q8 q20) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) q70 q86 (Tropic.Mag.twoMark q11 q17) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) q44 q15 _ (Tropic.Mag.plus _ _ _ _ q58 _ q87)
                                                            (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :) :); have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                            (Tropic.spot_intro q11 q24 8 q20 27 rfl rfl) q89 :); have q91 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q90 2 :); have q96 := (fun
                                                            (q64 : ¬Tropic.Promo q11 true q8 q19) => have q92 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q64 :);
                                                            have q93 := (Tropic.Lin.plus _ _ _ _ _ q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q92 :); (Tropic.Lin.finish q11 q24 true q8 true (Tropic.Pack.spot (Nat.pow 27 9))
                                                            (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap
                                                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 5)) 1)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) 2) (Tropic.Pack.swap
                                                            (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q69 _ q93) 1 (@Tropic.checked q11 q24 _ 27 rfl rfl) q94 :) :); have q97 := (Tropic.Step.promo_cmp _ _ _ _
                                                            (Classical.byContradiction q96) :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q63
                                                            (Tropic.Step.cmp_link _ q30 _ _ q97 q86) _ (@Tropic.Mag.plus q11 q24 q17 _ (@Tropic.Mag.strong q11 q24 q17 q17 q12 _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q8 _
                                                            (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) q44 q15) _ (@Tropic.Mag.weak q11 q24 q17 q30 q8 _ (Tropic.spot_intro q11 q24 9 q8 27 rfl rfl) q19 _
                                                            (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q97 q86 (Tropic.Mag.twoMark q11 q17))) (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q98 :) :);
                                                            have q100 := (Tropic.Op.impApp _ _ (@Scale.res_approx q3 q8) (Classical.byContradiction q99) :); have q101 := (@Iff.mp _ (¬Tropic.Cmp q11 q17 q12 q23) (@Iff.refl _) q100 :);
                                                            have q121 := (fun (q107 : Tropic.Cmp q11 q30 q22 q19) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q24 10 q22 27 rfl rfl) _ _
                                                            (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q107 q110 (Tropic.Mag.twoMark q11 q17) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q63 (Tropic.Step.cmp_link _ _ _ _ q107 q110) _ (Tropic.Mag.plus _ _ _ _ q118 _ q119)
                                                            (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q120 :) :); have q122 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q121 :); have q128 := (fun (q102 : ¬Tropic.Cmp q11 q30 q22 q23) => have q123 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q11 q24 12 q23 27 rfl rfl) q102 :); have q124 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) q123 2 :); have q125 := (Tropic.Lin.plus _ _ _ _
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q122 _ q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q22 _ q106) _ q125 :);
                                                            (Tropic.Lin.finish q11 q24 false q22 false (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q11 q24 10 q22 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 8)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 1))) (Tropic.Pack.times
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))
                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 27 5)) 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 11)))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.times (Tropic.Pack.spot
                                                            (Nat.pow 27 12)) 2))) q126 1 (@Tropic.checked q11 q24 _ 27 rfl rfl) q110 :) :); have q129 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q128) q110 :);
                                                            have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q24 12 q23 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q101 q129 _
                                                            (@Tropic.Mag.plus q11 q24 q17 _ q118 _ (@Tropic.Mag.weak q11 q24 q17 q30 q22 _ (Tropic.spot_intro q11 q24 10 q22 27 rfl rfl) q23 _ (Tropic.spot_intro q11 q24 12 q23 27 rfl rfl)
                                                            (Classical.byContradiction q128) q110 (Tropic.Mag.twoMark q11 q17))) (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q130 :) :);
                                                            have q132 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) q131 :); have q139 := (fun (q42 : ¬Tropic.Promo q11 true q4 q19) =>
                                                            have q133 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q42 :); have q134 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                            (Nat.pow 27 7))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q24 _ q4 _
                                                            (@Tropic.Lin.radd q11 q24 q19 _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q18 _ (@Tropic.spot_intro q11 q24 7 q18 27 rfl rfl) q4 _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl)
                                                            (@Tropic.Op.subRow q11 q4 q18))) _ q134 :); (Tropic.Lin.finish q11 q24 true q4 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) q135 0 (@Tropic.checked q11 q24 _ 27 rfl rfl) q137 :) :);
                                                            have q140 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q139) :); have q141 := (Tropic.Step.cmp_link _ q30 _ _ q140 (Tropic.Step.cmp_z _ _ _ _ q13) :);
                                                            have q143 := (Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) q140 (Tropic.Step.cmp_z _ _ _ _ q13)
                                                            (Tropic.Mag.twoMark q11 q17) :); have q145 := (fun (q41 : ¬Tropic.Cmp q11 q17 q12 q19) => have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q11 q24 6 q19 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) q41 q141 _ (Tropic.Mag.plus _ _ _ _ q142 _ q143)
                                                            (@Tropic.checked q11 q24 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q144 :) :); have q147 := (fun (q40 : Tropic.Cmp q11 q17 q4 q12) => @Iff.mp _ (¬Tropic.Cmp q11 q17 q12 q19)
                                                            (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q3 q4) q40) (Classical.byContradiction q145) :); have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q11 q24 0 q12 27 rfl rfl) _ _ (Tropic.spot_intro q11 q24 5 q4 27 rfl rfl) q147 q15 _ q148 (@Tropic.checked q11 q24 _ 27 rfl rfl) :);
                                                            have q150 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q39) q149 :); (Tropic.Mag.finish _ _ q150 :)
                                                          exact Classical.byContradiction q151)]
  exact z.le_powY_range hs hp hm (by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := z.toSettings
                                      let q3 := q2.G
                                      let q4 := q2.bar
                                      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q6 := q4 / 2
                                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                      let q9 := Tropic.Step.one q8
                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q2.u) q4 q9) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                      let q11 := Scale.v q2.r
                                      have q12 := Tropic.Step.cmp_link q8 q11 q4 q9 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                      let q13 := Scale.v q2.h
                                      let q14 := Scale.v q3
                                      let q15 : (Tropic.Basis q8) := { base := 7, env := Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q6) fun h => q4)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q13)
                                        fun h => Tropic.Step.cost q8 q13) (Tropic.fork q8 5 (fun h => q14) fun h => Tropic.Step.cost q8 q14)) }
                                      let q16 := Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q11) q13
                                      have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q16)
                                      have q18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl) (And.right (Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                        (Tropic.Mag.rightMark _ _ _ _ q17)
                                      let q20 := Tropic.Step.two q8
                                      have q21 := Tropic.Op.flipMul q8 q4 (Tropic.Op.inv q8 2) q6 (Tropic.Op.divRow q8 q4 2)
                                      have q22 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                      have q23 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q21 q22)
                                      have q24 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q23)
                                      have q30 := Tropic.checked q8 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 7 1)))))) 7 rfl rfl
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
                                      have q46 := fun (q1 : ¬Scale.Mod q3 q6) => have q28 := (fun (q19 : ¬Tropic.Cmp q8 q20 q6 q4) => have q25 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) q19 :);
                                        have q26 := (Tropic.Lin.plus q8 q15 false q6 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                        (Nat.pow 7 2)) 1)))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q25 :); (Tropic.Lin.finish _ _ _ _ true _ (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) _ q26 1
                                        (@Tropic.checked q8 q15 _ 7 rfl rfl) (Tropic.Step.cmp_z q8 q14 q6 q9 q1) :) :); have q29 := (Tropic.Mag.weak q8 q15 q16 q20 q6 (Tropic.Pack.spot (Nat.pow 7 1))
                                        (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) q4 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q8 q15 2 q4 7 rfl rfl) (Classical.byContradiction q28) (Tropic.Step.cmp_z q8 q14 q6 q9 q1)
                                        (Tropic.Mag.twoMark q8 q16) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q15 0 q9 7 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q6 7 rfl rfl) q1 q12 _
                                        (Tropic.Mag.plus _ _ _ _ q18 _ q29) q30 :); have q45 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q38) q44 :); (Tropic.Mag.finish _ _ q45 :)
                                      exact Classical.byContradiction q46)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 := z.toParams
                                                                                 let q3 := q2.toSettings
                                                                                 let q4 := Scale.v q3.sharp
                                                                                 let q5 := HPrime.log p
                                                                                 let q6 := Slot.t s * q5
                                                                                 let q7 := q6 * Mode.flag m
                                                                                 let q8 := Params.fare q2 p (hnatCast e) + q7
                                                                                 let q9 := q3.bar
                                                                                 have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                 let q11 := q9 / 2
                                                                                 let q12 := q11 * Slot.a s
                                                                                 have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q15 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q14 }
                                                                                 let q16 := Tropic.Step.two q15
                                                                                 let q17 := q8 - q12
                                                                                 let q18 := max q17 0
                                                                                 let q19 := Tropic.Step.zero q15
                                                                                 let q20 := Tropic.Op.sub q15 q18 q19
                                                                                 let q21 : (Hy ℝ) := hintCast (hnatCast e)
                                                                                 let q22 := q21 * q5
                                                                                 let q23 : (Hy ℝ) := hnatCast q3.n
                                                                                 let q24 := (Slot.a s)⁻¹
                                                                                 let q25 := Params.slotCap q2
                                                                                 let q26 := Tropic.Op.sub q15 q24 q25
                                                                                 let q27 := Tropic.Step.one q15
                                                                                 let q28 := Tropic.Op.inv q15 q23
                                                                                 let q29 := HB.a (Slot.I s)
                                                                                 let q30 := Params.floorWide q2
                                                                                 let q31 := Scale.v (Params.d q2)
                                                                                 let q32 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                                 let q33 := Tropic.Op.inv q15 2
                                                                                 let q34 := Tropic.Op.sub q15 q32 q5
                                                                                 let q35 := Tropic.Op.sub q15 (Slot.t s) q25
                                                                                 let q36 := Tropic.Op.sub q15 (Mode.flag m) q27
                                                                                 let q37 : (Tropic.Basis q15) := { base := 33, env := Tropic.fork q15 16 (Tropic.fork q15 7 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h =>
                                                                                                                     q20) fun h => q19) (Tropic.fork q15 2 (fun h => q18) fun h => q22 / q23)) (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h =>
                                                                                                                     q7) fun h => q8) (Tropic.fork q15 6 (fun h => q17) fun h => q12))) (Tropic.fork q15 11 (Tropic.fork q15 9
                                                                                                                     (Tropic.fork q15 8 (fun h => Tropic.Op.sub q15 q18 q17) fun h => q11) (Tropic.fork q15 10 (fun h => q9) fun h => q26))
                                                                                                                     (Tropic.fork q15 13 (Tropic.fork q15 12 (fun h => q25) fun h => q24) (Tropic.fork q15 14 (fun h => q27) (Tropic.fork q15 15
                                                                                                                     (fun h => q21) fun h => q5))))) (Tropic.fork q15 24 (Tropic.fork q15 20 (Tropic.fork q15 18 (Tropic.fork q15 17 (fun h =>
                                                                                   q22) fun h => q28) (Tropic.fork q15 19 (fun h => q29) fun h => q21 / q23)) (Tropic.fork q15 22 (Tropic.fork q15 21 (fun h => Tropic.Step.cost q15 q25)
                                                                                   fun h => q30) (Tropic.fork q15 23 (fun h => Tropic.Step.cost q15 q30) fun h => q31))) (Tropic.fork q15 28 (Tropic.fork q15 26 (Tropic.fork q15 25 (fun h =>
                                                                                   Tropic.Step.cost q15 q31) fun h => q32) (Tropic.fork q15 27 (fun h => q33) fun h => q34)) (Tropic.fork q15 30 (Tropic.fork q15 29 (fun h => q35) fun h =>
                                                                                   Slot.t s) (Tropic.fork q15 31 (fun h => q36) (Tropic.fork q15 32 (fun h => Mode.flag m) fun h => q6))))) }
                                                                                 have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q37 6 q17 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 7 q12 33 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q15 q37 5 q8 33 rfl rfl) (Tropic.Op.subRow q15 q8 q12)
                                                                                 have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q15 q37 8 _ 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 6 q17 33 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q15 q37 2 q18 33 rfl rfl) (Tropic.Op.subRow q15 q18 q17)
                                                                                 have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ q39
                                                                                 have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q15 _ _ _ (@Tropic.spot_intro q15 _ 3 _ 33 rfl rfl) q7 _ (@Tropic.spot_intro q15 _ 4 q7 33 rfl rfl) q8 _
                                                                                   (@Tropic.spot_intro q15 _ 5 q8 33 rfl rfl) rfl) _ q40
                                                                                 let q43 := Scale.v q3.u
                                                                                 have q44 := @Iff.mp _ (¬Tropic.Cmp q15 q43 q9 q27) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                                                                                 have q45 := Tropic.Step.cmp_link q15 (Scale.v q3.r) q9 q27 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q44)
                                                                                 have q48 := Tropic.Op.flipMul q15 q9 q33 q11 (Tropic.Op.divRow q15 q9 2)
                                                                                 have q49 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q15 2)
                                                                                 have q50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q15 q37 9 q11 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 10 q9 33 rfl rfl) _ _
                                                                                   (Tropic.Op.scaleMul _ _ _ _ _ _ q48 q49)
                                                                                 have q54 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                 have q55 := @Iff.mp (0 < q9) (¬Tropic.Good q15 true true q9) (Tropic.Op.ltNot q15 q19 q9) q54
                                                                                 have q57 := fun (q47 : ¬Tropic.Promo q15 true q9 q11) => have q51 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q37 9 q11 33 rfl rfl) q47 :);
                                                                                   have q52 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) q51 2 :); have q53 := (Tropic.Lin.plus _ _ _ _ _
                                                                                   (Tropic.Lin.ofZero _ _ true q9 _ q50) _ q52 :);
                                                                                   (Tropic.Lin.finish q15 q37 true q9 true (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.spot_intro q15 q37 10 q9 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 10)) 1))) (Tropic.Pack.times
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))) 2)) q53 0 (@Tropic.checked q15 q37 _ 33 rfl rfl) q55 :)
                                                                                 have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                                                 have q59 := Tropic.Step.cmp_link _ q16 _ _ q58 (Tropic.Step.cmp_z _ _ _ _ q44)
                                                                                 have q64 := fun (q60 : Tropic.Good q15 false false q29) => have q61 := (Iff.mpr (Tropic.Step.inv_good q15 q29 q24 rfl false false) q60 :); have q62 := (Iff.mp
                                                                                   (Tropic.Step.inv_good q15 q29 q24 rfl true true) (Tropic.Step.of_zero q15 q24 true q61) :);
                                                                                   (@Iff.mp (0 < q29) (¬Tropic.Good q15 true true q29) (Tropic.Op.ltNot q15 q19 q29) (HB.a_pos (Slot.I s)) q62 :)
                                                                                 let q68 := Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q31 q25) q30) q43
                                                                                 have q72 := Tropic.Mag.ofUnit _ _ q68 _ (@Tropic.Mag.negUnit q15 q37 _ (@Tropic.Mag.ofMul q15 q37 q11 _ (Tropic.spot_intro q15 q37 9 q11 33 rfl rfl) q29 _
                                                                                   (@Tropic.spot_intro q15 q37 19 q29 33 rfl rfl) q12 _ (Tropic.spot_intro q15 q37 7 q12 33 rfl rfl) rfl (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64)))
                                                                                 have q73 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q15 q37 19 q29 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 13 q24 33 rfl rfl) rfl q64
                                                                                 have q78 := @Iff.mp _ (¬Tropic.Cmp q15 q4 q23 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                                 have q80 := fun (q77 : Tropic.Good q15 false false q28) => have q79 := (Iff.mp (Tropic.Step.inv_good q15 q23 q28 rfl false false) q77 :);
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q78 q79 :)
                                                                                 have q86 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 q68 _ q30 (@Tropic.Mag.leftMark q15 q68 _ q43 (@Tropic.Mag.rootMark q15 q68)))
                                                                                 have q88 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 q68 _ q30 (@Tropic.Mag.leftMark q15 q68 _ q43 (@Tropic.Mag.rootMark q15 q68)))
                                                                                 have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q37 21 _ 33 rfl rfl) q88
                                                                                 have q90 := @Iff.mp _ (¬Tropic.Cmp q15 q43 q25 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                 have q91 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) _ _ (@Tropic.spot_intro q15 q37 21 _ 33 rfl rfl)
                                                                                   (Tropic.Step.cost_lb q15 q25) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q15 q68)
                                                                                 have q94 := Tropic.Op.scaleMul _ _ _ q32 _ _ (Tropic.Op.divRow q15 q27 2) (Tropic.Op.oneRow q15)
                                                                                 have q95 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q15 q37 26 q32 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 27 q33 33 rfl rfl) _ _ q94
                                                                                 have q96 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q37 28 q34 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 16 q5 33 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q15 q37 26 q32 33 rfl rfl) (Tropic.Op.subRow q15 q32 q5)
                                                                                 have q97 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q95 _ q96)
                                                                                 have q99 := @Iff.mp _ (Tropic.Good q15 true true q34) (Tropic.Op.leSub q15 q32 q5) (And.left (HPrime.log_bounds p))
                                                                                 have q100 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q15 q37 28 q34 33 rfl rfl) q99
                                                                                 have q103 := fun (q93 : ¬Tropic.Promo q15 true q33 q5) => have q98 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q37 16 q5 33 rfl rfl) q93 :);
                                                                                   have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) q98 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 33 28))) q100 :); (Tropic.Lin.finish q15 q37 true q33 true (Tropic.Pack.spot (Nat.pow 33 27)) (Tropic.spot_intro q15 q37 27 q33 33 rfl rfl)
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 26)) 1)
                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 27)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                 (Tropic.Pack.spot (Nat.pow 33 28)) (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 26)))))
                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 28)))))
                                                                                                                 (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 0 (@Tropic.checked q15 q37 _ 33 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q49) :)
                                                                                 have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
                                                                                 have q107 := fun (q105 : Tropic.Good q15 false false q33) => Tropic.Op.scalePos _ _ _ _ q49 (Tropic.Step.of_zero _ _ true q105)
                                                                                 have q108 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q37 16 q5 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) (@Tropic.Op.impApp _ _
                                                                                   (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q16 _ _ q104 q107) (@Tropic.Mag.rightMark q15 q68 _ q43 (@Tropic.Mag.rootMark q15 q68))
                                                                                 have q109 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q15 q37 10 q9 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 9 q11 33 rfl rfl) q58
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q15 q68)
                                                                                 have q112 := @Iff.mp _ (Tropic.Good q15 true true q26) (Tropic.Op.leSub q15 q24 q25) (@And.left _ _ (@And.right _ _ hs))
                                                                                 have q113 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q15 q37 11 q26 33 rfl rfl) q112
                                                                                 have q118 := fun (q116 : Tropic.Good q15 true true q24) => @Iff.mp (0 < q29) (¬Tropic.Good q15 true true q29) (Tropic.Op.ltNot q15 q19 q29) (HB.a_pos
                                                                                   (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q15 q29 q24 rfl true true) q116)
                                                                                 have q120 := fun (q110 : ¬Tropic.Promo q15 true q24 q25) => have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) q110 :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q111
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q37 _ q24 _
                                                                                   (@Tropic.Lin.radd q15 q37 q26 _ (@Tropic.spot_intro q15 q37 11 q26 33 rfl rfl) q25 _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) q24 _
                                                                                   (Tropic.spot_intro q15 q37 13 q24 33 rfl rfl) (@Tropic.Op.subRow q15 q24 q25))) _ q114 :);
                                                                                   (Tropic.Lin.finish q15 q37 true q24 true (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.spot_intro q15 q37 13 q24 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) q115 0
                                                                                      (@Tropic.checked q15 q37 _ 33 rfl rfl) q118 :)
                                                                                 have q121 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120)
                                                                                 have q124 := fun (q122 : Tropic.Good q15 false false q24) => @Iff.mp (0 < q29) (¬Tropic.Good q15 true true q29) (Tropic.Op.ltNot q15 q19 q29) (HB.a_pos
                                                                                   (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q15 q29 q24 rfl true true) (@Tropic.Step.of_zero q15 q24 _ q122))
                                                                                 have q125 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q15 q37 13 q24 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) q121 q124
                                                                                   (Tropic.Mag.twoMark q15 q68)
                                                                                 have q130 := @Iff.mp _ (¬Tropic.Cmp q15 q25 q30 q27) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                 have q131 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl)
                                                                                 have q132 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q37 23 _ 33 rfl rfl) (@Tropic.Mag.rightMark q15 q68 _ q30 (@Tropic.Mag.leftMark q15 q68 _ q43
                                                                                   (@Tropic.Mag.rootMark q15 q68)))
                                                                                 have q133 := @Iff.mp _ (¬Tropic.Cmp q15 q43 q30 q27) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                 have q134 := Tropic.Mag.weak _ _ _ q16 _ _ (Tropic.spot_intro q15 q37 22 q30 33 rfl rfl) _ _ (@Tropic.spot_intro q15 q37 23 _ 33 rfl rfl)
                                                                                   (Tropic.Step.cost_lb q15 q30) (Tropic.Step.cmp_z _ _ _ _ q133) (Tropic.Mag.twoMark q15 q68)
                                                                                 have q135 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q131) _ (Tropic.Mag.plus _ _ _ _ q132 _ q134)
                                                                                 have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 22 q30 33 rfl rfl) q130 q45 _ q135
                                                                                   (@Tropic.checked q15 q37 _ 33 rfl rfl)
                                                                                 have q137 := @Iff.mp _ (¬Tropic.Cmp q15 q30 q31 q27) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                 have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q131) _ (@Tropic.Mag.plus q15 q37 q68 _ (@Tropic.Mag.marked q15 q37 q68 q31 _
                                                                                   (@Tropic.spot_intro q15 q37 25 _ 33 rfl rfl) q86) _ (@Tropic.Mag.weak q15 q37 q68 q16 q31 _ (Tropic.spot_intro q15 q37 24 q31 33 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q15 q37 25 _ 33 rfl rfl) (@Tropic.Step.cost_lb q15 q31) (@Tropic.Step.cmp_z q15 q30 q31 q27 q137) (Tropic.Mag.twoMark q15 q68)))
                                                                                 have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 24 q31 33 rfl rfl) q137 q45 _ q138
                                                                                   (@Tropic.checked q15 q37 _ 33 rfl rfl)
                                                                                 have q142 := fun (q42 : Tropic.Promo q15 true q12 (q22 / q23)) => have q66 := (fun (q46 : Tropic.Good q15 false false q22) => Tropic.Step.cmp_link _ q16 _ _
                                                                                   (@Tropic.Step.promo_cmp q15 q12 _ _ q42) (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64) (@Tropic.Step.prod_left q15 q22 q28 _
                                                                                   (@Tropic.Op.divRow q15 q22 q23) q46) :); have q67 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q37 15 q21 33 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q15 q37 16 q5 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 17 q22 33 rfl rfl) rfl q66 :); have q69 := (Tropic.Mag.ofUnit _ _ q68 _
                                                                                   (@Tropic.Mag.ofMul q15 q37 q22 _ (Tropic.spot_intro q15 q37 17 q22 33 rfl rfl) q28 _ (@Tropic.spot_intro q15 q37 18 q28 33 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q15 q37 3 _ 33 rfl rfl) (@Tropic.Op.divRow q15 q22 q23) (@Tropic.Step.cmp_link q15 q16 q12 _ (@Tropic.Step.promo_cmp q15 q12 _ _ q42)
                                                                                   (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64))) :); have q70 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q67) _ q69 :);
                                                                                   have q71 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q37 _ _ (@Tropic.Mag.negUnit q15 q37 _ (@Tropic.Mag.ofOne q15 q37 _
                                                                                   (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl)))) _ q70 :); have q76 := (fun (q74 : Tropic.Good q15 false false q21) => Tropic.Step.cmp_link _ q16 _ _
                                                                                   (@Tropic.Step.promo_cmp q15 q12 _ _ q42) (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64) (@Tropic.Step.prod_left q15 q22 q28 _
                                                                                   (@Tropic.Op.divRow q15 q22 q23) (@Tropic.Step.prod_left q15 q21 q5 q22 rfl q74)) :); have q81 := (Tropic.Step.prod_nz q15 q21 q28 (q21 / q23)
                                                                                   (Tropic.Op.divRow q15 q21 q23) q76 q80 :); have q82 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q37 15 q21 33 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q15 q37 18 q28 33 rfl rfl) _ _ (@Tropic.spot_intro q15 q37 20 _ 33 rfl rfl) (Tropic.Op.divRow q15 q21 q23) q81 :);
                                                                                   have q83 := (Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q82) :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q73) _ q83 :);
                                                                                   have q85 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q72 _ q84) :); have q87 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                   (@Tropic.spot_intro q15 q37 20 _ 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) he q81 q86 :); have q92 := (Tropic.Mag.plus _ _ _ _ q87 _
                                                                                   (Tropic.Mag.plus _ _ _ _ q89 _ q91) :); have q126 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q15 q37 q68 q16 q12 _
                                                                                   (Tropic.spot_intro q15 q37 7 q12 33 rfl rfl) _ _ (@Tropic.spot_intro q15 q37 3 _ 33 rfl rfl) (@Tropic.Step.promo_cmp q15 q12 _ _ q42)
                                                                                   (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64) (Tropic.Mag.twoMark q15 q68)) _ q125 :); have q127 := (Tropic.Mag.plus _ _ _ _
                                                                                   (Tropic.Mag.plus _ _ _ _ q108 _ q109) _ q126 :); have q128 := (Tropic.Mag.plus _ _ _ _ q85 _ (Tropic.Mag.plus _ _ _ _ q92 _ q127) :);
                                                                                   have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 10 q9 33 rfl rfl) (@Iff.mp _ _
                                                                                   (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q45 _ q128 (@Tropic.checked q15 q37 _ 33 rfl rfl) :); have q140 := (Tropic.Mag.joinOut _ _ _ _
                                                                                   (Tropic.Mag.joinOut _ _ _ _ q129 q136) q139 :); have q141 := (Tropic.Mag.joinOut _ _ _ _ q140 (@Tropic.Mag.forceOut q15 q37 q68 q43 q27 _
                                                                                   (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) q25 _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) q90 q45 _ (@Tropic.Mag.plus q15 q37 q68 _
                                                                                   (Tropic.Mag.ofUnit _ _ q68 _ q131) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)) (@Tropic.checked q15 q37 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ q141 :)
                                                                                 have q143 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q15 q37 3 _ 33 rfl rfl) q142
                                                                                 have q144 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q41) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3))) q143
                                                                                 have q146 := Tropic.Mag.ofUnit _ _ q68 _ (Tropic.Mag.negUnit _ _ _ q131)
                                                                                 have q147 := Tropic.spot_intro q15 q37 30 (Slot.t s) 33 rfl rfl
                                                                                 have q150 := fun (q148 : Tropic.Good q15 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q15 true true (Slot.t s)) (Tropic.Op.ltNot q15 q19
                                                                                   (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q15 (Slot.t s) true q148)
                                                                                 have q151 := Tropic.Step.prod_nz q15 (Slot.t s) q5 q6 rfl q150 (Tropic.Step.cmp_link _ q16 _ _ q104 q107)
                                                                                 have q152 := Tropic.Mag.ofMul _ _ _ _ q147 _ _ (Tropic.spot_intro q15 q37 16 q5 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 33 q6 33 rfl rfl) rfl q151
                                                                                 have q153 := Tropic.spot_intro q15 q37 32 (Mode.flag m) 33 rfl rfl
                                                                                 have q160 := @Iff.mp _ (Tropic.Good q15 true true q35) (Tropic.Op.leSub q15 (Slot.t s) q25) (@And.right _ _ (@And.right _ _ hs))
                                                                                 have q161 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q15 q37 29 q35 33 rfl rfl) q160
                                                                                 have q165 := fun (q158 : ¬Tropic.Cmp q15 q16 (Slot.t s) q25) => have q159 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                   (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) q158 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) q159
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))) q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q37 _ _ _
                                                                                   (@Tropic.Lin.radd q15 q37 q35 _ (@Tropic.spot_intro q15 q37 29 q35 33 rfl rfl) q25 _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) _ _ q147
                                                                                   (@Tropic.Op.subRow q15 _ q25))) _ q162 :); (Tropic.Lin.finish q15 q37 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 33 30)) q147 (Tropic.Pack.plus
                                                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 29)) (Tropic.Pack.spot (Nat.pow 33 12)))
                                                                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 30)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                 (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 29))))) q163 0
                                                                                                                                 (@Tropic.checked q15 q37 _ 33 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q15 q19 (Slot.t s)) (Slot.t_pos s)) :)
                                                                                 have q166 := Tropic.Mag.weak _ _ _ _ _ _ q147 _ _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) (Classical.byContradiction q165) q150
                                                                                   (Tropic.Mag.twoMark q15 q68)
                                                                                 have q169 := @Iff.mp (Mode.flag m ≤ 1) (Tropic.Good q15 true true q36) (Tropic.Op.leSub q15 (Mode.flag m) q27) this
                                                                                 have q170 := Tropic.Lin.ofGood _ _ _ (Mode.flag m) _ _ _ (Tropic.spot_intro q15 q37 31 q36 33 rfl rfl) q169
                                                                                 have q176 := fun (q174 : ¬Tropic.Good q15 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q15 true true (Slot.t s)) (Tropic.Op.ltNot q15 q19
                                                                                   (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q174)
                                                                                 have q179 := fun (q177 : ¬Tropic.Good q15 true false q5) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q103) (Tropic.Step.sign_cover _ _ q177)
                                                                                 have q180 := Tropic.Step.prod_sign q15 (Slot.t s) q5 q6 rfl false false (Classical.byContradiction q176) (Classical.byContradiction q179)
                                                                                 have q195 := fun (q145 : Tropic.Promo q15 true q12 q7) => have q154 := (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q145)
                                                                                   (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64) :); have q155 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q15 q37 33 q6 33 rfl rfl) _ _ q153 _ _
                                                                                   (Tropic.spot_intro q15 q37 4 q7 33 rfl rfl) rfl q154 :); have q156 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q68 _ q152) _
                                                                                   (Tropic.Mag.ofUnit _ _ q68 _ q155) :); have q157 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q146 _ q156) _ (@Tropic.Mag.plus q15 q37 q68 _ q72 _
                                                                                   (@Tropic.Mag.plus q15 q37 q68 _ (Tropic.Mag.ofUnit _ _ q68 _ q73) _ (@Tropic.Mag.times q15 q37 q68 _ q89 2))) :); have q182 := (fun
                                                                                   (q173 : Tropic.Good q15 true true (Mode.flag m)) => have q181 := (Tropic.Step.prod_sign q15 q6 (Mode.flag m) q7 rfl false true q180 q173 :);
                                                                                   (Tropic.Step.promo_sign _ _ _ _ q145 q181 :) :); have q184 := (fun (q167 : ¬Tropic.Cmp q15 q16 (Mode.flag m) q27) =>
                                                                                   have q168 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) q167 :); have q171 := (Tropic.Lin.plus q15 q37 true
                                                                                   (Mode.flag m) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q168 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))) q170 :);
                                                                                   have q172 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q37 _ _ _ (@Tropic.Lin.radd q15 q37 q36 _
                                                                                   (@Tropic.spot_intro q15 q37 31 q36 33 rfl rfl) q27 _ (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) _ _ q153 (@Tropic.Op.subRow q15 _ q27))) _ q171 :);
                                                                                   (Tropic.Lin.finish q15 q37 true (Mode.flag m) true (Tropic.Pack.spot (Nat.pow 33 32)) q153 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 33 31)) (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 32)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 31))))) q172 0
                                                                                   (@Tropic.checked q15 q37 _ 33 rfl rfl) q182 :) :); have q188 := (fun (q185 : Tropic.Good q15 false false (Mode.flag m)) =>
                                                                                   have q186 := (Tropic.Step.prod_right q15 q6 (Mode.flag m) q7 rfl q185 :); (Tropic.Step.cmp_link _ q16 _ _ (Tropic.Step.promo_cmp _ _ _ _ q145)
                                                                                   (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64) q186 :) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ q153 _ _
                                                                                   (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) (Classical.byContradiction q184) q188 (Tropic.Mag.twoMark q15 q68) :); have q190 := (Tropic.Mag.plus _ _ _ _
                                                                                   (@Tropic.Mag.plus q15 q37 q68 _ (@Tropic.Mag.weak q15 q37 q68 q16 q12 _ (Tropic.spot_intro q15 q37 7 q12 33 rfl rfl) q7 _
                                                                                   (Tropic.spot_intro q15 q37 4 q7 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q145) (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64)
                                                                                   (Tropic.Mag.twoMark q15 q68)) _ q125) _ (Tropic.Mag.plus _ _ _ _ q166 _ q189) :); have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q37 q68 _
                                                                                   (@Tropic.Mag.times q15 q37 q68 _ q91 2) _ (Tropic.Mag.plus _ _ _ _ q108 _ q109)) _ q190 :); have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 10 q9 33 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                                                   (@Params.gaps_d q2))) q45 _ (Tropic.Mag.plus _ _ _ _ q157 _ q191) (@Tropic.checked q15 q37 _ 33 rfl rfl) :); have q193 := (Tropic.Mag.joinOut _ _ _ _
                                                                                   (Tropic.Mag.joinOut _ _ _ _ q192 q136) q139 :); have q194 := (Tropic.Mag.joinOut _ _ _ _ q193 (@Tropic.Mag.forceOut q15 q37 q68 q43 q27 _
                                                                                   (Tropic.spot_intro q15 q37 14 q27 33 rfl rfl) q25 _ (Tropic.spot_intro q15 q37 12 q25 33 rfl rfl) q90 q45 _ (@Tropic.Mag.plus q15 q37 q68 _
                                                                                   (Tropic.Mag.ofUnit _ _ q68 _ q131) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)) (@Tropic.checked q15 q37 _ 33 rfl rfl)) :); (Tropic.Mag.finish _ _ q194 :)
                                                                                 have q196 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q37 4 q7 33 rfl rfl) q195
                                                                                 have q199 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q15 q37 _ (@Tropic.Lin.radd q15 q37 q20 _ (@Tropic.spot_intro q15 q37 0 q20 33 rfl rfl) q19 _
                                                                                   (@Tropic.spot_intro q15 q37 1 q19 33 rfl rfl) q18 _ (Tropic.spot_intro q15 q37 2 q18 33 rfl rfl) (@Tropic.Op.subRow q15 q18 q19)))
                                                                                 have q200 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19)
                                                                                 have q201 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q15 q37 1 q19 33 rfl rfl) q200
                                                                                 have q202 := Tropic.Lin.ofGood _ _ true q18 false _ _ (Tropic.spot_intro q15 q37 0 q20 33 rfl rfl) (Tropic.Op.maxY q15 q17 q19)
                                                                                 have q203 := Tropic.Lin.plus q15 q37 true q18 (Tropic.Pack.spot (Nat.pow 33 1)) q201 (Tropic.Pack.spot (Nat.pow 33 0)) q202
                                                                                 have q205 := fun (q198 : ¬Tropic.Good q15 true false q18) => Tropic.Lin.finish q15 q37 true q18 false (Tropic.Pack.spot (Nat.pow 33 2))
                                                                                   (Tropic.spot_intro q15 q37 2 q18 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0))
                                                                                   (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1))
                                                                                   (Tropic.Pack.spot (Nat.pow 33 0)))) (Tropic.Lin.plus _ _ _ _ _ q199 _ q203) 0 (@Tropic.checked q15 q37 _ 33 rfl rfl) q198
                                                                                 have q207 := fun (q197 : Tropic.Promo q15 false q12 q18) => Tropic.Step.promo_sign _ _ _ _ q197 (Classical.byContradiction q205)
                                                                                 have q208 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q37 2 q18 33 rfl rfl) q207
                                                                                 have q215 := fun (q213 : ¬Tropic.Good q15 true false q11) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q57) (Tropic.Step.sign_cover _ _ q213)
                                                                                 have q218 := fun (q216 : ¬Tropic.Good q15 true false q24) => @Iff.mp (0 < q29) (¬Tropic.Good q15 true true q29) (Tropic.Op.ltNot q15 q19 q29) (HB.a_pos
                                                                                   (Slot.I s)) (@Iff.mp _ _ (Tropic.Step.inv_good q15 q29 q24 rfl true true) (@Tropic.Step.sign_cover q15 q24 q216))
                                                                                 have q219 := Iff.mp (Tropic.Step.inv_good q15 q29 q24 rfl true false) (Classical.byContradiction q218)
                                                                                 have q220 := Tropic.Step.prod_sign q15 q11 q29 q12 rfl false false (Classical.byContradiction q215) q219
                                                                                 have q222 := fun (q212 : Tropic.Good q15 true true q12) => Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64 (Tropic.Step.sign_zero _ _ q220 q212)
                                                                                 have q224 := fun (q13 : ¬Tropic.Cmp q15 q16 q12 (Tropic.Op.sub q15 q18 q17)) => have q209 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                   (@Tropic.spot_intro q15 q37 8 _ 33 rfl rfl) q13 :); have q210 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 2)) q208 (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 33 8))) q209 :); have q211 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) q196 _ q210 :);
                                                                                   (Tropic.Lin.finish q15 q37 true q12 true (Tropic.Pack.spot (Nat.pow 33 7)) (@Tropic.spot_intro q15 _ 7 q12 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
                                                                                      (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                      (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 33 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))) (Tropic.Lin.plus _ _ _ _ _ q144 _ q211) 0 (@Tropic.checked q15 q37 _ 33 rfl rfl) q222 :)
                                                                                 have q225 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q224) (Tropic.Step.prod_nz q15 q11 q29 q12 rfl q59 q64)
                                                                                 have q226 := Tropic.Step.of_zero _ q20 true (Tropic.Op.maxComp q15 q17 q19 q225)
                                                                                 have q227 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q15 q37 0 q20 33 rfl rfl) q226
                                                                                 have q228 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19)
                                                                                 have q229 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q15 q37 1 q19 33 rfl rfl) q228
                                                                                 have q230 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) q229 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))) q227
                                                                                 have q231 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q15 q37 0 q20 33 rfl rfl) _ _ (Tropic.spot_intro q15 q37 1 q19 33 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q15 q37 2 q18 33 rfl rfl) (Tropic.Op.subRow q15 q18 q19)
                                                                                 have q232 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q231) _ q230
                                                                                 have q240 := fun (q1 : ¬AlmostLE q4 q8 q12) => have q235 := (fun (q234 : ¬Tropic.Cmp q15 q4 q27 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q234) :);
                                                                                   have q238 := (fun (q233 : Tropic.Good q15 true true q18) => have q236 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q205) q233 :);
                                                                                   (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q235) q45 q236 :) :);
                                                                                   (Tropic.Lin.finish q15 q37 true q18 true (Tropic.Pack.spot (Nat.pow 33 2)) (@Tropic.spot_intro _ _ 2 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))) q232 0
                                                                                      (@Tropic.checked q15 q37 _ 33 rfl rfl) q238 :)
                                                                                 exact Classical.byContradiction q240))

theorem res_pow {t} (ht : t ≤ s) (e) :
    (z.resY s t p m).image (z.powY s p m e).range ≤ (z.powY t p m e).range := by
  rw [Hom.range,← Hom.image_comp,z.resY_powY hs hp hm ht, Hom.image_comp]
  exact Hom.image_le_range ..

include hn

theorem change_half (j : z.Sub s p m n) :
    (z.Y s p n).rollIm (z.B/2) ≤ (z.changeY s p m n).range := by
  let d := z.gapBill s p n m
  apply le_trans (z.pow_half hs hp hn (e := d) (z.mod_gapBill hs hp hn hm))
  have t : z.FliesV s p n m (z.powMat p d) :=
    z.flies_to_sub (z.sub_gapBill ..) (z.flies_twist ..)
  have h : _ = z.powY s p n d := z.changeY_fly hs hp hn hm hn j t
  rw [← h,Hom.range,Hom.image_comp]
  exact Hom.image_le_range ..

end Plates

namespace Span
variable {z : Plates true} [Rooted z] (b : Span z)

set_option maxHeartbeats 4000000 in
theorem ratio_bound {s p m} (hs : z.Live s) (hp : z.Has p)
    (hm : z.Valid m) (r : m.IsRatio)
    {e} (he : z.Seat e) :
    b.amount * z.G.res (z.fare p e * s.nu) ≤ b.spread (z.powY s p m e).range := by
  (suffices q0 : 0 ≤ Params.fare z.toParams p (hnatCast e) → amount b * Scale.res z.G (Params.fare z.toParams p (hnatCast e) * Slot.nu s) ≤ spread b (Hom.range (Plates.powY z s p m e)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
      have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q6 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
      have q7 := Tropic.Op.scaleMul _ _ _ q6 _ _ (Tropic.Op.divRow q4 (Tropic.Step.one q4) 2) (Tropic.Op.oneRow q4)
      have q8 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q4 2)
      have q10 := fun (q2 : ¬Tropic.Good q4 true false q6) => Tropic.Op.scalePos q4 q6 1 0 (Tropic.Op.chain _ q6 _ 1 1 _ _ q7 q8) (Tropic.Step.sign_cover _ _ q2)
      let q11 := HPrime.log p
      let q12 := Tropic.Op.sub q4 q6 q11
      let q13 : (Tropic.Basis q4) := { base := 7, env := Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q11) fun h => q6) }
      have q14 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q13 2 q6 7 rfl rfl) (Classical.byContradiction q10)
      have q15 := @Iff.mp _ (Tropic.Good q4 true true q12) (Tropic.Op.leSub q4 q6 q11) (And.left (HPrime.log_bounds p))
      have q16 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q4 q13 0 q12 7 rfl rfl) q15
      have q17 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 2)) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q16
      have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q13 0 q12 7 rfl rfl) _ _ (Tropic.spot_intro q4 q13 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q4 q13 2 q6 7 rfl rfl) (Tropic.Op.subRow q4 q6 q11)
      have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q18) _ q17
      have q25 := @hintCast._proof_1 ℝ Real.instIntCast (hnatCast e)
      have q32 := @IsOrderedRing.toIsOrderedAddMonoid _ _ _ Real.instIsOrderedRing
      have q33 := @IsOrderedRing.toZeroLEOneClass _ _ _ Real.instIsOrderedRing
      have q40 := fun (q21 : ShelfModel.Stage) => have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q21) (@Transfer.tr_std q21 ℝ 0) :); have q38 := (fun
        (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q21 e q22) => have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ e _ q22 (@Transfer.Prog.models_empty q21) q23 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℤ instNatCastInt e) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast e) _ (fun i => Nat.cast (q22 i)) (@Transfer.Prog.models_empty q21) q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hintCast (hnatCast e)) _ (fun i => Int.cast (Nat.cast (q22 i))) q24 (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q28) :); have q30 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q36 := (fun (q31 : ShelfModel.Sample) => have q34 := (@Nat.cast_nonneg' _ _ _ Int.instAddLeftMono Int.instZeroLEOneClass (q22 q31) :); (@Int.cast_nonneg _ _ _
        (@IsOrderedAddMonoid.toAddLeftMono _ _ _ q32) q33 _ q34 :) :); (Transfer.doneBase q21 _ (Transfer.finish _ _ q30 q36) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21 Type ℕ) q38 :)
      let q41 := hintCast (hnatCast e) * q11
      let q44 : (Hy ℝ) := hnatCast z.n
      let q45 := Tropic.Op.inv q4 q44
      have q47 := fun (q43 : ¬Tropic.Good q4 true false q45) => @Iff.mp (q44 > 0) (¬Tropic.Good q4 true true q44) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q44) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _
        (@Tropic.Step.inv_good q4 q44 q45 rfl _ _) (@Tropic.Step.sign_cover q4 q45 q43))
      have q51 := fun (q1 : ¬0 ≤ Params.fare z.toParams p (hnatCast e)) => have q49 := (fun (q20 : Tropic.Good q4 true false q11) => have q42 := (Tropic.Step.prod_sign q4 (hintCast (hnatCast e)) q11 q41 rfl false false
        (Transfer.doneClose _ _ q40) q20 :); have q48 := (Tropic.Step.prod_sign q4 q41 q45 (q41 / q44) (@Tropic.Op.divRow q4 _ _) false false q42 (Classical.byContradiction q47) :); (q1 q48 :) :);
        (Tropic.Lin.finish q4 q13 true q11 false (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.spot
           (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))) q19 0 (@Tropic.checked q4 q13 _ 7 rfl rfl) q49 :)
      exact q0 (Classical.byContradiction q51)); intro funds)
  rw [Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toParams
                         let q3 := q2.toSettings
                         let q4 := q3.G
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := Scale.v q3.u
                         let q8 := q3.bar
                         let q9 := Tropic.Step.one q6
                         have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                         let q11 := Scale.v q3.r
                         have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                         let q13 := Scale.v (Params.d q2)
                         let q14 := Scale.v q3.h
                         let q15 := Scale.v q4
                         let q16 := Params.slotCap q2
                         let q17 := Params.floorWide q2
                         let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q11) q14) q15) q7) q16) q17
                         have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                         have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                         have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                         let q22 : (Hy ℝ) := hintCast (hnatCast e)
                         let q23 := q22 * HPrime.log p
                         let q24 : (Hy ℝ) := hnatCast q3.n
                         let q25 := q23 / q24
                         let q26 := Tropic.Op.inv q6 q24
                         let q27 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q14) fun h =>
                                                            Tropic.Step.cost q6 q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q15) fun h => Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q25) (Tropic.fork q6 7 (fun h => q22)
                                                            fun h => HPrime.log p)))) (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q23) fun h => q26) (Tropic.fork q6 11 (fun h => q22 / q24) fun h => q16))
                           (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q17) (Tropic.fork q6 16 (fun h => q13) fun h => Tropic.Step.cost q6 q13)))) }
                         have q28 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                           (Tropic.Mag.rightMark _ _ _ _ q21)
                         have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q12 _ q28
                           (@Tropic.checked q6 q27 _ 17 rfl rfl)
                         have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                         have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q9) (@Iff.refl _) (And.left (And.right q30))
                         have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl)
                         have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q14 _ (@Tropic.spot_intro q6 q27 3 _ 17 rfl rfl)
                           (@Tropic.Mag.rightMark q6 q18 _ q14 (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q6 q27 q18 _ q14 _ (Tropic.spot_intro q6 q27 2 q14 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 3 _ 17 rfl rfl)
                           (@Tropic.Step.cost_lb q6 q14) (@Tropic.Step.cmp_z q6 q11 q14 q9 q31) (@Tropic.Mag.twoMark q6 q18)))
                         have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2 q14 17 rfl rfl) q31 q12 _ q33 (@Tropic.checked q6 q27 _ 17 rfl rfl)
                         have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 5 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q15 q20)
                         have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q9) (@Iff.refl _) (@And.right _ _ (And.right q30))
                         have q37 := Tropic.spot_intro q6 q27 5 (Tropic.Step.cost q6 q15) 17 rfl rfl
                         let q38 := Tropic.Step.two q6
                         have q39 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 4 q15 17 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 q18)
                         have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39)
                         have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q15 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q30))) q12 _ q40
                           (@Tropic.checked q6 q27 _ 17 rfl rfl)
                         have q42 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q34) q41
                         have q43 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q32)
                         have q44 := Tropic.spot_intro q6 q27 8 (HPrime.log p) 17 rfl rfl
                         have q55 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.sharp) q24 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                         have q57 := fun (q54 : Tropic.Good q6 false false q26) => have q56 := (Iff.mp (Tropic.Step.inv_good q6 q24 q26 rfl false false) q54 :); (Tropic.Step.cmp_z _ _ _ _ q55 q56 :)
                         have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                         have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q16 _ (@Tropic.spot_intro q6 q27 13 _ 17 rfl rfl)
                           (@Tropic.Mag.rightMark q6 q18 _ q16 q19)) _ (@Tropic.Mag.weak q6 q27 q18 q38 q16 _ (Tropic.spot_intro q6 q27 12 q16 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 q16)
                           (@Tropic.Step.cmp_z q6 q7 q16 q9 q69) (Tropic.Mag.twoMark q6 q18)))
                         have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 12 q16 17 rfl rfl) q69 q12 _ q70 (@Tropic.checked q6 q27 _ 17 rfl rfl)
                         have q73 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q17 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                         have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 15 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q17 (Tropic.Mag.rootMark q6 q18))
                         have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q17 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                         have q76 := Tropic.spot_intro q6 q27 15 (Tropic.Step.cost q6 q17) 17 rfl rfl
                         have q77 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 14 q17 17 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q75) (Tropic.Mag.twoMark q6 q18)
                         have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (Tropic.Mag.plus _ _ _ _ q74 _ q77)
                         have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 14 q17 17 rfl rfl) q73 q12 _ q78 (@Tropic.checked q6 q27 _ 17 rfl rfl)
                         have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q13 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                         have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q13 _ (@Tropic.spot_intro q6 q27 17 _ 17 rfl rfl)
                           (@Tropic.Mag.leftMark q6 q18 q13 q11 q21)) _ (@Tropic.Mag.weak q6 q27 q18 q38 q13 _ (Tropic.spot_intro q6 q27 16 q13 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 17 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 q13)
                           (@Tropic.Step.cmp_z q6 q17 q13 q9 q80) (Tropic.Mag.twoMark q6 q18)))
                         have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 16 q13 17 rfl rfl) q80 q12 _ q81 (@Tropic.checked q6 q27 _ 17 rfl rfl)
                         have q84 := fun (q1 : ¬Scale.Mod q4 (Params.fare q2 p (hnatCast e))) => have q47 := (fun (q45 : Tropic.Good q6 false false q23) => have q46 := (Tropic.Step.prod_left q6 q23 q26 q25
                           (Tropic.Op.divRow q6 q23 q24) q45 :); (Tropic.Step.cmp_z q6 q15 q25 q9 q1 q46 :) :); have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 17 rfl rfl) _ _ q44 _ _
                           (Tropic.spot_intro q6 q27 9 q23 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q23) q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q48) _ (@Tropic.Mag.ofUnit q6 q27 q18 _
                           (@Tropic.Mag.ofMul q6 q27 q23 _ (Tropic.spot_intro q6 q27 9 q23 17 rfl rfl) q26 _ (@Tropic.spot_intro q6 q27 10 q26 17 rfl rfl) q25 _ (Tropic.spot_intro q6 q27 6 q25 17 rfl rfl) (Tropic.Op.divRow q6 q23 q24)
                           (@Tropic.Step.cmp_z q6 q15 q25 q9 q1))) :); have q53 := (fun (q50 : Tropic.Good q6 false false q22) => have q51 := (Tropic.Step.prod_left q6 q22 (HPrime.log p) q23 rfl q50 :);
                           have q52 := (Tropic.Step.prod_left q6 q23 q26 q25 (Tropic.Op.divRow q6 q23 q24) q51 :); (Tropic.Step.cmp_z q6 q15 q25 q9 q1 q52 :) :); have q58 := (Tropic.Step.prod_nz q6 q22 q26 (q22 / q24)
                           (Tropic.Op.divRow q6 q22 q24) q53 q57 :); have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q26 17 rfl rfl) _ _
                           (@Tropic.spot_intro q6 q27 11 _ 17 rfl rfl) (Tropic.Op.divRow q6 q22 q24) q58 :); have q60 := (Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q59) :); have q64 := (fun (q61 : Tropic.Good q6 false false
                           (HPrime.log p)) => have q62 := (Tropic.Step.prod_right q6 q22 (HPrime.log p) q23 rfl q61 :); have q63 := (Tropic.Step.prod_left q6 q23 q26 q25 (Tropic.Op.divRow q6 q23 q24) q62 :);
                           (Tropic.Step.cmp_z q6 q15 q25 q9 q1 q63 :) :); have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q64
                           (@Tropic.Mag.rightMark q6 q18 _ q7 (Tropic.Mag.leftMark _ _ _ _ q19)) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 q18 q13 _ _ (@Tropic.spot_intro q6 q27 11 _ 17 rfl rfl) q9 _
                           (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) he q58 (@Tropic.Mag.leftMark q6 q18 q13 q11 q21)) _ q65 :); have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q49) _
                           (Tropic.Mag.plus _ _ _ _ q60 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q25 17 rfl rfl) q1 q12 _ q67
                           (@Tropic.checked q6 q27 _ 17 rfl rfl) :); have q72 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q68) q71 :); have q83 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q79) q82 :);
                           (Tropic.Mag.finish _ _ q83 :)
                         exact Classical.byContradiction q84)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := z.toParams
                                                                    let q3 := q2.toSettings
                                                                    let q4 := q3.G
                                                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                    let q7 := Scale.v q3.u
                                                                    let q8 := q3.bar
                                                                    let q9 := Tropic.Step.one q6
                                                                    have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                    let q11 := Scale.v q3.r
                                                                    have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                    let q14 := Tropic.Step.zero q6
                                                                    have q16 := fun (q13 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q14 (Slot.t s))
                                                                      (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q13)
                                                                    let q18 := HB.ell (Slot.I s)
                                                                    have q20 := fun (q17 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I s))
                                                                      (Tropic.Step.of_zero q6 q18 true q17)
                                                                    let q21 := Slot.t s * Slot.ell s
                                                                    have q22 := Tropic.Step.prod_nz q6 (Slot.t s) q18 q21 rfl q16 q20
                                                                    let q23 := (Slot.a s)⁻¹
                                                                    let q24 := Slot.mu s / Slot.a s
                                                                    let q25 := Params.slotCap q2
                                                                    let q26 := Tropic.Op.sub q6 (Slot.nu s) q24
                                                                    let q27 := Params.floorWide q2
                                                                    let q28 := Scale.v (Params.d q2)
                                                                    let q29 := Scale.v q3.h
                                                                    have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q31 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                                    let q32 := Tropic.Op.sub q6 q31 (HPrime.log p)
                                                                    let q33 := Tropic.Op.sub q6 q23 q25
                                                                    let q34 := Tropic.Op.sub q6 (Slot.t s) q25
                                                                    let q35 := Slot.mu s / Slot.b s
                                                                    let q36 := Tropic.Op.sub q6 q35 (Slot.nu s)
                                                                    let q37 := HB.b (Slot.I s)
                                                                    let q38 := HB.a (Slot.I s)
                                                                    let q39 : (Tropic.Basis q6) := { base := 27, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h =>
                                                                                                       Slot.nu s) fun h => Slot.t s)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q18) fun h => q21) (Tropic.fork q6 5 (fun h => q23) fun h =>
                                                                                                       q24))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q25) fun h => q25) (Tropic.fork q6 9
                                                                                                       (fun h => HPrime.log p) fun h => q26)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => q27) fun h => Tropic.Step.cost q6 q27)
                                                                                                       (Tropic.fork q6 13 (fun h => q28) fun h => Tropic.Step.cost q6 q28)))) (Tropic.fork q6 22 (Tropic.fork q6 18 (Tropic.fork q6 16
                                                                      (Tropic.fork q6 15 (fun h => q8) fun h => q29) (Tropic.fork q6 17 (fun h => Tropic.Step.cost q6 q29) fun h => Scale.v q4)) (Tropic.fork q6 20 (Tropic.fork q6 19 (fun h =>
                                                                      Tropic.Step.cost q6 (Scale.v q4)) fun h => Tropic.Op.inv q6 2) (Tropic.fork q6 21 (fun h => q31) fun h => q32))) (Tropic.fork q6 26 (Tropic.fork q6 24 (Tropic.fork q6 23
                                                                      (fun h => Tropic.Op.sub q6 q9 q18) fun h => q33) (Tropic.fork q6 25 (fun h => q34) fun h => q36)) (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => q35) fun h =>
                                                                      Tropic.Op.sub q6 q37 q38) (Tropic.fork q6 29 (fun h => q38) fun h => q37)))) }
                                                                    have q40 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q39 2 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 3 q18 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q6 q39 4 q21 27 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q21) q22
                                                                    let q41 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q25) q27) q28) q11) q29) q7
                                                                    have q44 := fun (q42 : Tropic.Good q6 false false q23) => @Iff.mp (0 < q38) (¬Tropic.Good q6 true true q38) (Tropic.Op.ltNot q6 q14 q38) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                      (@Tropic.Step.inv_good q6 q38 q23 rfl _ _) (@Tropic.Step.of_zero q6 q23 _ q42))
                                                                    have q45 := Tropic.Step.prod_nz q6 q21 q23 q24 (Tropic.Op.divRow q6 q21 q38) q22 q44
                                                                    have q46 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q39 4 q21 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 5 q23 27 rfl rfl) _ _
                                                                      (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl) (Tropic.Op.divRow q6 q21 q38) q45
                                                                    have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q40) _ (Tropic.Mag.ofUnit _ _ q41 _ q46)
                                                                    have q48 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q41 _ q29 (@Tropic.Mag.leftMark q6 q41 _ q7 (@Tropic.Mag.rootMark q6 q41)))
                                                                    have q49 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q48)
                                                                    have q50 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q39 7 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q49)
                                                                    have q51 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q25 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                    let q52 := Tropic.Step.two q6
                                                                    have q53 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q39 7 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q25)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q6 q41)
                                                                    have q54 := Tropic.spot_intro q6 q39 9 (HPrime.log p) 27 rfl rfl
                                                                    have q56 := Tropic.spot_intro q6 q39 20 (Tropic.Op.inv q6 2) 27 rfl rfl
                                                                    have q57 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q6 2)
                                                                    have q58 := Tropic.Lin.rscale _ _ _ _ q56 _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ q57
                                                                    have q59 := Tropic.Op.scaleMul _ _ _ q31 _ _ (Tropic.Op.divRow q6 q9 2) (Tropic.Op.oneRow q6)
                                                                    have q60 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q39 21 q31 27 rfl rfl) _ _ q56 _ _ q59
                                                                    have q61 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzTimes _ _ _ q60 2)
                                                                    have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q6 q39 _ (@Tropic.Lin.radd q6 q39 q32 _ (@Tropic.spot_intro q6 q39 22 q32 27 rfl rfl) _ _ q54 q31 _
                                                                      (Tropic.spot_intro q6 q39 21 q31 27 rfl rfl) (@Tropic.Op.subRow q6 q31 _)) 2) _ (@Tropic.Lin.rzNeg q6 q39 _ (@Tropic.Lin.radd q6 q39 _ _
                                                                      (@Tropic.spot_intro q6 q39 23 _ 27 rfl rfl) q18 _ (Tropic.spot_intro q6 q39 3 q18 27 rfl rfl) q9 _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl)
                                                                      (@Tropic.Op.subRow q6 q9 q18)))
                                                                    have q63 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62)
                                                                    have q65 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 q31 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                                    have q66 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q39 22 q32 27 rfl rfl) q65
                                                                    have q67 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) q66 2
                                                                    have q70 := fun (q68 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q6 q18 q9) (Slot.ell_lt s) (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub q6 q9 q18) (@Tropic.Step.sign_cover q6 _ q68))
                                                                    have q71 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q39 23 _ 27 rfl rfl) (Classical.byContradiction q70)
                                                                    have q72 := Tropic.Lin.plus _ _ _ _ _ q67 (Tropic.Pack.spot (Nat.pow 27 23)) q71
                                                                    have q75 := fun (q55 : ¬Tropic.Promo q6 true q18 (HPrime.log p)) => have q64 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))
                                                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q54 q55) 2 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q63 _ q64) _ q72 :);
                                                                      (Tropic.Lin.finish q6 q39 true q18 true (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro q6 q39 3 q18 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 20)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 27 0)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 27 20)) 1))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22))
                                                                         (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                         (Nat.pow 27 9))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 22))) 2) (Tropic.Pack.spot (Nat.pow 27 23)))) q73 0
                                                                         (@Tropic.checked q6 q39 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I s))) :)
                                                                    have q76 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q75)
                                                                    have q77 := Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp)
                                                                      (Tropic.Step.cmp_link _ q52 _ _ q76 q20) (@Tropic.Mag.rightMark q6 q41 _ q7 (@Tropic.Mag.rootMark q6 q41))
                                                                    have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q53 2) _ q77
                                                                    have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q50 2) _ q78
                                                                    have q80 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q6 q39 3 q18 27 rfl rfl) _ _ q54 q76 q20 (Tropic.Mag.twoMark q6 q41)
                                                                    have q81 := Tropic.spot_intro q6 q39 1 (Slot.nu s) 27 rfl rfl
                                                                    have q83 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzNeg q6 q39 _ (@Tropic.Lin.radd q6 q39 q26 _ (Tropic.spot_intro q6 q39 10 q26 27 rfl rfl) q24 _
                                                                      (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl) _ _ q81 (@Tropic.Op.subRow q6 _ q24)))
                                                                    have q88 := @Iff.mp _ (Tropic.Good q6 true true q33) (Tropic.Op.leSub q6 q23 q25) (@And.left _ _ (@And.right _ _ hs))
                                                                    have q89 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q6 q39 24 q33 27 rfl rfl) q88
                                                                    have q94 := fun (q92 : Tropic.Good q6 true true q23) => @Iff.mp (0 < q38) (¬Tropic.Good q6 true true q38) (Tropic.Op.ltNot q6 q14 q38) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                                                      (@Tropic.Step.inv_good q6 q38 q23 rfl _ _) q92)
                                                                    have q96 := fun (q86 : ¬Tropic.Promo q6 true q23 q25) => have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl) q86 :);
                                                                      have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q87 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))) q89 :);
                                                                      have q91 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q39 _ q23 _ (@Tropic.Lin.radd q6 q39 q33 _ (@Tropic.spot_intro q6 q39 24 q33 27 rfl rfl) q25 _
                                                                      (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl) q23 _ (Tropic.spot_intro q6 q39 5 q23 27 rfl rfl) (@Tropic.Op.subRow q6 q23 q25))) _ q90 :);
                                                                      (Tropic.Lin.finish q6 q39 true q23 true (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro q6 q39 5 q23 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 24))))) q91 0 (@Tropic.checked q6 q39 _ 27 rfl rfl) q94 :)
                                                                    have q97 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q96)
                                                                    have q98 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q6 q39 5 q23 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl) q97 q44 (Tropic.Mag.twoMark q6 q41)
                                                                    have q101 := @Iff.mp _ (Tropic.Good q6 true true q34) (Tropic.Op.leSub q6 (Slot.t s) q25) (@And.right _ _ (@And.right _ _ hs))
                                                                    have q102 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q39 25 q34 27 rfl rfl) q101
                                                                    have q106 := fun (q99 : ¬Tropic.Cmp q6 q52 (Slot.t s) q25) => have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl) q99 :);
                                                                      have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q102 :);
                                                                      have q104 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q39 _ _ _ (@Tropic.Lin.radd q6 q39 q34 _ (@Tropic.spot_intro q6 q39 25 q34 27 rfl rfl) q25 _
                                                                      (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 2 (Slot.t s) 27 rfl rfl) (@Tropic.Op.subRow q6 _ q25))) _ q103 :);
                                                                      (Tropic.Lin.finish q6 q39 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.spot_intro q6 q39 2 (Slot.t s) 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) q104 0 (@Tropic.checked q6 q39 _ 27 rfl rfl) (@Iff.mp _ _
                                                                      (Tropic.Op.ltNot q6 q14 (Slot.t s)) (Slot.t_pos s)) :)
                                                                    have q107 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q39 2 (Slot.t s) 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 8 q25 27 rfl rfl)
                                                                      (Classical.byContradiction q106) q16 (Tropic.Mag.twoMark q6 q41)
                                                                    have q112 := @Iff.mp _ (¬Tropic.Cmp q6 q25 q27 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                    have q113 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl)
                                                                    have q114 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q39 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q41 _ q27 (Tropic.Mag.leftMark _ _ _ _ q48))
                                                                    have q115 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q27 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                    have q116 := Tropic.Mag.weak _ _ _ q52 _ _ (Tropic.spot_intro q6 q39 11 q27 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q39 12 _ 27 rfl rfl) (Tropic.Step.cost_lb q6 q27)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q115) (Tropic.Mag.twoMark q6 q41)
                                                                    have q117 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q113) _ (Tropic.Mag.plus _ _ _ _ q114 _ q116)
                                                                    have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 11 q27 27 rfl rfl) q112 q12 _ q117
                                                                      (@Tropic.checked q6 q39 _ 27 rfl rfl)
                                                                    have q119 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q28 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                    have q120 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q113) _ (@Tropic.Mag.plus q6 q39 q41 _ (@Tropic.Mag.marked q6 q39 q41 q28 _
                                                                      (@Tropic.spot_intro q6 q39 14 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q41 _ q28 q48)) _ (@Tropic.Mag.weak q6 q39 q41 q52 q28 _
                                                                      (Tropic.spot_intro q6 q39 13 q28 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q39 14 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q28) (@Tropic.Step.cmp_z q6 q27 q28 q9 q119)
                                                                      (Tropic.Mag.twoMark q6 q41)))
                                                                    have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 13 q28 27 rfl rfl) q119 q12 _ q120
                                                                      (@Tropic.checked q6 q39 _ 27 rfl rfl)
                                                                    have q123 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q41 _ q29 (@Tropic.Mag.leftMark q6 q41 _ q7 (@Tropic.Mag.rootMark q6 q41)))
                                                                    have q124 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q39 15 q8 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                      (Tropic.Step.cmp_z _ _ _ _ q10) q123
                                                                    have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 15 q8 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                      (@And.right _ _ (@Params.gaps_d q2))) q12 _ q124 (@Tropic.checked q6 q39 _ 27 rfl rfl)
                                                                    have q126 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                    have q127 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q29 q9) (@Iff.refl _) (And.left (And.right q126))
                                                                    have q128 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q39 17 _ 27 rfl rfl) (@Tropic.Mag.rightMark q6 q41 _ q29 (@Tropic.Mag.leftMark q6 q41 _ q7
                                                                      (@Tropic.Mag.rootMark q6 q41)))
                                                                    have q129 := Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.weak q6 q39 q41 q52 q29 _ (Tropic.spot_intro q6 q39 16 q29 27 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q6 q39 17 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 q29) (@Tropic.Step.cmp_z q6 q11 q29 q9 q127) (Tropic.Mag.twoMark q6 q41))
                                                                    have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q113) _ q129
                                                                    have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 16 q29 27 rfl rfl) q127 q12 _ q130
                                                                      (@Tropic.checked q6 q39 _ 27 rfl rfl)
                                                                    have q133 := Tropic.Mag.weak _ _ _ q52 _ _ (@Tropic.spot_intro q6 q39 18 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q39 19 _ 27 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                                      (@Tropic.Step.cmp_z q6 q29 _ q9 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q126)))) (Tropic.Mag.twoMark q6 q41)
                                                                    have q134 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q39 q41 _ _ (@Tropic.spot_intro q6 q39 19 _ 27 rfl rfl) (@Tropic.Mag.leftMark q6 q41 _ q25 q49)) _ q133
                                                                    have q135 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q41 _ q113) _ q134
                                                                    have q136 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ (@Tropic.spot_intro q6 q39 18 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                      (@And.right _ _ (And.right q126))) q12 _ q135 (@Tropic.checked q6 q39 _ 27 rfl rfl)
                                                                    have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 13 q28 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                      (@And.left _ _ (@Params.gaps_d q2))) q12 _ q120 (@Tropic.checked q6 q39 _ 27 rfl rfl)
                                                                    have q147 := Tropic.Lin.ofZero _ _ true q26 _ (@Tropic.Lin.rzPlus q6 q39 _ (@Tropic.Lin.radd q6 q39 q36 _ (@Tropic.spot_intro q6 q39 26 q36 27 rfl rfl) _ _ q81 q35 _
                                                                      (@Tropic.spot_intro q6 q39 27 q35 27 rfl rfl) (@Tropic.Op.subRow q6 q35 _)) _ (@Tropic.Lin.radd q6 q39 q26 _ (Tropic.spot_intro q6 q39 10 q26 27 rfl rfl) q24 _
                                                                      (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl) _ _ q81 (@Tropic.Op.subRow q6 _ q24)))
                                                                    have q151 := fun (q149 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q14 (Slot.t s))
                                                                      (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q149)
                                                                    have q154 := fun (q152 : ¬Tropic.Good q6 true false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I s))
                                                                      (Tropic.Step.sign_cover _ _ q152)
                                                                    have q155 := Tropic.Step.prod_sign q6 (Slot.t s) q18 q21 rfl false false (Classical.byContradiction q151) (Classical.byContradiction q154)
                                                                    let q156 := Tropic.Op.inv q6 q37
                                                                    have q158 := Tropic.Lin.ofZero _ _ true q37 _ (@Tropic.Lin.rzNeg q6 q39 _ (@Tropic.Lin.radd q6 q39 _ _ (@Tropic.spot_intro q6 q39 28 _ 27 rfl rfl) q38 _
                                                                      (@Tropic.spot_intro q6 q39 29 q38 27 rfl rfl) q37 _ (Tropic.spot_intro q6 q39 30 q37 27 rfl rfl) (@Tropic.Op.subRow q6 q37 q38)))
                                                                    have q161 := fun (q159 : ¬Tropic.Good q6 true false q23) => @Iff.mp (0 < q38) (¬Tropic.Good q6 true true q38) (Tropic.Op.ltNot q6 q14 q38) (HB.a_pos (Slot.I s))
                                                                      (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q38 q23 rfl _ _) (@Tropic.Step.sign_cover q6 q23 q159))
                                                                    have q162 := Iff.mp (Tropic.Step.inv_good q6 q38 q23 rfl true false) (Classical.byContradiction q161)
                                                                    have q163 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (Tropic.spot_intro q6 q39 29 q38 27 rfl rfl) q162
                                                                    have q166 := fun (q164 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q37 q38)) => Iff.mp (Tropic.Op.ltNot q6 q38 q37) (HB.lt (Slot.I s)) (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub q6 q37 q38) (@Tropic.Step.sign_cover q6 _ q164))
                                                                    have q167 := Tropic.Lin.ofGood _ _ _ q37 _ _ _ (@Tropic.spot_intro q6 q39 28 _ 27 rfl rfl) (Classical.byContradiction q166)
                                                                    have q168 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 29)) q163 (Tropic.Pack.spot (Nat.pow 27 28)) q167
                                                                    have q170 := fun (q157 : ¬Tropic.Good q6 true false q37) => Tropic.Lin.finish q6 q39 true q37 false (Tropic.Pack.spot (Nat.pow 27 30))
                                                                      (Tropic.spot_intro q6 q39 30 q37 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot
                                                                      (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 28))))
                                                                      (Tropic.Lin.plus _ _ _ _ _ q158 _ q168) 0 (@Tropic.checked q6 q39 _ 27 rfl rfl) q157
                                                                    have q171 := Iff.mpr (Tropic.Step.inv_good q6 q37 q156 rfl true false) (Classical.byContradiction q170)
                                                                    have q172 := Tropic.Step.prod_sign q6 q21 q156 q35 (Tropic.Op.divRow q6 q21 q37) false false q155 q171
                                                                    have q173 := fun (q148 : Tropic.Promo q6 false q26 q35) => Tropic.Step.promo_sign _ _ _ _ q148 q172
                                                                    have q174 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q39 27 q35 27 rfl rfl) q173
                                                                    have q175 := Tropic.Lin.plus _ _ _ _ _ q147 (Tropic.Pack.spot (Nat.pow 27 27)) q174
                                                                    have q176 := @Iff.mp _ (Tropic.Good q6 true true q36) (Tropic.Op.leSub q6 q35 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                                    have q177 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q39 26 q36 27 rfl rfl) q176
                                                                    have q191 := Tropic.checked q6 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.Pack.spot (Nat.pow 27 5)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 2) (Tropic.Pack.plus
                                                                      (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) 2) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 27 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 27 10))))))))) 27 rfl rfl
                                                                    have q196 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q139 := (fun (q84 : Tropic.Cmp q6 q52 (Slot.nu s) q24) => have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q81 _ _
                                                                      (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl) q84 (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q41) :); have q108 := (Tropic.Mag.plus _ _ _ _ q85 _
                                                                      (Tropic.Mag.plus _ _ _ _ q98 _ q107) :); have q109 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q39 q41 _ q77 _ q80) _ q108 :); have q110 := (Tropic.Mag.plus _ _ _ _
                                                                      (@Tropic.Mag.plus q6 q39 q41 _ q47 _ (@Tropic.Mag.plus q6 q39 q41 _ (Tropic.Mag.times _ _ _ _ q50 2) _ (Tropic.Mag.times _ _ _ _ q53 2))) _ q109 :);
                                                                      have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ q81 q1 q12 _ q110 (@Tropic.checked q6 q39 _ 27 rfl rfl) :);
                                                                      have q122 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q118) q121 :); have q132 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q122 q125) q131 :); have q138 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q136) q137 :);
                                                                      (Tropic.Mag.finish _ _ q138 :) :); have q140 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl) q139 :); have q144 := (fun
                                                                      (q82 : ¬Tropic.Cmp q6 q52 (Slot.nu s) q26) => have q141 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q39 10 q26 27 rfl rfl) q82 :);
                                                                      have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 6)) q140 (Tropic.Pack.spot (Nat.pow 27 10)) q141 :); (Tropic.Lin.finish q6 q39 false (Slot.nu s) false
                                                                      (Tropic.Pack.spot (Nat.pow 27 1)) q81 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot
                                                                      (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                      (Tropic.Lin.plus _ _ _ _ _ q83 _ q142) 0 (@Tropic.checked q6 q39 _ 27 rfl rfl) (@Tropic.Step.cmp_z q6 _ _ q9 q1) :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _ q81 _ _
                                                                      (Tropic.spot_intro q6 q39 10 q26 27 rfl rfl) (Classical.byContradiction q144) (@Tropic.Step.cmp_z q6 _ _ q9 q1) (Tropic.Mag.twoMark q6 q41) :); have q183 := (fun
                                                                      (q180 : Tropic.Good q6 true false q26) => have q181 := (Tropic.Step.sign_zero _ _ q180 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q24) (@And.right _ _ (Slot.nu_bounds s))) :);
                                                                      (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (@Tropic.Step.cmp_z q6 _ _ q9 q1) q181 :) :); have q185 := (fun (q146 : ¬Tropic.Cmp q6 q52 q26 q24) =>
                                                                      have q178 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl) q146 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 27 26))) q177 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q178 :); (Tropic.Lin.finish q6 q39 true q26 false (Tropic.Pack.spot
                                                                      (Nat.pow 27 10)) (Tropic.spot_intro q6 q39 10 q26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 27 26)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q175 _ q179) 0
                                                                      (@Tropic.checked q6 q39 _ 27 rfl rfl) q183 :) :); have q186 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q144) (@Tropic.Step.cmp_z q6 _ _ q9 q1) :);
                                                                      have q187 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q39 10 q26 27 rfl rfl) _ _ (Tropic.spot_intro q6 q39 6 q24 27 rfl rfl)
                                                                      (Classical.byContradiction q185) q186 (Tropic.Mag.twoMark q6 q41) :); have q188 := (Tropic.Mag.plus _ _ _ _ q98 _ (Tropic.Mag.plus _ _ _ _ q107 _ q187) :);
                                                                      have q189 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q145) _ q188 :); have q190 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q47 _ q79) _ q189 :);
                                                                      have q192 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q39 0 q9 27 rfl rfl) _ _ q81 q1 q12 _ q190 q191 :); have q193 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q192 q118) q121 :); have q194 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q125) q131 :);
                                                                      have q195 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q194 q136) q137 :); (Tropic.Mag.finish _ _ q195 :)
                                                                    exact Classical.byContradiction q196)),← mul_assoc]
  refine Slot.tighten (hf := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_spread b J) ‹Plot x›) (legal_auto p J)) (legal_auto m J)) (Plot.app (Plot.app (Plot.app (Hom.legal_range J) (Plot.app
    (Plot.app (Plot.app (Plates.legal_Y z J) ‹Plot x›) (legal_auto p J)) (legal_auto m J))) (Plot.app (Plot.app (Plot.app (Plates.legal_Y z J) ‹Plot x›) (legal_auto p J)) (legal_auto m J))) (Plot.app (Plot.app (Plot.app (Plot.app
    (Plates.legal_powY z J) ‹Plot x›) (legal_auto p J)) (legal_auto m J)) (legal_auto e J)))) (by 
                          (set_option backward.isDefEq.respectTransparency false in
                           let q2 := z.toParams
                           let q3 := q2.toSettings
                           let q4 := q3.G
                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                           let q7 := Scale.v q3.u
                           let q8 := q3.bar
                           let q9 := Tropic.Step.one q6
                           have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                           let q11 := Scale.v q3.r
                           have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                           let q13 := Scale.v (Params.d q2)
                           let q14 := Scale.v q3.h
                           let q15 := Scale.v q4
                           let q16 := Params.slotCap q2
                           let q17 := Params.floorWide q2
                           let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q11) q14) q15) q16) q17
                           have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                           have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                           have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                           let q22 := (Slot.a s)⁻¹
                           let q23 := Tropic.Op.sub q6 q22 q16
                           let q24 := HB.a (Slot.I s)
                           let q25 := Tropic.Op.sub q6 (HB.b (Slot.I s)) q16
                           let q26 := Tropic.Op.sub q6 (Slot.t s) q16
                           let q27 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 9 (Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => q14) (Tropic.fork q6 3 (fun h =>
                                                              Tropic.Step.cost q6 q14) fun h => q15))) (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q15) fun h => Slot.t s) (Tropic.fork q6 7 (fun h =>
                                                              Tropic.Step.cost q6 q16) (Tropic.fork q6 8 (fun h => q16) fun h => q17)))) (Tropic.fork q6 14 (Tropic.fork q6 11 (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q17) fun h =>
                             q13) (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q13) (Tropic.fork q6 13 (fun h => q23) fun h => q22))) (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => q24) fun h => q25) (Tropic.fork q6 17 (fun h => HB.b
                             (Slot.I s)) (Tropic.fork q6 18 (fun h => Tropic.Op.sub q6 (HB.b (Slot.I s)) q24) fun h => q26)))) }
                           have q28 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) q21
                           have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q12 _ q28
                             (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                           have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q9) (@Iff.refl _) (And.left (And.right q30))
                           have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl)
                           have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q14 _ (@Tropic.spot_intro q6 q27 3 _ 11 rfl rfl)
                             (@Tropic.Mag.rightMark q6 q18 _ q14 q20)) _ (@Tropic.Mag.weak q6 q27 q18 _ q14 _ (Tropic.spot_intro q6 q27 2 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 3 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 q14)
                             (@Tropic.Step.cmp_z q6 q11 q14 q9 q31) (@Tropic.Mag.twoMark q6 q18)))
                           have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2 q14 11 rfl rfl) q31 q12 _ q33 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 5 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q15 (Tropic.Mag.leftMark _ _ _ _ q19))
                           have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q9) (@Iff.refl _) (@And.right _ _ (And.right q30))
                           have q37 := Tropic.spot_intro q6 q27 5 (Tropic.Step.cost q6 q15) 11 rfl rfl
                           let q38 := Tropic.Step.two q6
                           have q39 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 q18)
                           have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39)
                           have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q30))) q12 _ q40
                             (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q42 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q34) q41
                           have q45 := Tropic.Mag.marked _ _ _ _ _ q37 (Tropic.Mag.rootMark q6 q15)
                           have q46 := Tropic.Mag.ofUnit _ _ q15 _ q32
                           let q48 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q14 q16) q17) q13) q11
                           have q49 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q48)
                           have q50 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q49)
                           have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 7 _ 11 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q50)
                           have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ q32) _ q51
                           have q53 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                           have q54 := Tropic.spot_intro q6 q27 7 (Tropic.Step.cost q6 q16) 11 rfl rfl
                           have q55 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q53) (Tropic.Mag.twoMark q6 q48)
                           have q58 := Tropic.spot_intro q6 q27 17 (HB.b (Slot.I s)) 11 rfl rfl
                           have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q27 16 q25 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) _ _ q58 (Tropic.Op.subRow q6 (HB.b (Slot.I s)) q16)
                           have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 18 _ 11 rfl rfl) q24 _ (Tropic.spot_intro q6 q27 15 q24 11 rfl rfl) _ _ q58
                             (@Tropic.Op.subRow q6 _ q24)))
                           have q63 := @Iff.mp _ (Tropic.Good q6 true true q25) (Tropic.Op.leSub q6 (HB.b (Slot.I s)) q16) (@And.left _ _ hs)
                           have q64 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro q6 q27 16 q25 11 rfl rfl) q63
                           have q67 := fun (q65 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 (HB.b (Slot.I s)) q24)) => Iff.mp (Tropic.Op.ltNot q6 q24 (HB.b (Slot.I s))) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 _ q24)
                             (@Tropic.Step.sign_cover q6 _ q65))
                           have q68 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q27 18 _ 11 rfl rfl) (Classical.byContradiction q67)
                           have q69 := Tropic.Lin.plus q6 q27 true q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 16))) q64 (Tropic.Pack.spot (Nat.pow 11 18)) q68
                           have q71 := fun (q57 : ¬Tropic.Promo q6 true q24 q16) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) q57 :); have q62 := (Tropic.Lin.plus _ _ _ _ _
                             (Tropic.Lin.ofZero _ _ true q24 _ q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q61 :);
                             (Tropic.Lin.finish q6 q27 true q24 true (Tropic.Pack.spot (Nat.pow 11 15)) (Tropic.spot_intro q6 q27 15 q24 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 11 18)) (Tropic.Pack.spot (Nat.pow 11 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 17)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 11 16))) (Tropic.Pack.spot (Nat.pow 11 18)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q69) 0 (@Tropic.checked q6 q27 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q24)
                             (@HB.a_pos _)) :)
                           have q72 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71)
                           let q74 := Tropic.Step.zero q6
                           have q78 := fun (q73 : Tropic.Good q6 false false q24) => have q75 := (Iff.mpr (Tropic.Step.inv_good q6 q24 q22 rfl false false) q73 :); have q76 := (Iff.mp (Tropic.Step.inv_good q6 q24 q22 rfl true true)
                             (Tropic.Step.of_zero q6 q22 true q75) :); (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 q74 q24) (HB.a_pos (Slot.I s)) q76 :)
                           have q79 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 15 q24 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) q72 q78 (Tropic.Mag.twoMark q6 q48)
                           have q82 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q17 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                           have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 10 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 q48 _ q17 (Tropic.Mag.leftMark _ _ _ _ q49))
                           have q84 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q17 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                           have q85 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 9 q17 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 10 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q84)
                             (Tropic.Mag.twoMark q6 q48)
                           have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q48 _ q32) _ (Tropic.Mag.plus _ _ _ _ q83 _ q85)
                           have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 9 q17 11 rfl rfl) q82 q12 _ q86 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q88 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q13 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                           have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q48 _ q32) _ (@Tropic.Mag.plus q6 q27 q48 _ (@Tropic.Mag.marked q6 q27 q48 q13 _ (@Tropic.spot_intro q6 q27 12 _ 11 rfl rfl)
                             (@Tropic.Mag.rightMark q6 q48 _ q13 q49)) _ (@Tropic.Mag.weak q6 q27 q48 q38 q13 _ (Tropic.spot_intro q6 q27 11 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 12 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 q13)
                             (@Tropic.Step.cmp_z q6 q17 q13 q9 q88) (Tropic.Mag.twoMark q6 q48)))
                           have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q13 11 rfl rfl) q88 q12 _ q89 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q92 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                             (@Tropic.Mag.rightMark q6 q48 _ q11 (Tropic.Mag.rootMark q6 q48))
                           have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q12 _ q92
                             (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q48 _ q32) _ (@Tropic.Mag.plus q6 q27 q48 _ (@Tropic.Mag.marked q6 q27 q48 q14 _ (@Tropic.spot_intro q6 q27 3 _ 11 rfl rfl)
                             (@Tropic.Mag.leftMark q6 q48 q14 q16 q50)) _ (@Tropic.Mag.weak q6 q27 q48 q38 q14 _ (Tropic.spot_intro q6 q27 2 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 3 _ 11 rfl rfl) (@Tropic.Step.cost_lb q6 q14)
                             (@Tropic.Step.cmp_z q6 q11 q14 q9 q31) (Tropic.Mag.twoMark q6 q48)))
                           have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2 q14 11 rfl rfl) q31 q12 _ q94 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q97 := fun (q47 : Tropic.Cmp q6 q38 q15 q24) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 15 q24 11 rfl rfl) q47
                             (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 q48) :); have q80 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q56 _ q79) :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _
                             (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) q36 q12 _ (Tropic.Mag.plus _ _ _ _ q52 _ q80) (@Tropic.checked q6 q27 _ 11 rfl rfl) :);
                             have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q81 q87) q90 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q91 q93) q95 :); (Tropic.Mag.finish _ _ q96 :)
                           have q98 := Tropic.Mag.strong _ _ q15 _ _ _ (Tropic.spot_intro q6 q27 15 q24 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) q97 q78
                           have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 q15 q38 q15 _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q36)
                             (@Tropic.Mag.twoMark q6 q15)) _ q98
                           have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q45) _ q99
                           have q102 := fun (q44 : ¬Tropic.Cmp q6 q15 q24 q9) => have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 15 q24 11 rfl rfl) q44 q12 _ q100
                             (@Tropic.checked q6 q27 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q101 :)
                           let q104 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q15 q16) q17) q13) q11) q14
                           have q105 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q104)
                           have q106 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q105)
                           have q107 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q106)
                           have q108 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ q32) _ (Tropic.Mag.marked _ _ _ _ _ q54 q107)
                           have q111 := @Iff.mp _ (Tropic.Good q6 true true q23) (Tropic.Op.leSub q6 q22 q16) (@And.left _ _ (@And.right _ _ hs))
                           have q112 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q27 13 q23 11 rfl rfl) q111
                           have q117 := fun (q115 : Tropic.Good q6 true true q22) => @Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 q74 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                             (Tropic.Step.inv_good q6 q24 q22 rfl true true) q115)
                           have q119 := fun (q109 : ¬Tropic.Cmp q6 q38 q22 q16) => have q110 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) q109 :); have q113 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q110 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) q112 :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q27 _ q22 _
                             (@Tropic.Lin.radd q6 q27 q23 _ (@Tropic.spot_intro q6 q27 13 q23 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) q22 _ (Tropic.spot_intro q6 q27 14 q22 11 rfl rfl)
                             (@Tropic.Op.subRow q6 q22 q16))) _ q113 :); (Tropic.Lin.finish q6 q27 true q22 true (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.spot_intro q6 q27 14 q22 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Pack.plus
                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))))) q114 0 (@Tropic.checked q6 q27 _ 11 rfl rfl) q117 :)
                           have q122 := fun (q120 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 q74 q24) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                             (Tropic.Step.inv_good q6 q24 q22 rfl true true) (@Tropic.Step.of_zero q6 q22 _ q120))
                           have q123 := Tropic.Mag.weak q6 q27 q104 q38 q22 (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.spot_intro q6 q27 14 q22 11 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl)
                             (Classical.byContradiction q119) q122 (Tropic.Mag.twoMark q6 q104)
                           have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 q104 q38 q16 _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q53)
                             (@Tropic.Mag.twoMark q6 q104)) _ q123
                           have q126 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q32) _ (@Tropic.Mag.plus q6 q27 q104 _ (@Tropic.Mag.marked q6 q27 q104 q17 _ (@Tropic.spot_intro q6 q27 10 _ 11 rfl rfl)
                             (@Tropic.Mag.rightMark q6 q104 _ q17 q106)) _ (@Tropic.Mag.weak q6 q27 q104 q38 q17 _ (Tropic.spot_intro q6 q27 9 q17 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 10 _ 11 rfl rfl) (Tropic.Step.cost_lb q6 q17)
                             (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q6 q104)))
                           have q127 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 9 q17 11 rfl rfl) q82 q12 _ q126 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q32) _ (@Tropic.Mag.plus q6 q27 q104 _ (@Tropic.Mag.marked q6 q27 q104 q13 _ (@Tropic.spot_intro q6 q27 12 _ 11 rfl rfl)
                             (@Tropic.Mag.rightMark q6 q104 _ q13 (Tropic.Mag.leftMark _ _ _ _ q105))) _ (@Tropic.Mag.weak q6 q27 q104 q38 q13 _ (Tropic.spot_intro q6 q27 11 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 12 _ 11 rfl rfl)
                             (@Tropic.Step.cost_lb q6 q13) (@Tropic.Step.cmp_z q6 q17 q13 q9 q88) (Tropic.Mag.twoMark q6 q104)))
                           have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q13 11 rfl rfl) q88 q12 _ q128 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q131 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 q8 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                             (@Tropic.Mag.rightMark q6 q104 _ q11 q105)
                           have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 q8 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q12 _ q131
                             (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q133 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q32) _ (@Tropic.Mag.plus q6 q27 q104 _ (@Tropic.Mag.marked q6 q27 q104 q14 _ (@Tropic.spot_intro q6 q27 3 _ 11 rfl rfl)
                             (@Tropic.Mag.rightMark q6 q104 _ q14 (Tropic.Mag.rootMark q6 q104))) _ (@Tropic.Mag.weak q6 q27 q104 q38 q14 _ (Tropic.spot_intro q6 q27 2 q14 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 3 _ 11 rfl rfl)
                             (@Tropic.Step.cost_lb q6 q14) (@Tropic.Step.cmp_z q6 q11 q14 q9 q31) (Tropic.Mag.twoMark q6 q104)))
                           have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2 q14 11 rfl rfl) q31 q12 _ q133 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q104 _ q32) _ (@Tropic.Mag.plus q6 q27 q104 _ (@Tropic.Mag.marked q6 q27 q104 q15 _ q37 (@Tropic.Mag.leftMark q6 q104 q15 q16
                             (Tropic.Mag.leftMark _ _ _ _ q106))) _ (@Tropic.Mag.weak q6 q27 q104 q38 q15 _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q36)
                             (Tropic.Mag.twoMark q6 q104)))
                           have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q15 11 rfl rfl) q36 q12 _ q136 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q139 := fun (q103 : ¬Tropic.Cmp q6 q15 q22 q9) => have q125 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 14 q22 11 rfl rfl) q103 q12 _
                             (Tropic.Mag.plus _ _ _ _ q108 _ q124) (@Tropic.checked q6 q27 _ 11 rfl rfl) :); have q130 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q125 q127) q129 :); have q135 := (Tropic.Mag.joinOut _ _ _ _
                             (Tropic.Mag.joinOut _ _ _ _ q130 q132) q134 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q135 q137) :)
                           have q143 := Tropic.Mag.marked _ _ _ _ _ q54 (@Tropic.Mag.rightMark q6 q18 _ q16 q19)
                           have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ q143
                           have q147 := @Iff.mp _ (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 (Slot.t s) q16) (@And.right _ _ (@And.right _ _ hs))
                           have q148 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q27 19 q26 11 rfl rfl) q147
                           have q152 := fun (q145 : ¬Tropic.Cmp q6 q38 (Slot.t s) q16) => have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) q145 :); have q149 := (Tropic.Lin.plus _ _ _ _
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q27 _ _ _
                             (@Tropic.Lin.radd q6 q27 q26 _ (@Tropic.spot_intro q6 q27 19 q26 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 (Slot.t s) 11 rfl rfl)
                             (@Tropic.Op.subRow q6 _ q16))) _ q149 :); (Tropic.Lin.finish q6 q27 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.spot_intro q6 q27 6 (Slot.t s) 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 19)) (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 19))))) q150 0 (@Tropic.checked q6 q27 _ 11 rfl rfl) (@Iff.mp _ _
                             (@Tropic.Op.ltNot q6 q74 _) (@Slot.t_pos s)) :)
                           have q155 := fun (q153 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q74 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6
                             (Slot.t s) true q153)
                           have q156 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 6 (Slot.t s) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) (Classical.byContradiction q152) q155 (Tropic.Mag.twoMark q6 q18)
                           have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 q18 q38 q16 _ (Tropic.spot_intro q6 q27 8 q16 11 rfl rfl) _ _ q54 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q53)
                             (Tropic.Mag.twoMark q6 q18)) _ q156
                           have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q17 _ (@Tropic.spot_intro q6 q27 10 _ 11 rfl rfl)
                             (@Tropic.Mag.rightMark q6 q18 _ q17 (Tropic.Mag.rootMark q6 q18))) _ (@Tropic.Mag.weak q6 q27 q18 q38 q17 _ (Tropic.spot_intro q6 q27 9 q17 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 10 _ 11 rfl rfl)
                             (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q84) (Tropic.Mag.twoMark q6 q18)))
                           have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 9 q17 11 rfl rfl) q82 q12 _ q159 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q162 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q13 _ (@Tropic.spot_intro q6 q27 12 _ 11 rfl rfl)
                             (@Tropic.Mag.leftMark q6 q18 q13 q11 (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q6 q27 q18 q38 q13 _ (Tropic.spot_intro q6 q27 11 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 12 _ 11 rfl rfl)
                             (@Tropic.Step.cost_lb q6 q13) (@Tropic.Step.cmp_z q6 q17 q13 q9 q88) (Tropic.Mag.twoMark q6 q18)))
                           have q163 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q13 11 rfl rfl) q88 q12 _ q162 (@Tropic.checked q6 q27 _ 11 rfl rfl)
                           have q165 := fun (q1 : ¬Slot.Mod q4 s) => have q142 := (fun (q43 : Tropic.Cmp q6 q15 (Slot.t s) q9) => have q140 := (@And.intro (Scale.Mod q4 q22) (Scale.Mod q4 (Slot.t s)) (Classical.byContradiction q139) q43 :);
                             have q141 := (@And.intro (Scale.Mod q4 (Slot.a s)) _ (Classical.byContradiction q102) q140 :); (q1 q141 :) :); have q158 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 11 rfl rfl) _ _
                             (Tropic.spot_intro q6 q27 6 (Slot.t s) 11 rfl rfl) q142 q12 _ (Tropic.Mag.plus _ _ _ _ q144 _ q157) (@Tropic.checked q6 q27 _ 11 rfl rfl) :); have q161 := (Tropic.Mag.joinOut _ _ _ _
                             (Tropic.Mag.joinOut _ _ _ _ q42 q158) q160 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q161 q163) :)
                           exact Classical.byContradiction q165)) (fun t => b.spread (z.powY t p m e).range)
    (mul_nonneg b.amount_nonneg (by (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := z.toParams
                                     let q3 := q2.toSettings
                                     let q4 := q3.G
                                     let q5 := Params.fare q2 p (hnatCast e)
                                     let q6 := Scale.res q4 q5
                                     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                     let q10 := Scale.v q4
                                     let q11 : (Hy ℝ) := hintCast (hnatCast e)
                                     let q12 := q11 * HPrime.log p
                                     let q13 : (Hy ℝ) := hnatCast q3.n
                                     let q14 := Tropic.Step.one q9
                                     let q15 := Scale.v q3.u
                                     let q16 := q3.bar
                                     have q17 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q16 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                     let q18 := Scale.v q3.r
                                     have q19 := Tropic.Step.cmp_link q9 q18 q16 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                                     let q20 := Scale.v (Params.d q2)
                                     let q21 := Scale.v q3.h
                                     let q22 := Params.slotCap q2
                                     let q23 := Params.floorWide q2
                                     let q24 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q20 q18) q21) q10) q15) q22) q23
                                     have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q24)
                                     have q26 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q25)
                                     have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q26)
                                     let q28 := Scale.R.val q6
                                     let q29 := q5 - q28
                                     let q30 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q28
                                     let q31 := Tropic.Op.inv q9 q13
                                     have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q33 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                     let q34 := Tropic.Op.inv q9 2
                                     let q35 := Tropic.Op.sub q9 q33 (HPrime.log p)
                                     let q36 : (Tropic.Basis q9) := { base := 17, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q29) (Tropic.fork q9 1 (fun h => q14) fun h => q30))
                                                                        (Tropic.fork q9 3 (fun h => q28) (Tropic.fork q9 4 (fun h => q16) fun h => q21))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q21)
                                                                        (Tropic.fork q9 7 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 9 (fun h => q12 / q13) (Tropic.fork q9 10 (fun h => q11) fun h => q31))))
                                                                        (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => q11 / q13) (Tropic.fork q9 13 (fun h => HPrime.log p) fun h => q12)) (Tropic.fork q9 15 (fun h =>
                                       q22) (Tropic.fork q9 16 (fun h => Tropic.Step.cost q9 q22) fun h => q23))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => Tropic.Step.cost q9 q23) (Tropic.fork q9 19 (fun h => q20) fun h =>
                                       Tropic.Step.cost q9 q20)) (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q33) fun h => q34) (Tropic.fork q9 23 (fun h => q35) fun h => Tropic.Step.zero q9)))) }
                                     have q37 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 4 q16 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q17)
                                       (Tropic.Mag.rightMark _ _ _ _ q27)
                                     have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q14 17 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                       (@Params.gaps_d q2))) q19 _ q37 (@Tropic.checked q9 q36 _ 17 rfl rfl)
                                     have q39 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                     have q40 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q21 q14) (@Iff.refl _) (And.left (And.right q39))
                                     have q41 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl)
                                     have q42 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q41) _ (@Tropic.Mag.plus q9 q36 q24 _ (@Tropic.Mag.marked q9 q36 q24 q21 _ (@Tropic.spot_intro q9 q36 6 _ 17 rfl rfl)
                                       (@Tropic.Mag.rightMark q9 q24 _ q21 (Tropic.Mag.leftMark _ _ _ _ q26))) _ (@Tropic.Mag.weak q9 q36 q24 _ q21 _ (Tropic.spot_intro q9 q36 5 q21 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 6 _ 17 rfl rfl)
                                       (@Tropic.Step.cost_lb q9 q21) (@Tropic.Step.cmp_z q9 q18 q21 q14 q40) (@Tropic.Mag.twoMark q9 q24)))
                                     have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 5 q21 17 rfl rfl) q40 q19 _ q42 (@Tropic.checked q9 q36 _ 17 rfl rfl)
                                     have q44 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q36 8 _ 17 rfl rfl) (@Tropic.Mag.rightMark q9 q24 _ q10 q26)
                                     have q45 := @Iff.mp _ (¬Tropic.Cmp q9 q21 q10 q14) (@Iff.refl _) (@And.right _ _ (And.right q39))
                                     let q46 := Tropic.Step.two q9
                                     have q47 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q36 7 q10 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 8 _ 17 rfl rfl) (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q45)
                                       (Tropic.Mag.twoMark q9 q24)
                                     have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q41) _ (Tropic.Mag.plus _ _ _ _ q44 _ q47)
                                     have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 7 q10 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                       (And.right q39))) q19 _ q48 (@Tropic.checked q9 q36 _ 17 rfl rfl)
                                     have q50 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q38 q43) q49
                                     have q51 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q41)
                                     have q56 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.sharp) q13 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                     have q58 := fun (q55 : Tropic.Good q9 false false q31) => have q57 := (Iff.mp (Tropic.Step.inv_good q9 q13 q31 rfl false false) q55 :); (Tropic.Step.cmp_z _ _ _ _ q56 q57 :)
                                     have q63 := Tropic.spot_intro q9 q36 13 (HPrime.log p) 17 rfl rfl
                                     have q69 := Tropic.Op.scaleMul _ _ _ q33 _ _ (Tropic.Op.divRow q9 q14 2) (Tropic.Op.oneRow q9)
                                     have q70 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q36 21 q33 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 22 q34 17 rfl rfl) _ _ q69
                                     have q71 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q36 23 q35 17 rfl rfl) _ _ q63 _ _ (Tropic.spot_intro q9 q36 21 q33 17 rfl rfl) (Tropic.Op.subRow q9 q33 (HPrime.log p))
                                     have q72 := Tropic.Lin.ofZero _ _ true q34 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71)
                                     have q73 := @Iff.mp _ (Tropic.Good q9 true true q35) (Tropic.Op.leSub q9 q33 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                     have q74 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (Tropic.spot_intro q9 q36 23 q35 17 rfl rfl) q73
                                     have q76 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                     have q78 := fun (q68 : ¬Tropic.Promo q9 true q34 (HPrime.log p)) => have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q63 q68)
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))) q74 :); (Tropic.Lin.finish q9 q36 true q34 true (Tropic.Pack.spot (Nat.pow 17 22)) (Tropic.spot_intro q9 q36 22 q34 17 rfl rfl) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                        (Tropic.Pack.spot (Nat.pow 17 22)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 23)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 23))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q75) 0
                                                                                                        (@Tropic.checked q9 q36 _ 17 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q76) :)
                                     have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
                                     have q82 := fun (q80 : Tropic.Good q9 false false q34) => Tropic.Op.scalePos _ _ _ _ q76 (Tropic.Step.of_zero _ _ true q80)
                                     have q83 := Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q46 _ _ q79 q82)
                                       (@Tropic.Mag.rightMark q9 q24 _ q15 (Tropic.Mag.leftMark _ _ _ _ q25))
                                     have q88 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q22 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                     have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q41) _ (@Tropic.Mag.plus q9 q36 q24 _ (@Tropic.Mag.marked q9 q36 q24 q22 _ (@Tropic.spot_intro q9 q36 16 _ 17 rfl rfl)
                                       (@Tropic.Mag.rightMark q9 q24 _ q22 q25)) _ (@Tropic.Mag.weak q9 q36 q24 q46 q22 _ (Tropic.spot_intro q9 q36 15 q22 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 16 _ 17 rfl rfl)
                                       (@Tropic.Step.cost_lb q9 q22) (@Tropic.Step.cmp_z q9 q15 q22 q14 q88) (Tropic.Mag.twoMark q9 q24)))
                                     have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 15 q22 17 rfl rfl) q88 q19 _ q89 (@Tropic.checked q9 q36 _ 17 rfl rfl)
                                     have q92 := @Iff.mp _ (¬Tropic.Cmp q9 q22 q23 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                     have q93 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q36 18 _ 17 rfl rfl) (@Tropic.Mag.rightMark q9 q24 _ q23 (Tropic.Mag.rootMark q9 q24))
                                     have q94 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q23 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                     have q95 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q36 17 q23 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 18 _ 17 rfl rfl) (Tropic.Step.cost_lb q9 q23) (Tropic.Step.cmp_z _ _ _ _ q94)
                                       (Tropic.Mag.twoMark q9 q24)
                                     have q96 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q41) _ (Tropic.Mag.plus _ _ _ _ q93 _ q95)
                                     have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 17 q23 17 rfl rfl) q92 q19 _ q96 (@Tropic.checked q9 q36 _ 17 rfl rfl)
                                     have q98 := @Iff.mp _ (¬Tropic.Cmp q9 q23 q20 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                     have q99 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q41) _ (@Tropic.Mag.plus q9 q36 q24 _ (@Tropic.Mag.marked q9 q36 q24 q20 _ (@Tropic.spot_intro q9 q36 20 _ 17 rfl rfl)
                                       (@Tropic.Mag.leftMark q9 q24 q20 q18 q27)) _ (@Tropic.Mag.weak q9 q36 q24 q46 q20 _ (Tropic.spot_intro q9 q36 19 q20 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 20 _ 17 rfl rfl)
                                       (@Tropic.Step.cost_lb q9 q20) (@Tropic.Step.cmp_z q9 q23 q20 q14 q98) (Tropic.Mag.twoMark q9 q24)))
                                     have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 19 q20 17 rfl rfl) q98 q19 _ q99 (@Tropic.checked q9 q36 _ 17 rfl rfl)
                                     have q102 := fun (q7 : ¬Tropic.Cmp q9 q10 (q12 / q13) q14) => have q54 := (fun (q52 : Tropic.Good q9 false false q11) => Tropic.Step.cmp_z _ _ _ _ q7 (@Tropic.Step.prod_left q9 q12 q31 _
                                       (@Tropic.Op.divRow q9 q12 q13) (@Tropic.Step.prod_left q9 q11 _ q12 rfl q52)) :); have q59 := (Tropic.Step.prod_nz q9 q11 q31 (q11 / q13) (Tropic.Op.divRow q9 q11 q13) q54 q58 :);
                                       have q60 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q36 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 11 q31 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 12 _ 17 rfl rfl)
                                       (Tropic.Op.divRow q9 q11 q13) q59 :); have q61 := (Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q60) :); have q62 := (Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.weak q9 q36 q24 q20 _ _
                                       (@Tropic.spot_intro q9 q36 12 _ 17 rfl rfl) q14 _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) he q59 (@Tropic.Mag.leftMark q9 q24 q20 q18 q27)) :); have q66 := (fun
                                       (q64 : Tropic.Good q9 false false q12) => Tropic.Step.cmp_z _ _ _ _ q7 (@Tropic.Step.prod_left q9 q12 q31 _ (@Tropic.Op.divRow q9 q12 q13) q64) :); have q67 := (Tropic.Mag.ofMul _ _ _ _
                                       (Tropic.spot_intro q9 q36 10 q11 17 rfl rfl) _ _ q63 _ _ (Tropic.spot_intro q9 q36 14 q12 17 rfl rfl) rfl q66 :); have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q36 q24 _
                                       (@Tropic.Mag.ofMul q9 q36 q12 _ (Tropic.spot_intro q9 q36 14 q12 17 rfl rfl) q31 _ (Tropic.spot_intro q9 q36 11 q31 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 9 _ 17 rfl rfl)
                                       (@Tropic.Op.divRow q9 q12 q13) (@Tropic.Step.cmp_z q9 q10 _ q14 q7))) _ q83 :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q67) _ q84 :); have q86 := (Tropic.Mag.plus _ _ _ _
                                       (Tropic.Mag.plus _ _ _ _ q51 _ q62) _ q85 :); have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 9 _ 17 rfl rfl) q7 q19 _ q86
                                       (@Tropic.checked q9 q36 _ 17 rfl rfl) :); have q91 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q50 q87) q90 :); have q101 := (Tropic.Mag.joinOut _ _ _ _
                                       (Tropic.Mag.joinOut _ _ _ _ q91 q97) q100 :); (Tropic.Mag.finish _ _ q101 :)
                                     have q103 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q5) (Classical.byContradiction q102)
                                     have q104 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q14 q29) (@Iff.refl _) q103
                                     have q107 := Tropic.Lin.ofGood _ _ true q28 false _ _ (@Tropic.spot_intro q9 q36 9 _ 17 rfl rfl) funds
                                     have q129 := Tropic.Lin.ofZero _ _ false q30 _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 q30 _ (Tropic.spot_intro q9 q36 2 q30 17 rfl rfl) q28 _ (Tropic.spot_intro q9 q36 3 q28 17 rfl rfl) _ _
                                       (@Tropic.spot_intro q9 q36 24 _ 17 rfl rfl) (@Tropic.Op.subRow q9 _ q28)))
                                     have q130 := Tropic.spot_intro q9 q36 24 (Tropic.Step.zero q9) 17 rfl rfl
                                     have q131 := Tropic.Lin.ofGood _ _ false q30 true _ _ q130 rfl
                                     have q139 := Tropic.checked q9 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) 17 rfl rfl
                                     have q141 := fun (q1 : ¬0 ≤ q6) => have q111 := (fun (q110 : Tropic.Good q9 true false q28) => q1 (@Iff.mpr _ _ (@RTrop.le q4 _ q6) q110) :); have q113 := (fun (q105 : ¬Tropic.Promo q9 true q28 q29) =>
                                       have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q29 17 rfl rfl) q105 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 9)) q107 (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 17 0))) q106 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q36 _ q28 _ (@Tropic.Lin.radd q9 q36 q29 _ (@Tropic.spot_intro q9 q36 0 q29 17 rfl rfl) q28 _
                                       (Tropic.spot_intro q9 q36 3 q28 17 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 9 _ 17 rfl rfl) (@Tropic.Op.subRow q9 _ q28))) _ q108 :); (Tropic.Lin.finish q9 q36 true q28 false (Tropic.Pack.spot
                                       (Nat.pow 17 3)) (Tropic.spot_intro q9 q36 3 q28 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q109 0 (@Tropic.checked q9 q36 _ 17 rfl rfl) q111 :) :);
                                       have q114 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113) :); have q117 := (fun (q115 : Tropic.Good q9 false false q28) => have q116 := (@Iff.mpr _ (Tropic.Good q9 true false q28)
                                       (@RTrop.le q4 0 q6) (Tropic.Step.of_zero q9 q28 false q115) :); (q1 q116 :) :); have q122 := (fun (q119 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val q4 0) q28) =>
                                       have q120 := (Tropic.Step.of_zero q9 q28 false (@Iff.mp _ _ (@Tropic.Op.eqZero q9 q28) q119) :); have q121 := (@Iff.mpr _ (Tropic.Good q9 true false q28) (@RTrop.le q4 0 q6) q120 :); (q1 q121 :) :);
                                       have q123 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 0 q6) (Iff.mpr (@Iff.refl _) q122) :); have q125 := (fun (q118 : ¬Tropic.Cmp q9 q10 q14 q30) => @Iff.mp _ (¬¬Grow q10 1 q30) (@Iff.refl _) q123
                                       (@Iff.mpr _ _ (@Iff.refl _) q118) :); have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 2 q30 17 rfl rfl)
                                       (Classical.byContradiction q125) q19 (Tropic.Mag.rootMark q9 q10) :); have q127 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q9 q36 3 q28 17 rfl rfl) _ _
                                       (Tropic.spot_intro q9 q36 0 q29 17 rfl rfl) q114 q117 (Tropic.Mag.twoMark q9 q10) :); have q134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q125) q19 :); have q136 := (fun
                                       (q128 : ¬Tropic.Cmp q9 q46 q30 q28) => have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q36 3 q28 17 rfl rfl) q128 :); have q133 := (Tropic.Lin.plus _ _ _ _
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 24))) q131 (Tropic.Pack.spot (Nat.pow 17 3)) q132 :); (Tropic.Lin.finish q9 q36 false q30 true (Tropic.Pack.spot (Nat.pow 17 2))
                                       (Tropic.spot_intro q9 q36 2 q30 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 24))) (Tropic.Pack.spot (Nat.pow 17 3))))
                                       (Tropic.Lin.plus _ _ _ _ _ q129 _ q133) 0 (@Tropic.checked q9 q36 _ 17 rfl rfl) q134 :) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 2 q30 17 rfl rfl) _ _
                                       (Tropic.spot_intro q9 q36 3 q28 17 rfl rfl) (Classical.byContradiction q136) q134 (Tropic.Mag.twoMark q9 q10) :); have q138 := (Tropic.Mag.plus _ _ _ _ q126 _ (Tropic.Mag.plus _ _ _ _ q127 _ q137) :);
                                       have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q29 17 rfl rfl) _ _ (Tropic.spot_intro q9 q36 1 q14 17 rfl rfl) q104 (Tropic.Step.cmp_link _ q46 _ _ q114 q117) _ q138 q139 :);
                                       (Tropic.Mag.finish _ _ q140 :)
                                     exact Classical.byContradiction q141))) ?_ ?_
  · intro t l r i j
    have ht := hs.mono i.le
    exact b.split_spread ht hp hm j
      (z.res_pow ht hp hm j.left.le e) (z.res_pow ht hp hm j.right.le e)
  intro t i
  have ht := hs.mono i.le
  have sfx : (z.powY t p m e).range ≤
      (z.Y t p m).rollIm (z.G.res (z.fare p e * t.b⁻¹)) :=
    z.powY_range_le ht hp hm (by (set_option backward.isDefEq.respectTransparency false in
                                  let q2 := z.toParams
                                  let q3 := q2.toSettings
                                  let q4 := q3.G
                                  let q5 := Params.fare q2 p (hnatCast e) * (Slot.b t)⁻¹
                                  let q6 := HB.a (Slot.I t)
                                  have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                  let q9 := (Slot.a t)⁻¹
                                  let q10 := Params.slotCap q2
                                  let q11 := Tropic.Step.one q8
                                  let q12 : (Hy ℝ) := hintCast (hnatCast e)
                                  let q13 : (Hy ℝ) := hnatCast q3.n
                                  let q14 := q3.bar
                                  let q15 := Scale.v q3.h
                                  let q16 := Scale.v q4
                                  let q17 := Params.floorWide q2
                                  let q18 := Scale.v (Params.d q2)
                                  let q19 : (Tropic.Basis q8) := { base := 31, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 (HB.b (Slot.I t)) q6) (Tropic.fork q8 1 (fun h => q6)
                                                                     fun h => HB.b (Slot.I t))) (Tropic.fork q8 3 (fun h => Tropic.Op.sub q8 q9 q10) (Tropic.fork q8 4 (fun h => q10) fun h => q9))) (Tropic.fork q8 8 (Tropic.fork q8 6
                                                                     (fun h => q11) (Tropic.fork q8 7 (fun h => q5) fun h => q12)) (Tropic.fork q8 9 (fun h => HPrime.log p) (Tropic.fork q8 10 (fun h => q12 * HPrime.log p) fun h =>
                                                                     Tropic.Op.inv q8 q13)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => q12 * HPrime.log p / q13) (Tropic.fork q8 13 (fun h => (Slot.b t)⁻¹) fun h =>
                                    q12 / q13)) (Tropic.fork q8 15 (fun h => Tropic.Step.cost q8 q10) (Tropic.fork q8 16 (fun h => q14) fun h => q15))) (Tropic.fork q8 20 (Tropic.fork q8 18 (fun h => Tropic.Step.cost q8 q15)
                                    (Tropic.fork q8 19 (fun h => q16) fun h => Tropic.Step.cost q8 q16)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q17) fun h => Tropic.Step.cost q8 q17) (Tropic.fork q8 23 (fun h => q18) fun h =>
                                    Tropic.Step.cost q8 q18)))) }
                                  have q20 := Tropic.spot_intro q8 q19 0 (Tropic.Op.sub q8 (HB.b (Slot.I t)) q6) 31 rfl rfl
                                  have q21 := Tropic.spot_intro q8 q19 2 (HB.b (Slot.I t)) 31 rfl rfl
                                  have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro q8 q19 1 q6 31 rfl rfl) _ _ q21 (Tropic.Op.subRow q8 (HB.b (Slot.I t)) q6)
                                  have q23 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzNeg _ _ _ q22)
                                  let q25 := Scale.v q3.u
                                  have q26 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q14 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                  let q27 := Scale.v q3.r
                                  have q28 := Tropic.Step.cmp_link q8 q27 q14 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                  have q29 := Tropic.spot_intro q8 q19 9 (HPrime.log p) 31 rfl rfl
                                  have q30 := Tropic.spot_intro q8 q19 10 (q12 * HPrime.log p) 31 rfl rfl
                                  let q35 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q16 q18) q27) q15) q10) q17) q25
                                  have q42 := Tropic.spot_intro q8 q19 13 ((Slot.b t)⁻¹) 31 rfl rfl
                                  have q44 := Tropic.Step.inv_good q8 (HB.b (Slot.I t)) ((Slot.b t)⁻¹) rfl false false
                                  have q52 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.sharp) q13 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                  have q54 := fun (q51 : Tropic.Good q8 false false (Tropic.Op.inv q8 q13)) => have q53 := (Iff.mp (@Tropic.Step.inv_good q8 q13 _ rfl _ _) q51 :); (Tropic.Step.cmp_z _ _ _ _ q52 q53 :)
                                  have q60 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q35 _ q17 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                                  have q61 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q60)
                                  have q67 := fun (q63 : Tropic.Good q8 false false q6) => have q64 := (Iff.mpr (Tropic.Step.inv_good q8 q6 q9 rfl false false) q63 :); have q65 := (Iff.mp (Tropic.Step.inv_good q8 q6 q9 rfl true true)
                                    (Tropic.Step.of_zero q8 q9 true q64) :); (@Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q6) (HB.a_pos (Slot.I t)) q65 :)
                                  have q68 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q19 1 q6 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q9 31 rfl rfl) rfl q67
                                  have q69 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q35 _ q17 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                                  have q70 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 15 _ 31 rfl rfl) q69
                                  have q71 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q68) _ q70
                                  have q72 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q10 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                  let q73 := Tropic.Step.two q8
                                  have q74 := Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q8 q19 4 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 15 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q10) (Tropic.Step.cmp_z _ _ _ _ q72)
                                    (Tropic.Mag.twoMark q8 q35)
                                  have q82 := Tropic.spot_intro q8 q19 3 (Tropic.Op.sub q8 q9 q10) 31 rfl rfl
                                  have q83 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 q10)) (Tropic.Op.leSub q8 q9 q10) (@And.left _ _ (@And.right _ _ ht))
                                  have q88 := fun (q86 : Tropic.Good q8 true true q9) => @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q6) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q8 q6 q9 rfl true true) q86)
                                  have q90 := fun (q80 : ¬Tropic.Cmp q8 q73 q9 q10) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q19 4 q10 31 rfl rfl) q80 :); have q84 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q82 q83) :); have q85 := (Tropic.Lin.plus _ _ _ _ _
                                    (@Tropic.Lin.ofZero q8 q19 _ q9 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 3 _ 31 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 4 q10 31 rfl rfl) q9 _ (Tropic.spot_intro q8 q19 5 q9 31 rfl rfl)
                                    (@Tropic.Op.subRow q8 q9 q10))) _ q84 :); (Tropic.Lin.finish q8 q19 true q9 true (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro q8 q19 5 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))) q85 0 (@Tropic.checked q8 q19 _ 31 rfl rfl) q88 :)
                                  have q93 := fun (q91 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q6) (¬Tropic.Good q8 true true q6) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q6) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                    (Tropic.Step.inv_good q8 q6 q9 rfl true true) (@Tropic.Step.of_zero q8 q9 _ q91))
                                  have q94 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 5 q9 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 4 q10 31 rfl rfl) (Classical.byContradiction q90) q93 (Tropic.Mag.twoMark q8 q35)
                                  have q99 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 16 q14 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q26)
                                    (@Tropic.Mag.rightMark q8 q35 _ q27 (Tropic.Mag.leftMark _ _ _ _ q60))
                                  have q100 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 16 q14 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                    (@Params.gaps_d q2))) q28 _ q99 (@Tropic.checked q8 q19 _ 31 rfl rfl)
                                  have q101 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                  have q102 := @Iff.mp _ (¬Tropic.Cmp q8 q27 q15 q11) (@Iff.refl _) (And.left (And.right q101))
                                  have q103 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl)
                                  have q104 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q103) _ (@Tropic.Mag.plus q8 q19 q35 _ (@Tropic.Mag.marked q8 q19 q35 q15 _ (@Tropic.spot_intro q8 q19 18 _ 31 rfl rfl)
                                    (@Tropic.Mag.rightMark q8 q35 _ q15 q60)) _ (@Tropic.Mag.weak q8 q19 q35 q73 q15 _ (Tropic.spot_intro q8 q19 17 q15 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 18 _ 31 rfl rfl)
                                    (@Tropic.Step.cost_lb q8 q15) (@Tropic.Step.cmp_z q8 q27 q15 q11 q102) (Tropic.Mag.twoMark q8 q35)))
                                  have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 17 q15 31 rfl rfl) q102 q28 _ q104 (@Tropic.checked q8 q19 _ 31 rfl rfl)
                                  have q107 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 20 _ 31 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q61)
                                  have q108 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q16 q11) (@Iff.refl _) (@And.right _ _ (And.right q101))
                                  have q109 := Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q8 q19 19 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q16) (Tropic.Step.cmp_z _ _ _ _ q108)
                                    (Tropic.Mag.twoMark q8 q35)
                                  have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q103) _ (Tropic.Mag.plus _ _ _ _ q107 _ q109)
                                  have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 19 q16 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                    (And.right q101))) q28 _ q110 (@Tropic.checked q8 q19 _ 31 rfl rfl)
                                  have q112 := @Iff.mp _ (¬Tropic.Cmp q8 q10 q17 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                  have q113 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q19 22 _ 31 rfl rfl) (@Tropic.Mag.rightMark q8 q35 _ q17 (@Tropic.Mag.leftMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)))
                                  have q114 := @Iff.mp _ (¬Tropic.Cmp q8 q25 q17 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                  have q115 := Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q8 q19 21 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 22 _ 31 rfl rfl) (Tropic.Step.cost_lb q8 q17) (Tropic.Step.cmp_z _ _ _ _ q114)
                                    (Tropic.Mag.twoMark q8 q35)
                                  have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q103) _ (Tropic.Mag.plus _ _ _ _ q113 _ q115)
                                  have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 21 q17 31 rfl rfl) q112 q28 _ q116 (@Tropic.checked q8 q19 _ 31 rfl rfl)
                                  have q119 := @Iff.mp _ (¬Tropic.Cmp q8 q17 q18 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                  have q120 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q103) _ (@Tropic.Mag.plus q8 q19 q35 _ (@Tropic.Mag.marked q8 q19 q35 q18 _ (@Tropic.spot_intro q8 q19 24 _ 31 rfl rfl)
                                    (Tropic.Mag.rightMark _ _ _ _ q61)) _ (@Tropic.Mag.weak q8 q19 q35 q73 q18 _ (Tropic.spot_intro q8 q19 23 q18 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 24 _ 31 rfl rfl) (@Tropic.Step.cost_lb q8 q18)
                                    (@Tropic.Step.cmp_z q8 q17 q18 q11 q119) (Tropic.Mag.twoMark q8 q35)))
                                  have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 23 q18 31 rfl rfl) q119 q28 _ q120 (@Tropic.checked q8 q19 _ 31 rfl rfl)
                                  have q126 := fun (q124 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 (HB.b (Slot.I t)) q6)) => Iff.mp (Tropic.Op.ltNot q8 q6 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 _ q6)
                                    (@Tropic.Step.sign_cover q8 _ q124))
                                  have q127 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ q20 (Classical.byContradiction q126)
                                  have q130 := fun (q1 : ¬Scale.Mod q4 q5) => have q33 := (fun (q31 : Tropic.Good q8 false false (q12 * HPrime.log p)) => Tropic.Step.cmp_z q8 q16 q5 q11 q1 (@Tropic.Step.prod_left q8 _ _ q5 rfl
                                    (@Tropic.Step.prod_left q8 _ _ _ (@Tropic.Op.divRow q8 _ q13) q31)) :); have q34 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 8 q12 31 rfl rfl) _ _ q29 _ _ q30 rfl q33 :); have q38 := (fun
                                    (q36 : Tropic.Good q8 false false (q12 * HPrime.log p / q13)) => Tropic.Step.cmp_z q8 q16 q5 q11 q1 (@Tropic.Step.prod_left q8 _ _ q5 rfl q36) :); have q39 := (Tropic.Mag.ofMul _ _ _ _ q30 _ _
                                    (@Tropic.spot_intro q8 q19 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 12 _ 31 rfl rfl) (Tropic.Op.divRow q8 (q12 * HPrime.log p) q13) q38 :); have q40 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.ofUnit _ _ q35 _ q34) _ (Tropic.Mag.ofUnit _ _ q35 _ q39) :); have q41 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 _ _ (@Tropic.Mag.negUnit q8 q19 _ (@Tropic.Mag.ofOne q8 q19 _
                                    (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl)))) _ q40 :); have q46 := (fun (q43 : Tropic.Good q8 false false (HB.b (Slot.I t))) => have q45 := (Tropic.Step.prod_right q8 (q12 * HPrime.log p / q13)
                                    ((Slot.b t)⁻¹) q5 (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) (Iff.mpr q44 q43) :); (Tropic.Step.cmp_z q8 q16 q5 q11 q1 q45 :) :); have q47 := (Tropic.Mag.negUnit _ _ _
                                    (Tropic.Mag.ofInv _ _ _ _ q21 _ _ q42 rfl q46) :); have q50 := (fun (q48 : Tropic.Good q8 false false q12) => Tropic.Step.cmp_z q8 q16 q5 q11 q1 (@Tropic.Step.prod_left q8 _ _ q5 (@Eq.refl (NSA.Obj.El
                                    (fixed ℝ)) q5) (@Tropic.Step.prod_left q8 _ _ _ (Tropic.Op.divRow q8 (q12 * HPrime.log p) q13) (@Tropic.Step.prod_left q8 q12 _ _ rfl q48))) :); have q55 := (Tropic.Step.prod_nz q8 q12
                                    (Tropic.Op.inv q8 q13) (q12 / q13) (Tropic.Op.divRow q8 q12 q13) q50 q54 :); have q56 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q19 8 q12 31 rfl rfl) _ _
                                    (@Tropic.spot_intro q8 q19 11 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 14 _ 31 rfl rfl) (Tropic.Op.divRow q8 q12 q13) q55 :); have q57 := (Tropic.Mag.ofUnit _ _ q35 _
                                    (Tropic.Mag.negUnit _ _ _ q56) :); have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 q35 _ (@Tropic.Mag.ofMul q8 q19 _ _ (@Tropic.spot_intro q8 q19 12 _ 31 rfl rfl) _ _ q42 q5 _
                                    (Tropic.spot_intro q8 q19 7 q5 31 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q5) (@Tropic.Step.cmp_z q8 q16 q5 q11 q1))) _ q57 :); have q59 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.ofUnit _ _ q35 _ q47) _ q58 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q8 q19 14 _ 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) he q55
                                    (Tropic.Mag.rightMark _ _ _ _ q61) :); have q77 := (fun (q75 : Tropic.Good q8 false false (HPrime.log p)) => Tropic.Step.cmp_z q8 q16 q5 q11 q1 (@Tropic.Step.prod_left q8 _ _ q5 (@Eq.refl (NSA.Obj.El
                                    (fixed ℝ)) q5) (@Tropic.Step.prod_left q8 _ _ _ (Tropic.Op.divRow q8 (q12 * HPrime.log p) q13) (@Tropic.Step.prod_right q8 q12 _ _ rfl q75))) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
                                    (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q77 (@Tropic.Mag.rightMark q8 q35 _ q25 (@Tropic.Mag.rootMark q8 q35)) :); have q123 := (fun
                                    (q24 : Tropic.Promo q8 true q6 (HB.b (Slot.I t))) => have q79 := (Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q8 q19 1 q6 31 rfl rfl) _ _ q21 (Tropic.Step.promo_cmp _ _ _ _ q24) q67
                                    (Tropic.Mag.twoMark q8 q35) :); have q95 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q78) _ (Tropic.Mag.plus _ _ _ _ q79 _ q94) :); have q96 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.plus _ _ _ _ q62 _ q71) _ q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q41 _ q59) _ q96 :); have q98 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) _ _ (Tropic.spot_intro q8 q19 7 q5 31 rfl rfl) q1 q28 _ q97 (@Tropic.checked q8 q19 _ 31 rfl rfl) :); have q106 := (Tropic.Mag.joinOut _ _ _ _
                                    (Tropic.Mag.joinOut _ _ _ _ q98 q100) q105 :); have q118 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q106 q111) q117 :); have q122 := (Tropic.Mag.joinOut _ _ _ _
                                    (Tropic.Mag.joinOut _ _ _ _ q118 q121) (@Tropic.Mag.forceOut q8 q19 q35 q25 q11 _ (Tropic.spot_intro q8 q19 6 q11 31 rfl rfl) q10 _ (Tropic.spot_intro q8 q19 4 q10 31 rfl rfl) q72 q28 _
                                    (@Tropic.Mag.plus q8 q19 q35 _ (Tropic.Mag.ofUnit _ _ q35 _ q103) _ (@Tropic.Mag.plus q8 q19 q35 _ q70 _ q74)) (@Tropic.checked q8 q19 _ 31 rfl rfl)) :); (Tropic.Mag.finish _ _ q122 :) :);
                                    have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q21 q123) (Tropic.Pack.spot (Nat.pow 31 0)) q127 :);
                                    (Tropic.Lin.finish q8 q19 true q6 true (Tropic.Pack.spot (Nat.pow 31 1)) (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.spot
                                       (Nat.pow 31 0)))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q128) 0 (@Tropic.checked q8 q19 _ 31 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q6) (HB.a_pos (Slot.I t))) :)
                                  exact Classical.byContradiction q130)) (by
      rw [Mode.flag,if_pos r,mul_zero,sub_zero,mul_assoc,
        inv_mul_cancel₀ t.b_pos.ne',mul_one]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := z.toSettings
       let q3 := Scale.v q2.sharp
       let q4 := Params.fare z.toParams p (hnatCast e)
       have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
       let q7 := q4 - q4
       let q8 := hintCast (hnatCast e) * HPrime.log p / hnatCast q2.n
       let q9 := max q7 0
       let q10 := Tropic.Op.sub q6 q9 q7
       let q11 := Tropic.Step.zero q6
       let q12 := Tropic.Op.sub q6 q9 q11
       let q13 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q7) (Tropic.fork q6 1 (fun h => q8) fun h => q10)) (Tropic.fork q6 3 (fun h => q9) (Tropic.fork q6 4 (fun h => q12) fun h => q11)) }
       have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 1 q8 13 rfl rfl) (Tropic.Op.subRow q6 q8 q8)
       have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q13 2 q10 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 0 q7 13 rfl rfl) _ _ (Tropic.spot_intro q6 q13 3 q9 13 rfl rfl) (Tropic.Op.subRow q6 q9 q7)
       have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
       let q19 := Tropic.Step.one q6
       let q21 := q2.bar
       have q22 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q2.u) q21 q19) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q2)))
       have q23 := Tropic.Step.cmp_link q6 (Scale.v q2.r) q21 q19 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q22)
       have q26 := Tropic.Lin.rzPlus _ _ _ q14 _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rzNeg q6 q13 _ q15) _ (@Tropic.Lin.radd q6 q13 q12 _ (@Tropic.spot_intro q6 q13 4 q12 13 rfl rfl) q11 _
         (@Tropic.spot_intro q6 q13 5 q11 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 3 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q11)))
       have q27 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q11)
       have q28 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 5 q11 13 rfl rfl) q27
       have q37 := fun (q25 : ¬Tropic.Good q6 false false q10) => have q29 := (Tropic.Step.of_zero _ q12 true (Tropic.Op.maxComp q6 q7 q11 q25) :); have q30 := (Tropic.Lin.ofGood q6 q13 true q10 true q12 (Tropic.Pack.spot (Nat.pow 13 4))
         (Tropic.spot_intro q6 q13 4 q12 13 rfl rfl) q29 :); have q31 := (Tropic.Lin.plus q6 q13 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q28 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) q30 :);
         have q32 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q31 :); have q35 := (fun (q33 : Tropic.Good q6 true true q10) => have q34 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxX q6 q7 q11) q33 :);
         (q25 q34 :) :); (Tropic.Lin.finish q6 q13 true q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q13 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                            (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 13 3)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) q32 0
                            (@Tropic.checked q6 q13 _ 13 rfl rfl) q35 :)
       have q43 := fun (q1 : ¬AlmostLE q3 q4 q4) => have q20 := (fun (q18 : ¬Tropic.Cmp q6 q3 q19 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q18) :); have q24 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q20) q23 :);
         have q39 := (fun (q17 : Tropic.Cmp q6 (Tropic.Step.two q6) q9 q10) => Tropic.Step.cmp_link _ _ _ _ q17 q24 (Classical.byContradiction q37) :); have q40 := (Tropic.Lin.ofSmall _ _ false _ true _ _
         (Tropic.spot_intro q6 q13 2 q10 13 rfl rfl) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) q40 :);
         (Tropic.Lin.finish q6 q13 false q9 true (Tropic.Pack.spot (Nat.pow 13 3)) (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) q41 0 (@Tropic.checked q6 q13 _ 13 rfl rfl) q24 :)
       exact Classical.byContradiction q43))
  rw [show b.amount * z.G.res (z.fare p e) * z.G.res (t.mu/t.b) =
      z.G.res (z.fare p e * t.b⁻¹) * (z.mass b.U * z.G.res t.mu - z.mass b.L * z.G.res t.mu) by
    rw [div_eq_mul_inv,Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := z.toParams
                                          let q3 := q2.toSettings
                                          let q4 := q3.G
                                          have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                          let q7 := Scale.v q3.u
                                          let q8 := q3.bar
                                          let q9 := Tropic.Step.one q6
                                          have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                          let q11 := Scale.v q3.r
                                          have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                          let q14 := Tropic.Step.zero q6
                                          have q16 := fun (q13 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q14 (Slot.t t)) (Slot.t_pos t)
                                            (Tropic.Step.of_zero q6 (Slot.t t) true q13)
                                          let q18 := HB.ell (Slot.I t)
                                          have q20 := fun (q17 : Tropic.Good q6 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos (Slot.I t)) (Tropic.Step.of_zero q6 q18 true q17)
                                          have q21 := Tropic.Step.prod_nz q6 (Slot.t t) q18 (Slot.t t * Slot.ell t) rfl q16 q20
                                          let q22 := Params.slotCap q2
                                          let q23 := Params.floorWide q2
                                          let q24 := Scale.v (Params.d q2)
                                          let q25 := Scale.v q3.h
                                          let q26 := Tropic.Op.sub q6 (Slot.t t) q22
                                          let q27 : (Tropic.Basis q6) := { base := 13, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => Slot.t t * Slot.ell t) (Tropic.fork q6 2 (fun h =>
                                                                             Slot.t t) fun h => q18)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q22) fun h => q22) (Tropic.fork q6 6 (fun h => q23) fun h =>
                                                                             Tropic.Step.cost q6 q23))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q24) fun h => Tropic.Step.cost q6 q24) (Tropic.fork q6 10 (fun h => q8)
                                            fun h => q25)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q25) fun h => Scale.v q4) (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 (Scale.v q4)) (Tropic.fork q6 15
                                            (fun h => q26) fun h => Tropic.Op.sub q6 q9 q18)))) }
                                          have q28 := Tropic.spot_intro q6 q27 1 (Slot.t t * Slot.ell t) 13 rfl rfl
                                          have q29 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Slot.t t * Slot.ell t)
                                          have q30 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 2 (Slot.t t) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q18 13 rfl rfl) _ _ q28 q29 q21
                                          let q31 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q22) q23) q24) q11) q25
                                          have q32 := Tropic.Mag.leftMark q6 q31 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q4) q22) q23) q24) q11) q25 (Tropic.Mag.rootMark q6 q31)
                                          have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q32)
                                          have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
                                          have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 4 _ 13 rfl rfl) q34
                                          have q36 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q30) _ q35
                                          have q37 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q22 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                          have q38 := Tropic.spot_intro q6 q27 4 (Tropic.Step.cost q6 q22) 13 rfl rfl
                                          let q39 := Tropic.Step.two q6
                                          have q40 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q27 5 q22 13 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q37) (Tropic.Mag.twoMark q6 q31)
                                          have q43 := @Iff.mp _ (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 (Slot.t t) q22) (@And.right _ _ (@And.right _ _ ht))
                                          have q44 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q6 q27 15 q26 13 rfl rfl) q43
                                          have q48 := fun (q41 : ¬Tropic.Promo q6 true (Slot.t t) q22) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 5 q22 13 rfl rfl) q41 :);
                                            have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))) q44 :); have q46 := (Tropic.Lin.plus _ _ _ _ _
                                            (@Tropic.Lin.ofZero q6 q27 _ _ _ (@Tropic.Lin.radd q6 q27 q26 _ (@Tropic.spot_intro q6 q27 15 q26 13 rfl rfl) q22 _ (Tropic.spot_intro q6 q27 5 q22 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2
                                            (Slot.t t) 13 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ q45 :); (Tropic.Lin.finish q6 q27 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q6 q27 2 (Slot.t t) 13 rfl rfl)
                                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))
                                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 15))))) q46 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _
                                            (Tropic.Op.ltNot q6 q14 (Slot.t t)) (Slot.t_pos t)) :)
                                          have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                          have q50 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q27 2 (Slot.t t) 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 5 q22 13 rfl rfl) q49 q16 (Tropic.Mag.twoMark q6 q31)
                                          have q52 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) q18 _
                                            (Tropic.spot_intro q6 q27 3 q18 13 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@Tropic.Op.subRow q6 q9 q18)))
                                          have q56 := fun (q54 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q18)) => @Iff.mp (q18 < 1) _ (Tropic.Op.ltNot q6 q18 q9) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q18)
                                            (@Tropic.Step.sign_cover q6 _ q54))
                                          have q57 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q6 q27 16 _ 13 rfl rfl) (Classical.byContradiction q56)
                                          have q60 := fun (q51 : ¬Tropic.Cmp q6 q39 q18 q9) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) q51 :); have q58 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q53 (Tropic.Pack.spot (Nat.pow 13 16)) q57 :);
                                            (Tropic.Lin.finish q6 q27 true q18 true (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.spot_intro q6 q27 3 q18 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 13 0))) (Tropic.Pack.spot (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0 (@Tropic.checked q6 q27 _ 13 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q14 q18) (HB.ell_pos
                                            (Slot.I t))) :)
                                          have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 3 q18 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (Classical.byContradiction q60) q20 (Tropic.Mag.twoMark q6 q31)
                                          have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
                                          have q63 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))))))) 13 rfl rfl
                                          have q65 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q23 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                          have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl)
                                          have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (@Tropic.Mag.rightMark q6 q31 _ q23 q33)
                                          have q68 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q23 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                          have q69 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q6 q27 6 q23 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 7 _ 13 rfl rfl) (Tropic.Step.cost_lb q6 q23) (Tropic.Step.cmp_z _ _ _ _ q68)
                                            (Tropic.Mag.twoMark q6 q31)
                                          have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
                                          have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q23 13 rfl rfl) q65 q12 _ q70 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                          have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q23 q24 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                          have q73 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (@Tropic.Mag.plus q6 q27 q31 _ (@Tropic.Mag.marked q6 q27 q31 q24 _ (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl)
                                            (@Tropic.Mag.rightMark q6 q31 _ q24 (Tropic.Mag.leftMark _ _ _ _ q32))) _ (@Tropic.Mag.weak q6 q27 q31 q39 q24 _ (Tropic.spot_intro q6 q27 8 q24 13 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 q27 9 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q24) (@Tropic.Step.cmp_z q6 q23 q24 q9 q72) (Tropic.Mag.twoMark q6 q31)))
                                          have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q24 13 rfl rfl) q72 q12 _ q73 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                          have q76 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                            (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q31 _ q11 q32)
                                          have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q8 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (@Params.gaps_d q2))) q12 _ q76 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                          have q78 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                          have q79 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q25 q9) (@Iff.refl _) (And.left (And.right q78))
                                          have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ (@Tropic.Mag.plus q6 q27 q31 _ (@Tropic.Mag.marked q6 q27 q31 q25 _ (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl)
                                            (@Tropic.Mag.rightMark q6 q31 _ q25 (Tropic.Mag.rootMark q6 q31))) _ (@Tropic.Mag.weak q6 q27 q31 q39 q25 _ (Tropic.spot_intro q6 q27 11 q25 13 rfl rfl) _ _
                                            (@Tropic.spot_intro q6 q27 12 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 q25) (@Tropic.Step.cmp_z q6 q11 q25 q9 q79) (Tropic.Mag.twoMark q6 q31)))
                                          have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (Tropic.spot_intro q6 q27 11 q25 13 rfl rfl) q79 q12 _ q80 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                          have q83 := Tropic.Mag.weak _ _ _ q39 _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Step.cost_lb q6 _) (@Tropic.Step.cmp_z q6 q25 _ q9
                                            (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q78)))) (Tropic.Mag.twoMark q6 q31)
                                          have q84 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q27 q31 _ _ (@Tropic.spot_intro q6 q27 14 _ 13 rfl rfl) (@Tropic.Mag.leftMark q6 q31 _ q22 (Tropic.Mag.leftMark _ _ _ _ q33))) _ q83
                                          have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q66) _ q84
                                          have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 13 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                            (And.right q78))) q12 _ q85 (@Tropic.checked q6 q27 _ 13 rfl rfl)
                                          have q88 := fun (q1 : ¬Scale.Mod q4 (Slot.mu t)) => have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 13 rfl rfl) _ _ q28 q1 q12 _
                                            (Tropic.Mag.plus _ _ _ _ q36 _ q62) q63 :); have q75 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q64 q71) q74 :); have q82 := (Tropic.Mag.joinOut _ _ _ _
                                            (Tropic.Mag.joinOut _ _ _ _ q75 q77) q81 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q82 q86) :)
                                          exact Classical.byContradiction q88)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                     let q2 := z.toParams
                                                                                     let q3 := q2.toSettings
                                                                                     let q4 := q3.G
                                                                                     let q5 := HB.a (Slot.I t)
                                                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                     let q8 := (Slot.a t)⁻¹
                                                                                     let q9 := Params.slotCap q2
                                                                                     let q10 := Tropic.Step.one q7
                                                                                     let q11 := Params.floorWide q2
                                                                                     let q12 := Scale.v (Params.d q2)
                                                                                     let q13 := q3.bar
                                                                                     let q14 := Scale.v q3.h
                                                                                     let q15 := Scale.v q4
                                                                                     let q16 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 (HB.b
                                                                                                                        (Slot.I t)) q5) fun h => q5) (Tropic.fork q7 2 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q7 q8 q9))
                                                                                                                        (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q9) fun h => q8) (Tropic.fork q7 6 (fun h => q10) (Tropic.fork q7 7
                                                                                                                        (fun h => (Slot.b t)⁻¹) fun h => Tropic.Step.cost q7 q9)))) (Tropic.fork q7 12 (Tropic.fork q7 10 (Tropic.fork q7 9
                                                                                       (fun h => q11) fun h => Tropic.Step.cost q7 q11) (Tropic.fork q7 11 (fun h => q12) fun h => Tropic.Step.cost q7 q12)) (Tropic.fork q7 14
                                                                                       (Tropic.fork q7 13 (fun h => q13) fun h => q14) (Tropic.fork q7 15 (fun h => Tropic.Step.cost q7 q14) (Tropic.fork q7 16 (fun h => q15) fun h =>
                                                                                       Tropic.Step.cost q7 q15)))) }
                                                                                     have q17 := Tropic.spot_intro q7 q16 0 (Tropic.Op.sub q7 (HB.b (Slot.I t)) q5) 15 rfl rfl
                                                                                     have q18 := Tropic.spot_intro q7 q16 2 (HB.b (Slot.I t)) 15 rfl rfl
                                                                                     have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q5 15 rfl rfl) _ _ q18 (Tropic.Op.subRow q7 (HB.b (Slot.I t)) q5)
                                                                                     have q20 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                                     have q22 := Tropic.spot_intro q7 q16 7 ((Slot.b t)⁻¹) 15 rfl rfl
                                                                                     let q23 := Scale.v q3.u
                                                                                     have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q13 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                     let q25 := Scale.v q3.r
                                                                                     have q26 := Tropic.Step.cmp_link q7 q25 q13 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                                                                     have q28 := Tropic.Step.inv_good q7 (HB.b (Slot.I t)) ((Slot.b t)⁻¹) rfl false false
                                                                                     let q32 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 q15 q9) q11) q12) q25) q14
                                                                                     have q37 := fun (q33 : Tropic.Good q7 false false q5) => have q34 := (Iff.mpr (Tropic.Step.inv_good q7 q5 q8 rfl false false) q33 :); have q35 := (Iff.mp
                                                                                       (Tropic.Step.inv_good q7 q5 q8 rfl true true) (Tropic.Step.of_zero q7 q8 true q34) :);
                                                                                       (@Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5) (HB.a_pos (Slot.I t)) q35 :)
                                                                                     have q38 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q16 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl) rfl q37
                                                                                     have q41 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q32 _ q25 (@Tropic.Mag.leftMark q7 q32 _ q14 (@Tropic.Mag.rootMark q7 q32)))
                                                                                     have q42 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                                                                     have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 8 _ 15 rfl rfl) q42
                                                                                     have q44 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                     let q45 := Tropic.Step.two q7
                                                                                     have q46 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 8 _ 15 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7 q32)
                                                                                     have q50 := Tropic.spot_intro q7 q16 3 (Tropic.Op.sub q7 q8 q9) 15 rfl rfl
                                                                                     have q51 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q9)) (Tropic.Op.leSub q7 q8 q9) (@And.left _ _ (@And.right _ _ ht))
                                                                                     have q56 := fun (q54 : Tropic.Good q7 true true q8) => @Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5)
                                                                                       (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q5 q8 rfl true true) q54)
                                                                                     have q58 := fun (q48 : ¬Tropic.Cmp q7 q45 q8 q9) => have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) q48 :);
                                                                                       have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                       (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q50 q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q8 _ (@Tropic.Lin.radd q7 q16 _ _
                                                                                       (@Tropic.spot_intro q7 q16 3 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl)
                                                                                       (@Tropic.Op.subRow q7 q8 q9))) _ q52 :); (Tropic.Lin.finish q7 q16 true q8 true (Tropic.Pack.spot (Nat.pow 15 5))
                                                                                                                                   (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 15 3))))) q53 0 (@Tropic.checked q7 q16 _ 15 rfl rfl) q56 :)
                                                                                     have q61 := fun (q59 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5)
                                                                                       (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q5 q8 rfl true true) (@Tropic.Step.of_zero q7 q8 _ q59))
                                                                                     have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl)
                                                                                       (Classical.byContradiction q58) q61 (Tropic.Mag.twoMark q7 q32)
                                                                                     have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q11 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                                     have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl)
                                                                                     have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 q32 _ q11 q41)
                                                                                     have q68 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q11 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                     have q69 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 9 q11 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 10 _ 15 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q7 q32)
                                                                                     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
                                                                                     have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 9 q11 15 rfl rfl) q65 q26 _ q70
                                                                                       (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                     have q72 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                                     have q73 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q32 _ q25 (@Tropic.Mag.leftMark q7 q32 _ q14 (@Tropic.Mag.rootMark q7 q32)))
                                                                                     have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 12 _ 15 rfl rfl) q73
                                                                                     have q75 := Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.weak q7 q16 q32 q45 q12 _ (Tropic.spot_intro q7 q16 11 q12 15 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q7 q16 12 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 q12) (@Tropic.Step.cmp_z q7 q11 q12 q10 q72) (Tropic.Mag.twoMark q7 q32))
                                                                                     have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ q75
                                                                                     have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 11 q12 15 rfl rfl) q72 q26 _ q76
                                                                                       (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                     have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 13 q13 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) (@And.right _ _
                                                                                       (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q24) (@Tropic.Mag.rightMark q7 q32 _ q25 (@Tropic.Mag.leftMark q7 q32 _ q14
                                                                                       (@Tropic.Mag.rootMark q7 q32)))
                                                                                     have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 13 q13 15 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q26 _ q79 (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                     have q81 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                     have q82 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q14 q10) (@Iff.refl _) (And.left (And.right q81))
                                                                                     have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 15 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 q32 _ q14 (@Tropic.Mag.rootMark q7 q32))
                                                                                     have q84 := Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q7 q16 q32 q45 q14 _ (Tropic.spot_intro q7 q16 14 q14 15 rfl rfl) _ _
                                                                                       (@Tropic.spot_intro q7 q16 15 _ 15 rfl rfl) (@Tropic.Step.cost_lb q7 q14) (@Tropic.Step.cmp_z q7 q25 q14 q10 q82) (Tropic.Mag.twoMark q7 q32))
                                                                                     have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ q84
                                                                                     have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 14 q14 15 rfl rfl) q82 q26 _ q85
                                                                                       (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                     have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                                                                     have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 17 _ 15 rfl rfl) q88
                                                                                     have q90 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q15 q10) (@Iff.refl _) (@And.right _ _ (And.right q81))
                                                                                     have q91 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 16 q15 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 17 _ 15 rfl rfl)
                                                                                       (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q7 q32)
                                                                                     have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)
                                                                                     have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ (Tropic.spot_intro q7 q16 16 q15 15 rfl rfl) (@Iff.mp _ _
                                                                                       (@Iff.refl _) (@And.right _ _ (And.right q81))) q26 _ q92 (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                     have q98 := fun (q96 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I t)) q5)) => Iff.mp (Tropic.Op.ltNot q7 q5 (HB.b (Slot.I t))) (HB.lt
                                                                                       (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q5) (@Tropic.Step.sign_cover q7 _ q96))
                                                                                     have q99 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 (Classical.byContradiction q98)
                                                                                     have q102 := fun (q1 : ¬Scale.Mod q4 (Slot.b t)⁻¹) => have q30 := (fun (q27 : Tropic.Good q7 false false (HB.b (Slot.I t))) => Tropic.Step.cmp_z q7 q15
                                                                                       ((Slot.b t)⁻¹) q10 q1 (Iff.mpr q28 q27) :); have q31 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q18 _ _ q22 rfl q30) :);
                                                                                       have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q31) _ (Tropic.Mag.ofUnit _ _ q32 _ q38) :); have q40 := (Tropic.Mag.plus _ _ _ _
                                                                                       (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.ofOne q7 q16 _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl))) _ q39 :); have q95 := (fun
                                                                                       (q21 : Tropic.Promo q7 true q5 (HB.b (Slot.I t))) => have q47 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 1 q5 15 rfl rfl) _ _ q18
                                                                                       (Tropic.Step.promo_cmp _ _ _ _ q21) q37 (Tropic.Mag.twoMark q7 q32) :); have q63 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q46) _
                                                                                       (Tropic.Mag.plus _ _ _ _ q47 _ q62) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ q22 q1 q26 _
                                                                                       (Tropic.Mag.plus _ _ _ _ q40 _ q63) (@Tropic.checked q7 q16 _ 15 rfl rfl) :); have q78 := (Tropic.Mag.joinOut _ _ _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q64 q71) q77 :); have q87 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q80) q86 :); (Tropic.Mag.finish _ _
                                                                                       (Tropic.Mag.joinOut _ _ _ _ q87 q93) :) :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                       (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q95) (Tropic.Pack.spot (Nat.pow 15 0)) q99 :);
                                                                                       (Tropic.Lin.finish q7 q16 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                          (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                          (Tropic.Lin.plus _ _ _ _ _ q20 _ q100) 0 (@Tropic.checked q7 q16 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5) (HB.a_pos
                                                                                       (Slot.I t))) :)
                                                                                     exact Classical.byContradiction q102)),Scale.res_mul (by 
                                                                           (set_option backward.isDefEq.respectTransparency false in
                                                                            let q2 := z.toParams
                                                                            let q3 := q2.toSettings
                                                                            let q4 := q3.G
                                                                            have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                            let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                            let q7 := Scale.v q3.u
                                                                            let q8 := q3.bar
                                                                            let q9 := Tropic.Step.one q6
                                                                            have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                            let q11 := Scale.v q3.r
                                                                            have q12 := Tropic.Step.cmp_link q6 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                            let q13 := Scale.v (Params.d q2)
                                                                            let q14 := Scale.v q3.h
                                                                            let q15 := Scale.v q4
                                                                            let q16 := Params.slotCap q2
                                                                            let q17 := Params.floorWide q2
                                                                            let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q11) q14) q15) q7) q16) q17
                                                                            have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                                                            have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                                            have q21 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                                            let q22 : (Hy ℝ) := hintCast (hnatCast e)
                                                                            let q23 := q22 * HPrime.log p
                                                                            let q24 : (Hy ℝ) := hnatCast q3.n
                                                                            let q25 := q23 / q24
                                                                            let q26 := Tropic.Op.inv q6 q24
                                                                            let q27 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8)
                                                                                                               (Tropic.fork q6 2 (fun h => q14) fun h => Tropic.Step.cost q6 q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q15) fun h =>
                                                                                                               Tropic.Step.cost q6 q15) (Tropic.fork q6 6 (fun h => q25) (Tropic.fork q6 7 (fun h => q22) fun h => HPrime.log p))))
                                                                                                               (Tropic.fork q6 12 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => q23) fun h => q26) (Tropic.fork q6 11 (fun h => q22 / q24)
                                                                              fun h => q16)) (Tropic.fork q6 14 (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 15 (fun h => Tropic.Step.cost q6 q17)
                                                                              (Tropic.fork q6 16 (fun h => q13) fun h => Tropic.Step.cost q6 q13)))) }
                                                                            have q28 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) (And.right (Settings.on_r q3))
                                                                              (Tropic.Step.cmp_z _ _ _ _ q10) (Tropic.Mag.rightMark _ _ _ _ q21)
                                                                            have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.right _ _ (@Params.gaps_d q2))) q12 _ q28 (@Tropic.checked q6 q27 _ 17 rfl rfl)
                                                                            have q30 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                            have q31 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q14 q9) (@Iff.refl _) (And.left (And.right q30))
                                                                            have q32 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl)
                                                                            have q33 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q14 _
                                                                              (@Tropic.spot_intro q6 q27 3 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q14 (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q6 q27 q18 _ q14 _
                                                                              (Tropic.spot_intro q6 q27 2 q14 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 3 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 q14) (@Tropic.Step.cmp_z q6 q11 q14 q9 q31)
                                                                              (@Tropic.Mag.twoMark q6 q18)))
                                                                            have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 2 q14 17 rfl rfl) q31 q12 _ q33
                                                                              (@Tropic.checked q6 q27 _ 17 rfl rfl)
                                                                            have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 5 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q15 q20)
                                                                            have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q9) (@Iff.refl _) (@And.right _ _ (And.right q30))
                                                                            have q37 := Tropic.spot_intro q6 q27 5 (Tropic.Step.cost q6 q15) 17 rfl rfl
                                                                            let q38 := Tropic.Step.two q6
                                                                            have q39 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 4 q15 17 rfl rfl) _ _ q37 (Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                              (Tropic.Mag.twoMark q6 q18)
                                                                            have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (Tropic.Mag.plus _ _ _ _ q35 _ q39)
                                                                            have q41 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q15 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                              (@And.right _ _ (And.right q30))) q12 _ q40 (@Tropic.checked q6 q27 _ 17 rfl rfl)
                                                                            have q42 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q34) q41
                                                                            have q43 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q32)
                                                                            have q44 := Tropic.spot_intro q6 q27 8 (HPrime.log p) 17 rfl rfl
                                                                            have q55 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.sharp) q24 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                            have q57 := fun (q54 : Tropic.Good q6 false false q26) => have q56 := (Iff.mp (Tropic.Step.inv_good q6 q24 q26 rfl false false) q54 :);
                                                                              (Tropic.Step.cmp_z _ _ _ _ q55 q56 :)
                                                                            have q69 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                            have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q16 _
                                                                              (@Tropic.spot_intro q6 q27 13 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q16 q19)) _ (@Tropic.Mag.weak q6 q27 q18 q38 q16 _
                                                                              (Tropic.spot_intro q6 q27 12 q16 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 13 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 q16) (@Tropic.Step.cmp_z q6 q7 q16 q9 q69)
                                                                              (Tropic.Mag.twoMark q6 q18)))
                                                                            have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 12 q16 17 rfl rfl) q69 q12 _ q70
                                                                              (@Tropic.checked q6 q27 _ 17 rfl rfl)
                                                                            have q73 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q17 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                                            have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 15 _ 17 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q17 (Tropic.Mag.rootMark q6 q18))
                                                                            have q75 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q17 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                            have q76 := Tropic.spot_intro q6 q27 15 (Tropic.Step.cost q6 q17) 17 rfl rfl
                                                                            have q77 := Tropic.Mag.weak _ _ _ q38 _ _ (Tropic.spot_intro q6 q27 14 q17 17 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q75)
                                                                              (Tropic.Mag.twoMark q6 q18)
                                                                            have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (Tropic.Mag.plus _ _ _ _ q74 _ q77)
                                                                            have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 14 q17 17 rfl rfl) q73 q12 _ q78
                                                                              (@Tropic.checked q6 q27 _ 17 rfl rfl)
                                                                            have q80 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q13 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                                            have q81 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q32) _ (@Tropic.Mag.plus q6 q27 q18 _ (@Tropic.Mag.marked q6 q27 q18 q13 _
                                                                              (@Tropic.spot_intro q6 q27 17 _ 17 rfl rfl) (@Tropic.Mag.leftMark q6 q18 q13 q11 q21)) _ (@Tropic.Mag.weak q6 q27 q18 q38 q13 _
                                                                              (Tropic.spot_intro q6 q27 16 q13 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 17 _ 17 rfl rfl) (@Tropic.Step.cost_lb q6 q13) (@Tropic.Step.cmp_z q6 q17 q13 q9 q80)
                                                                              (Tropic.Mag.twoMark q6 q18)))
                                                                            have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 16 q13 17 rfl rfl) q80 q12 _ q81
                                                                              (@Tropic.checked q6 q27 _ 17 rfl rfl)
                                                                            have q84 := fun (q1 : ¬Scale.Mod q4 (Params.fare q2 p (hnatCast e))) => have q47 := (fun (q45 : Tropic.Good q6 false false q23) =>
                                                                              have q46 := (Tropic.Step.prod_left q6 q23 q26 q25 (Tropic.Op.divRow q6 q23 q24) q45 :); (Tropic.Step.cmp_z q6 q15 q25 q9 q1 q46 :) :);
                                                                              have q48 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 17 rfl rfl) _ _ q44 _ _ (Tropic.spot_intro q6 q27 9 q23 17 rfl rfl) (@Eq.refl (NSA.Obj.El
                                                                              (fixed ℝ)) q23) q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q48) _ (@Tropic.Mag.ofUnit q6 q27 q18 _ (@Tropic.Mag.ofMul q6 q27 q23 _
                                                                              (Tropic.spot_intro q6 q27 9 q23 17 rfl rfl) q26 _ (@Tropic.spot_intro q6 q27 10 q26 17 rfl rfl) q25 _ (Tropic.spot_intro q6 q27 6 q25 17 rfl rfl)
                                                                              (Tropic.Op.divRow q6 q23 q24) (@Tropic.Step.cmp_z q6 q15 q25 q9 q1))) :); have q53 := (fun (q50 : Tropic.Good q6 false false q22) =>
                                                                              have q51 := (Tropic.Step.prod_left q6 q22 (HPrime.log p) q23 rfl q50 :); have q52 := (Tropic.Step.prod_left q6 q23 q26 q25 (Tropic.Op.divRow q6 q23 q24) q51 :);
                                                                              (Tropic.Step.cmp_z q6 q15 q25 q9 q1 q52 :) :); have q58 := (Tropic.Step.prod_nz q6 q22 q26 (q22 / q24) (Tropic.Op.divRow q6 q22 q24) q53 q57 :);
                                                                              have q59 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q27 7 q22 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q26 17 rfl rfl) _ _
                                                                              (@Tropic.spot_intro q6 q27 11 _ 17 rfl rfl) (Tropic.Op.divRow q6 q22 q24) q58 :); have q60 := (Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q59) :);
                                                                              have q64 := (fun (q61 : Tropic.Good q6 false false (HPrime.log p)) => have q62 := (Tropic.Step.prod_right q6 q22 (HPrime.log p) q23 rfl q61 :);
                                                                              have q63 := (Tropic.Step.prod_left q6 q23 q26 q25 (Tropic.Op.divRow q6 q23 q24) q62 :); (Tropic.Step.cmp_z q6 q15 q25 q9 q1 q63 :) :);
                                                                              have q65 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q64
                                                                              (@Tropic.Mag.rightMark q6 q18 _ q7 (Tropic.Mag.leftMark _ _ _ _ q19)) :); have q66 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q27 q18 q13 _ _
                                                                              (@Tropic.spot_intro q6 q27 11 _ 17 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) he q58 (@Tropic.Mag.leftMark q6 q18 q13 q11 q21)) _ q65 :);
                                                                              have q67 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q43 _ q49) _ (Tropic.Mag.plus _ _ _ _ q60 _ q66) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                              (Tropic.spot_intro q6 q27 0 q9 17 rfl rfl) _ _ (Tropic.spot_intro q6 q27 6 q25 17 rfl rfl) q1 q12 _ q67 (@Tropic.checked q6 q27 _ 17 rfl rfl) :);
                                                                              have q72 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q68) q71 :); have q83 := (Tropic.Mag.joinOut _ _ _ _
                                                                              (Tropic.Mag.joinOut _ _ _ _ q72 q79) q82 :); (Tropic.Mag.finish _ _ q83 :)
                                                                            exact Classical.byContradiction q84)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                       let q2 := z.toParams
                                                                                                                       let q3 := q2.toSettings
                                                                                                                       let q4 := q3.G
                                                                                                                       let q5 := HB.a (Slot.I t)
                                                                                                                       have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                       let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                                       let q8 := (Slot.a t)⁻¹
                                                                                                                       let q9 := Params.slotCap q2
                                                                                                                       let q10 := Tropic.Step.one q7
                                                                                                                       let q11 := Params.floorWide q2
                                                                                                                       let q12 := Scale.v (Params.d q2)
                                                                                                                       let q13 := q3.bar
                                                                                                                       let q14 := Scale.v q3.h
                                                                                                                       let q15 := Scale.v q4
                                                                                                                       let q16 : (Tropic.Basis q7) := { base := 15, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 (HB.b (Slot.I t)) q5) fun h => q5) (Tropic.fork q7 2 (fun h => HB.b (Slot.I t)) fun h => Tropic.Op.sub q7 q8 q9)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q9) fun h => q8) (Tropic.fork q7 6 (fun h => q10) (Tropic.fork q7 7 (fun h => (Slot.b t)⁻¹) fun h => Tropic.Step.cost q7 q9)))) (Tropic.fork q7 12
                                                                                                                         (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q11) fun h => Tropic.Step.cost q7 q11) (Tropic.fork q7 11 (fun h => q12)
                                                                                                                         fun h => Tropic.Step.cost q7 q12)) (Tropic.fork q7 14 (Tropic.fork q7 13 (fun h => q13) fun h => q14)
                                                                                                                         (Tropic.fork q7 15 (fun h => Tropic.Step.cost q7 q14) (Tropic.fork q7 16 (fun h => q15) fun h =>
                                                                                                                         Tropic.Step.cost q7 q15)))) }
                                                                                                                       have q17 := Tropic.spot_intro q7 q16 0 (Tropic.Op.sub q7 (HB.b (Slot.I t)) q5) 15 rfl rfl
                                                                                                                       have q18 := Tropic.spot_intro q7 q16 2 (HB.b (Slot.I t)) 15 rfl rfl
                                                                                                                       have q19 := Tropic.Lin.radd _ _ _ _ q17 _ _ (Tropic.spot_intro q7 q16 1 q5 15 rfl rfl) _ _ q18 (Tropic.Op.subRow q7 (HB.b
                                                                                                                         (Slot.I t)) q5)
                                                                                                                       have q20 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q19)
                                                                                                                       have q22 := Tropic.spot_intro q7 q16 7 ((Slot.b t)⁻¹) 15 rfl rfl
                                                                                                                       let q23 := Scale.v q3.u
                                                                                                                       have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q13 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                                       let q25 := Scale.v q3.r
                                                                                                                       have q26 := Tropic.Step.cmp_link q7 q25 q13 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                                                                                                       have q28 := Tropic.Step.inv_good q7 (HB.b (Slot.I t)) ((Slot.b t)⁻¹) rfl false false
                                                                                                                       let q32 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7
                                                                                                                         (Tropic.Mag.join q7 q15 q9) q11) q12) q25) q14
                                                                                                                       have q37 := fun (q33 : Tropic.Good q7 false false q5) => have q34 := (Iff.mpr
                                                                                                                         (Tropic.Step.inv_good q7 q5 q8 rfl false false) q33 :); have q35 := (Iff.mp
                                                                                                                         (Tropic.Step.inv_good q7 q5 q8 rfl true true) (Tropic.Step.of_zero q7 q8 true q34) :);
                                                                                                                         (@Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5) (HB.a_pos
                                                                                                                            (Slot.I t)) q35 :)
                                                                                                                       have q38 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q16 1 q5 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl) rfl q37
                                                                                                                       have q41 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q7 q32 _ q25 (@Tropic.Mag.leftMark q7 q32 _ q14
                                                                                                                         (@Tropic.Mag.rootMark q7 q32)))
                                                                                                                       have q42 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                                                                                                       have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 8 _ 15 rfl rfl) q42
                                                                                                                       have q44 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                         (@Params.gaps_slotCap q2)))
                                                                                                                       let q45 := Tropic.Step.two q7
                                                                                                                       have q46 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) _ _
                                                                                                                         (@Tropic.spot_intro q7 q16 8 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q9) (Tropic.Step.cmp_z _ _ _ _ q44)
                                                                                                                         (Tropic.Mag.twoMark q7 q32)
                                                                                                                       have q50 := Tropic.spot_intro q7 q16 3 (Tropic.Op.sub q7 q8 q9) 15 rfl rfl
                                                                                                                       have q51 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q8 q9)) (Tropic.Op.leSub q7 q8 q9) (@And.left _ _
                                                                                                                         (@And.right _ _ ht))
                                                                                                                       have q56 := fun (q54 : Tropic.Good q7 true true q8) => @Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5)
                                                                                                                         (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                         (Tropic.Step.inv_good q7 q5 q8 rfl true true) q54)
                                                                                                                       have q58 := fun (q48 : ¬Tropic.Cmp q7 q45 q8 q9) => have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                         (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) q48 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 15 4))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                                                         (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q50 q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q16 _ q8 _
                                                                                                                         (@Tropic.Lin.radd q7 q16 _ _ (@Tropic.spot_intro q7 q16 3 _ 15 rfl rfl) q9 _
                                                                                                                         (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) q8 _ (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl)
                                                                                                                         (@Tropic.Op.subRow q7 q8 q9))) _ q52 :);
                                                                                                                         (Tropic.Lin.finish q7 q16 true q8 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                                                                                                                            (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                            (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) q53 0
                                                                                                                            (@Tropic.checked q7 q16 _ 15 rfl rfl) q56 :)
                                                                                                                       have q61 := fun (q59 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q5) (¬Tropic.Good q7 true true q5)
                                                                                                                         (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q5) (HB.a_pos (Slot.I t)) (@Iff.mp _ _
                                                                                                                         (Tropic.Step.inv_good q7 q5 q8 rfl true true) (@Tropic.Step.of_zero q7 q8 _ q59))
                                                                                                                       have q62 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 5 q8 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 4 q9 15 rfl rfl) (Classical.byContradiction q58) q61 (Tropic.Mag.twoMark q7 q32)
                                                                                                                       have q65 := @Iff.mp _ (¬Tropic.Cmp q7 q9 q11 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                         (@Params.gaps_slotCap q2)))
                                                                                                                       have q66 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl)
                                                                                                                       have q67 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 10 _ 15 rfl rfl)
                                                                                                                         (@Tropic.Mag.rightMark q7 q32 _ q11 q41)
                                                                                                                       have q68 := @Iff.mp _ (¬Tropic.Cmp q7 q23 q11 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _
                                                                                                                         (@Params.gaps_floorWide q2)))
                                                                                                                       have q69 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 9 q11 15 rfl rfl) _ _
                                                                                                                         (@Tropic.spot_intro q7 q16 10 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q11) (Tropic.Step.cmp_z _ _ _ _ q68)
                                                                                                                         (Tropic.Mag.twoMark q7 q32)
                                                                                                                       have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ (Tropic.Mag.plus _ _ _ _ q67 _ q69)
                                                                                                                       have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 9 q11 15 rfl rfl) q65 q26 _ q70 (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                                                       have q72 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q12 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _
                                                                                                                         (@Params.gaps_floorWide q2)))
                                                                                                                       have q73 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q7 q32 _ q25 (@Tropic.Mag.leftMark q7 q32 _ q14
                                                                                                                         (@Tropic.Mag.rootMark q7 q32)))
                                                                                                                       have q74 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 12 _ 15 rfl rfl) q73
                                                                                                                       have q75 := Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.weak q7 q16 q32 q45 q12 _
                                                                                                                         (Tropic.spot_intro q7 q16 11 q12 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 12 _ 15 rfl rfl)
                                                                                                                         (@Tropic.Step.cost_lb q7 q12) (@Tropic.Step.cmp_z q7 q11 q12 q10 q72) (Tropic.Mag.twoMark q7 q32))
                                                                                                                       have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ q75
                                                                                                                       have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 11 q12 15 rfl rfl) q72 q26 _ q76 (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                                                       have q79 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q16 13 q13 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q24)
                                                                                                                         (@Tropic.Mag.rightMark q7 q32 _ q25 (@Tropic.Mag.leftMark q7 q32 _ q14 (@Tropic.Mag.rootMark q7 q32)))
                                                                                                                       have q80 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 13 q13 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q26 _ q79
                                                                                                                         (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                                                       have q81 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                                       have q82 := @Iff.mp _ (¬Tropic.Cmp q7 q25 q14 q10) (@Iff.refl _) (And.left (And.right q81))
                                                                                                                       have q83 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 15 _ 15 rfl rfl) (@Tropic.Mag.rightMark q7 q32 _ q14
                                                                                                                         (@Tropic.Mag.rootMark q7 q32))
                                                                                                                       have q84 := Tropic.Mag.plus _ _ _ _ q83 _ (@Tropic.Mag.weak q7 q16 q32 q45 q14 _
                                                                                                                         (Tropic.spot_intro q7 q16 14 q14 15 rfl rfl) _ _ (@Tropic.spot_intro q7 q16 15 _ 15 rfl rfl)
                                                                                                                         (@Tropic.Step.cost_lb q7 q14) (@Tropic.Step.cmp_z q7 q25 q14 q10 q82) (Tropic.Mag.twoMark q7 q32))
                                                                                                                       have q85 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ q84
                                                                                                                       have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 14 q14 15 rfl rfl) q82 q26 _ q85 (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                                                       have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                                                                                                       have q89 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q16 17 _ 15 rfl rfl) q88
                                                                                                                       have q90 := @Iff.mp _ (¬Tropic.Cmp q7 q14 q15 q10) (@Iff.refl _) (@And.right _ _ (And.right q81))
                                                                                                                       have q91 := Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 16 q15 15 rfl rfl) _ _
                                                                                                                         (@Tropic.spot_intro q7 q16 17 _ 15 rfl rfl) (Tropic.Step.cost_lb q7 q15) (Tropic.Step.cmp_z _ _ _ _ q90)
                                                                                                                         (Tropic.Mag.twoMark q7 q32)
                                                                                                                       have q92 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q66) _ (Tropic.Mag.plus _ _ _ _ q89 _ q91)
                                                                                                                       have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _
                                                                                                                         (Tropic.spot_intro q7 q16 16 q15 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q81))) q26 _ q92
                                                                                                                         (@Tropic.checked q7 q16 _ 15 rfl rfl)
                                                                                                                       have q98 := fun (q96 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 (HB.b (Slot.I t)) q5)) => Iff.mp
                                                                                                                         (Tropic.Op.ltNot q7 q5 (HB.b (Slot.I t))) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ q5)
                                                                                                                         (@Tropic.Step.sign_cover q7 _ q96))
                                                                                                                       have q99 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 (Classical.byContradiction q98)
                                                                                                                       have q102 := fun (q1 : ¬Scale.Mod q4 (Slot.b t)⁻¹) => have q30 := (fun (q27 : Tropic.Good q7 false false (HB.b
                                                                                                                         (Slot.I t))) => Tropic.Step.cmp_z q7 q15 ((Slot.b t)⁻¹) q10 q1 (Iff.mpr q28 q27) :);
                                                                                                                         have q31 := (Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q18 _ _ q22 rfl q30) :);
                                                                                                                         have q39 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q31) _ (Tropic.Mag.ofUnit _ _ q32 _ q38) :);
                                                                                                                         have q40 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q16 _ _ (@Tropic.Mag.ofOne q7 q16 _
                                                                                                                         (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl))) _ q39 :); have q95 := (fun (q21 : Tropic.Promo q7 true q5 (HB.b
                                                                                                                         (Slot.I t))) => have q47 := (Tropic.Mag.weak _ _ _ q45 _ _ (Tropic.spot_intro q7 q16 1 q5 15 rfl rfl) _ _ q18
                                                                                                                         (Tropic.Step.promo_cmp _ _ _ _ q21) q37 (Tropic.Mag.twoMark q7 q32) :); have q63 := (Tropic.Mag.plus _ _ _ _
                                                                                                                         (Tropic.Mag.plus _ _ _ _ q43 _ q46) _ (Tropic.Mag.plus _ _ _ _ q47 _ q62) :);
                                                                                                                         have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q16 6 q10 15 rfl rfl) _ _ q22 q1 q26 _
                                                                                                                         (Tropic.Mag.plus _ _ _ _ q40 _ q63) (@Tropic.checked q7 q16 _ 15 rfl rfl) :); have q78 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                         (Tropic.Mag.joinOut _ _ _ _ q64 q71) q77 :); have q87 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                                         (Tropic.Mag.joinOut _ _ _ _ q78 q80) q86 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q93) :) :);
                                                                                                                         have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                                                                         (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q18 q95) (Tropic.Pack.spot (Nat.pow 15 0)) q99 :);
                                                                                                                         (Tropic.Lin.finish q7 q16 true q5 true (Tropic.Pack.spot (Nat.pow 15 1)) (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl)
                                                                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                                                            (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus
                                                                                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.spot (Nat.pow 15 0))))
                                                                                                                            (Tropic.Lin.plus _ _ _ _ _ q20 _ q100) 0 (@Tropic.checked q7 q16 _ 15 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7
                                                                                                                         (Tropic.Step.zero q7) q5) (HB.a_pos (Slot.I t))) :)
                                                                                                                       exact Classical.byContradiction q102))]
    unfold amount
    ring]
  exact spread_roll (z.knot_mono b.le ..) (z.free_Y_mass ht hp hm)
    (b.syncL.free_knot ht hp _) (b.syncU.free_knot ht hp _)
    (mul_le_mul_of_nonneg_right (z.mass_mono b.le) (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := z.toParams
                                                        let q3 := q2.toSettings
                                                        let q4 := q3.G
                                                        let q5 := Scale.res q4 (Slot.mu t)
                                                        have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                        let q9 := Scale.v q4
                                                        let q10 := Slot.t t * Slot.ell t
                                                        let q11 := Tropic.Step.one q8
                                                        let q12 := Scale.v q3.u
                                                        let q13 := q3.bar
                                                        have q14 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        let q15 := Scale.v q3.r
                                                        have q16 := Tropic.Step.cmp_link q8 q15 q13 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                        let q18 := Tropic.Step.zero q8
                                                        have q20 := fun (q17 : Tropic.Good q8 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q18 (Slot.t t)) (Slot.t_pos t)
                                                          (Tropic.Step.of_zero q8 (Slot.t t) true q17)
                                                        let q22 := HB.ell (Slot.I t)
                                                        have q24 := fun (q21 : Tropic.Good q8 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q8 true true q22) (Tropic.Op.ltNot q8 q18 q22) (HB.ell_pos (Slot.I t))
                                                          (Tropic.Step.of_zero q8 q22 true q21)
                                                        have q25 := Tropic.Step.prod_nz q8 (Slot.t t) q22 q10 rfl q20 q24
                                                        let q26 := Scale.R.val q5
                                                        let q27 := Slot.mu t - q26
                                                        let q28 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val q4 0) q26
                                                        let q29 := Params.slotCap q2
                                                        let q30 := Tropic.Op.sub q8 (Slot.t t) q29
                                                        let q31 := Params.floorWide q2
                                                        let q32 := Scale.v (Params.d q2)
                                                        let q33 := Scale.v q3.h
                                                        have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q35 : (NSA.Obj.El (fixed ℝ)) := 1 / 2
                                                        let q36 := Tropic.Op.sub q8 q35 (HPrime.log p)
                                                        let q37 : (Tropic.Basis q8) := { base := 23, env := Tropic.fork q8 11 (Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q27) (Tropic.fork q8 1 (fun h => q11) fun h =>
                                                                                           q28)) (Tropic.fork q8 3 (fun h => q26) (Tropic.fork q8 4 (fun h => q30) fun h => q29))) (Tropic.fork q8 8 (Tropic.fork q8 6 (fun h => Slot.t t)
                                                                                           (Tropic.fork q8 7 (fun h => q10) fun h => q22)) (Tropic.fork q8 9 (fun h => Tropic.Step.cost q8 q29) (Tropic.fork q8 10 (fun h => HPrime.log p)
                                                                                           fun h => q31)))) (Tropic.fork q8 17 (Tropic.fork q8 14 (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q31) (Tropic.fork q8 13 (fun h => q32)
                                                          fun h => Tropic.Step.cost q8 q32)) (Tropic.fork q8 15 (fun h => q13) (Tropic.fork q8 16 (fun h => q33) fun h => Tropic.Step.cost q8 q33))) (Tropic.fork q8 20 (Tropic.fork q8 18
                                                          (fun h => q9) (Tropic.fork q8 19 (fun h => Tropic.Step.cost q8 q9) fun h => Tropic.Op.inv q8 2)) (Tropic.fork q8 22 (Tropic.fork q8 21 (fun h => q35) fun h => q36) (Tropic.fork q8 23
                                                          (fun h => Tropic.Op.sub q8 q11 q22) fun h => q18)))) }
                                                        have q38 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q8 q37 6 (Slot.t t) 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 8 q22 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 7 q10 23 rfl rfl)
                                                          (@Eq.refl (Hy ℝ) q10) q25
                                                        let q39 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q29) q31) q32) q15) q33) q12
                                                        have q40 := Tropic.Mag.leftMark q8 q39 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q29) q31) q32) q15) q33) q12
                                                          (Tropic.Mag.rootMark q8 q39)
                                                        have q41 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
                                                        have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                                        have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q37 9 _ 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q42)
                                                        have q44 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q29 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                        have q45 := Tropic.spot_intro q8 q37 9 (Tropic.Step.cost q8 q29) 23 rfl rfl
                                                        let q46 := Tropic.Step.two q8
                                                        have q47 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q8 q37 5 q29 23 rfl rfl) _ _ q45 (Tropic.Step.cost_lb q8 q29) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q8 q39)
                                                        have q48 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q38) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47)
                                                        have q49 := Tropic.spot_intro q8 q37 10 (HPrime.log p) 23 rfl rfl
                                                        have q51 := Tropic.spot_intro q8 q37 20 (Tropic.Op.inv q8 2) 23 rfl rfl
                                                        have q52 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
                                                        have q53 := Tropic.Lin.rscale _ _ _ _ q51 _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ q52
                                                        have q54 := Tropic.Op.scaleMul _ _ _ q35 _ _ (Tropic.Op.divRow q8 q11 2) (Tropic.Op.oneRow q8)
                                                        have q55 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q37 21 q35 23 rfl rfl) _ _ q51 _ _ q54
                                                        have q56 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzTimes _ _ _ q55 2)
                                                        have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q8 q37 _ (@Tropic.Lin.radd q8 q37 q36 _ (@Tropic.spot_intro q8 q37 22 q36 23 rfl rfl) _ _ q49 q35 _
                                                          (Tropic.spot_intro q8 q37 21 q35 23 rfl rfl) (@Tropic.Op.subRow q8 q35 _)) 2) _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 _ _
                                                          (@Tropic.spot_intro q8 q37 23 _ 23 rfl rfl) q22 _ (Tropic.spot_intro q8 q37 8 q22 23 rfl rfl) q11 _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) (@Tropic.Op.subRow q8 q11 q22)))
                                                        have q58 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q57)
                                                        have q60 := @Iff.mp _ (Tropic.Good q8 true true q36) (Tropic.Op.leSub q8 q35 (HPrime.log p)) (And.left (HPrime.log_bounds p))
                                                        have q61 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q8 q37 22 q36 23 rfl rfl) q60
                                                        have q62 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q61 2
                                                        have q65 := fun (q63 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q11 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q8 q22 q11) (Slot.ell_lt t) (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub q8 q11 q22) (@Tropic.Step.sign_cover q8 _ q63))
                                                        have q66 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q8 q37 23 _ 23 rfl rfl) (Classical.byContradiction q65)
                                                        have q67 := Tropic.Lin.plus _ _ _ _ _ q62 (Tropic.Pack.spot (Nat.pow 23 23)) q66
                                                        have q70 := fun (q50 : ¬Tropic.Promo q8 true q22 (HPrime.log p)) => have q59 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))
                                                          (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q49 q50) 2 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q58 _ q59) _ q67 :);
                                                          (Tropic.Lin.finish q8 q37 true q22 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q8 q37 8 q22 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 1)))
                                                             (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 20)) 1))) 2))
                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 21)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 1))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 22))) 2) (Tropic.Pack.spot (Nat.pow 23 23)))) q68 0 (@Tropic.checked q8 q37 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q18 q22) (HB.ell_pos
                                                          (Slot.I t))) :)
                                                        have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
                                                        have q72 := Tropic.Mag.weak _ _ _ _ _ _ q49 _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) (Tropic.Step.cmp_link _ q46 _ _ q71 q24)
                                                          (@Tropic.Mag.rightMark q8 q39 _ q12 (Tropic.Mag.rootMark q8 q39))
                                                        have q73 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q8 q37 8 q22 23 rfl rfl) _ _ q49 q71 q24 (Tropic.Mag.twoMark q8 q39)
                                                        have q76 := @Iff.mp _ (Tropic.Good q8 true true q30) (Tropic.Op.leSub q8 (Slot.t t) q29) (@And.right _ _ (@And.right _ _ ht))
                                                        have q77 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (Tropic.spot_intro q8 q37 4 q30 23 rfl rfl) q76
                                                        have q81 := fun (q74 : ¬Tropic.Cmp q8 q46 (Slot.t t) q29) => have q75 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q37 5 q29 23 rfl rfl) q74 :);
                                                          have q78 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q77 :);
                                                          have q79 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q37 _ _ _ (@Tropic.Lin.radd q8 q37 q30 _ (@Tropic.spot_intro q8 q37 4 q30 23 rfl rfl) q29 _
                                                          (Tropic.spot_intro q8 q37 5 q29 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 6 (Slot.t t) 23 rfl rfl) (@Tropic.Op.subRow q8 _ q29))) _ q78 :);
                                                          (Tropic.Lin.finish q8 q37 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q8 q37 6 (Slot.t t) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) q79 0 (@Tropic.checked q8 q37 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q18
                                                          (Slot.t t)) (Slot.t_pos t)) :)
                                                        have q82 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 6 (Slot.t t) 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 5 q29 23 rfl rfl) (Classical.byContradiction q81) q20
                                                          (Tropic.Mag.twoMark q8 q39)
                                                        have q83 := Tropic.Mag.plus _ _ _ _ q72 _ (Tropic.Mag.plus _ _ _ _ q73 _ q82)
                                                        have q85 := @Iff.mp _ (¬Tropic.Cmp q8 q29 q31 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                                                        have q86 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl)
                                                        have q87 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q37 12 _ 23 rfl rfl) (@Tropic.Mag.rightMark q8 q39 _ q31 (Tropic.Mag.leftMark _ _ _ _ q41))
                                                        have q88 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q31 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                        have q89 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q8 q37 11 q31 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 12 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q31)
                                                          (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q8 q39)
                                                        have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q86) _ (Tropic.Mag.plus _ _ _ _ q87 _ q89)
                                                        have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 11 q31 23 rfl rfl) q85 q16 _ q90
                                                          (@Tropic.checked q8 q37 _ 23 rfl rfl)
                                                        have q92 := @Iff.mp _ (¬Tropic.Cmp q8 q31 q32 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                                                        have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q86) _ (@Tropic.Mag.plus q8 q37 q39 _ (@Tropic.Mag.marked q8 q37 q39 q32 _ (@Tropic.spot_intro q8 q37 14 _ 23 rfl rfl)
                                                          (@Tropic.Mag.rightMark q8 q39 _ q32 q41)) _ (@Tropic.Mag.weak q8 q37 q39 q46 q32 _ (Tropic.spot_intro q8 q37 13 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 14 _ 23 rfl rfl)
                                                          (@Tropic.Step.cost_lb q8 q32) (@Tropic.Step.cmp_z q8 q31 q32 q11 q92) (Tropic.Mag.twoMark q8 q39)))
                                                        have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 13 q32 23 rfl rfl) q92 q16 _ q93
                                                          (@Tropic.checked q8 q37 _ 23 rfl rfl)
                                                        have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 15 q13 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                          (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q8 q39 _ q15 (Tropic.Mag.leftMark _ _ _ _ q40))
                                                        have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 15 q13 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (@Params.gaps_d q2))) q16 _ q96 (@Tropic.checked q8 q37 _ 23 rfl rfl)
                                                        have q98 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        have q99 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q33 q11) (@Iff.refl _) (And.left (And.right q98))
                                                        have q100 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q86) _ (@Tropic.Mag.plus q8 q37 q39 _ (@Tropic.Mag.marked q8 q37 q39 q33 _ (@Tropic.spot_intro q8 q37 17 _ 23 rfl rfl)
                                                          (@Tropic.Mag.rightMark q8 q39 _ q33 q40)) _ (@Tropic.Mag.weak q8 q37 q39 q46 q33 _ (Tropic.spot_intro q8 q37 16 q33 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 17 _ 23 rfl rfl)
                                                          (@Tropic.Step.cost_lb q8 q33) (@Tropic.Step.cmp_z q8 q15 q33 q11 q99) (Tropic.Mag.twoMark q8 q39)))
                                                        have q101 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 16 q33 23 rfl rfl) q99 q16 _ q100
                                                          (@Tropic.checked q8 q37 _ 23 rfl rfl)
                                                        have q103 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q37 19 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q42)
                                                        have q104 := @Iff.mp _ (¬Tropic.Cmp q8 q33 q9 q11) (@Iff.refl _) (@And.right _ _ (And.right q98))
                                                        have q105 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q8 q37 18 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q8 q37 19 _ 23 rfl rfl) (Tropic.Step.cost_lb q8 q9)
                                                          (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q8 q39)
                                                        have q106 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q86) _ (Tropic.Mag.plus _ _ _ _ q103 _ q105)
                                                        have q107 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 18 q9 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                          (And.right q98))) q16 _ q106 (@Tropic.checked q8 q37 _ 23 rfl rfl)
                                                        have q109 := fun (q6 : ¬Tropic.Cmp q8 q9 q10 q11) => have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 1 q11 23 rfl rfl) _ _
                                                          (@Tropic.spot_intro q8 _ 7 q10 23 rfl rfl) q6 q16 _ (Tropic.Mag.plus _ _ _ _ q48 _ q83) (@Tropic.checked q8 q37 _ 23 rfl rfl) :); have q95 := (Tropic.Mag.joinOut _ _ _ _
                                                          (Tropic.Mag.joinOut _ _ _ _ q84 q91) q94 :); have q102 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q97) q101 :); have q108 := (Tropic.Mag.joinOut _ _ _ _
                                                          (Tropic.Mag.joinOut _ _ _ _ q102 q107) (@Tropic.Mag.forceOut q8 q37 q39 q12 q11 _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) q29 _
                                                          (Tropic.spot_intro q8 q37 5 q29 23 rfl rfl) q44 q16 _ (@Tropic.Mag.plus q8 q37 q39 _ (Tropic.Mag.ofUnit _ _ q39 _ q86) _ (Tropic.Mag.plus _ _ _ _ q43 _ q47))
                                                          (@Tropic.checked q8 q37 _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q108 :)
                                                        have q110 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Slot.mu t)) (Classical.byContradiction q109)
                                                        have q111 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q11 q27) (@Iff.refl _) q110
                                                        have q115 := fun (q113 : ¬Tropic.Good q8 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q8 true true (Slot.t t)) (Tropic.Op.ltNot q8 q18 (Slot.t t)) (Slot.t_pos t)
                                                          (Tropic.Step.sign_cover _ _ q113)
                                                        have q118 := fun (q116 : ¬Tropic.Good q8 true false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q8 true true q22) (Tropic.Op.ltNot q8 q18 q22) (HB.ell_pos (Slot.I t))
                                                          (Tropic.Step.sign_cover _ _ q116)
                                                        have q119 := Tropic.Step.prod_sign q8 (Slot.t t) q22 q10 rfl false false (Classical.byContradiction q115) (Classical.byContradiction q118)
                                                        have q120 := Tropic.Lin.ofGood _ _ _ q26 false _ _ (Tropic.spot_intro q8 q37 7 q10 23 rfl rfl) q119
                                                        have q143 := Tropic.Lin.ofZero _ _ true q28 _ (@Tropic.Lin.rzNeg q8 q37 _ (@Tropic.Lin.radd q8 q37 q28 _ (Tropic.spot_intro q8 q37 2 q28 23 rfl rfl) q26 _
                                                          (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) q18 _ (@Tropic.spot_intro q8 q37 24 q18 23 rfl rfl) (@Tropic.Op.subRow q8 q18 q26)))
                                                        have q144 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q18)
                                                        have q145 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q8 q37 24 q18 23 rfl rfl) q144
                                                        have q149 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q18)
                                                        have q150 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q8 q37 24 q18 23 rfl rfl) q149
                                                        have q162 := Tropic.checked q8 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) 23 rfl rfl
                                                        have q164 := fun (q1 : ¬0 ≤ q5) => have q125 := (fun (q124 : Tropic.Good q8 true false q26) => q1 (@Iff.mpr _ _ (@RTrop.le q4 _ q5) q124) :); have q127 := (fun
                                                          (q112 : ¬Tropic.Promo q8 true q26 q27) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q37 0 q27 23 rfl rfl) q112 :); have q122 := (Tropic.Lin.plus _ _ _ _
                                                          (Tropic.Pack.spot (Nat.pow 23 7)) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q37 _ q26 _
                                                          (@Tropic.Lin.radd q8 q37 q27 _ (@Tropic.spot_intro q8 q37 0 q27 23 rfl rfl) q26 _ (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) q10 _ (Tropic.spot_intro q8 q37 7 q10 23 rfl rfl)
                                                          (@Tropic.Op.subRow q8 q10 q26))) _ q122 :); (Tropic.Lin.finish q8 q37 true q26 false (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) q123 0 (@Tropic.checked q8 q37 _ 23 rfl rfl) q125 :) :);
                                                          have q128 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127) :); have q131 := (fun (q129 : Tropic.Good q8 false false q26) => have q130 := (@Iff.mpr _
                                                          (Tropic.Good q8 true false q26) (@RTrop.le q4 0 q5) (Tropic.Step.of_zero q8 q26 false q129) :); (q1 q130 :) :); have q136 := (fun (q133 : @Eq (NSA.Obj.El (fixed ℝ))
                                                          (@Scale.R.val q4 0) q26) => have q134 := (Tropic.Step.of_zero q8 q26 false (@Iff.mp _ _ (@Tropic.Op.eqZero q8 q26) q133) :); have q135 := (@Iff.mpr _ (Tropic.Good q8 true false q26)
                                                          (@RTrop.le q4 0 q5) q134 :); (q1 q135 :) :); have q137 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 0 q5) (Iff.mpr (@Iff.refl _) q136) :); have q139 := (fun
                                                          (q132 : ¬Tropic.Cmp q8 q9 q11 q28) => @Iff.mp _ (¬¬Grow q9 1 q28) (@Iff.refl _) q137 (@Iff.mpr _ _ (@Iff.refl _) q132) :); have q140 := (Tropic.Mag.weak _ _ _ _ _ _
                                                          (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 2 q28 23 rfl rfl) (Classical.byContradiction q139) q16 (Tropic.Mag.rootMark q8 q9) :);
                                                          have q141 := (Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 0 q27 23 rfl rfl) q128 q131 (Tropic.Mag.twoMark q8 q9) :);
                                                          have q155 := (fun (q148 : ¬Tropic.Promo q8 true q26 q28) => have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q37 2 q28 23 rfl rfl) q148 :);
                                                          have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 24)) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ _
                                                          (@Tropic.Lin.ofZero q8 q37 _ q26 _ (@Tropic.Lin.radd q8 q37 q28 _ (Tropic.spot_intro q8 q37 2 q28 23 rfl rfl) q26 _ (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) q18 _
                                                          (Tropic.spot_intro q8 q37 24 q18 23 rfl rfl) (@Tropic.Op.subRow q8 q18 q26))) _ q152 :); (Tropic.Lin.finish q8 q37 true q26 false (Tropic.Pack.spot (Nat.pow 23 3))
                                                          (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3)))
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) q153 0
                                                          (@Tropic.checked q8 q37 _ 23 rfl rfl) q125 :) :); have q156 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q155) :); have q158 := (fun
                                                          (q142 : ¬Tropic.Cmp q8 q46 q28 q26) => have q146 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl) q142 :);
                                                          have q147 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q145 (Tropic.Pack.spot (Nat.pow 23 3)) q146 :); (Tropic.Lin.finish q8 q37 true q28 true
                                                          (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q8 q37 2 q28 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))
                                                          (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q147) 0 (@Tropic.checked q8 q37 _ 23 rfl rfl) q156 :) :); have q159 := (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q139) q16 :); have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q37 2 q28 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 3 q26 23 rfl rfl)
                                                          (Classical.byContradiction q158) q159 (Tropic.Mag.twoMark q8 q9) :); have q161 := (Tropic.Mag.plus _ _ _ _ q140 _ (Tropic.Mag.plus _ _ _ _ q141 _ q160) :);
                                                          have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q37 0 q27 23 rfl rfl) _ _ (Tropic.spot_intro q8 q37 1 q11 23 rfl rfl) q111
                                                          (Tropic.Step.cmp_link _ q46 _ _ q128 q131) _ q161 q162 :); (Tropic.Mag.finish _ _ q163 :)
                                                        exact Classical.byContradiction q164)))
    (by unfold Params.B; (set_option backward.isDefEq.respectTransparency false in
                          let q2 := z.toParams
                          let q3 := q2.toSettings
                          let q4 := q3.G
                          let q5 := (Slot.b t)⁻¹
                          let q6 := Params.fare q2 p (hnatCast e) * q5
                          let q7 := Scale.res q4 q6
                          let q8 := q3.bar
                          let q9 := Scale.res q4 q8
                          have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                          let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
                          let q13 := Scale.v q4
                          let q14 := Tropic.Step.one q12
                          let q15 := Scale.v q3.u
                          have q16 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q8 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q3))
                          let q17 := Scale.v q3.r
                          have q18 := Tropic.Step.cmp_link q12 q17 q8 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q16)
                          let q19 := Scale.R.val q9
                          let q20 := q8 - q19
                          let q21 := Scale.v q3.h
                          let q22 := Tropic.Step.cost q12 q21
                          let q23 := Scale.R.val q7
                          let q24 := HB.b (Slot.I s)
                          let q25 := Params.slotCap q2
                          let q26 := Tropic.Op.sub q12 q24 q25
                          let q27 := HB.a (Slot.I s)
                          let q28 := Tropic.Op.sub q12 q24 q27
                          have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q30 := 2 * Slot.a s
                          let q31 := Tropic.Op.sub q12 q24 q30
                          let q32 := (Slot.a s)⁻¹
                          let q33 : (Hy ℝ) := hintCast (hnatCast e)
                          let q34 : (Hy ℝ) := hnatCast q3.n
                          let q35 := Tropic.Op.inv q12 q34
                          let q36 := q33 * HPrime.log p
                          let q37 := q36 / q34
                          let q38 := HB.b (Slot.I t)
                          let q39 := Params.floorWide q2
                          let q40 := Scale.v (Params.d q2)
                          let q41 := Tropic.Op.sub q12 q38 q24
                          let q42 := Tropic.Op.sub q12 q27 (HB.a (Slot.I t))
                          let q43 := Tropic.Op.sub q12 q38 (HB.a (Slot.I t))
                          let q44 := Tropic.Op.sub q12 q32 q25
                          let q45 := q6 - q23
                          let q46 : (Tropic.Basis q12) := { base := 39, env := Tropic.fork q12 18 (Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q20) fun h => q14) (Tropic.fork q12 2 (fun h => q8)
                                                              fun h => q21)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q22) fun h => q13) (Tropic.fork q12 6 (fun h => Tropic.Step.cost q12 q13) (Tropic.fork q12 7 (fun h =>
                                                              Tropic.Op.sub q12 q23 q19) fun h => q19)))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q23) fun h => q6) (Tropic.fork q12 11 (fun h => q26)
                                                              (Tropic.fork q12 12 (fun h => q25) fun h => q24))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h => q28) fun h => q27) (Tropic.fork q12 16 (fun h => q30) (Tropic.fork q12 17
                                                              (fun h => q31) fun h => q32))))) (Tropic.fork q12 27 (Tropic.fork q12 22 (Tropic.fork q12 20 (Tropic.fork q12 19 (fun h => q33) fun h => q35) (Tropic.fork q12 21 (fun h =>
                            q33 / q34) fun h => HPrime.log p)) (Tropic.fork q12 24 (Tropic.fork q12 23 (fun h => q36) fun h => q37) (Tropic.fork q12 25 (fun h => q38) (Tropic.fork q12 26 (fun h => q5) fun h => Tropic.Step.cost q12 q25))))
                            (Tropic.fork q12 32 (Tropic.fork q12 29 (Tropic.fork q12 28 (fun h => q39) fun h => Tropic.Step.cost q12 q39) (Tropic.fork q12 30 (fun h => q40) (Tropic.fork q12 31 (fun h => Tropic.Step.cost q12 q40) fun h =>
                            q41))) (Tropic.fork q12 34 (Tropic.fork q12 33 (fun h => q42) fun h => HB.a (Slot.I t)) (Tropic.fork q12 35 (fun h => q43) (Tropic.fork q12 36 (fun h => q44) fun h => q45))))) }
                          let q47 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q17 q21) q13
                          have q48 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q47)
                          have q49 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q12 q46 4 q22 39 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q48)
                          have q50 := @Iff.mp _ (¬Tropic.Cmp q12 q17 q21 q14) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
                          let q51 := Tropic.Step.two q12
                          have q52 := Tropic.Mag.weak q12 q46 q47 q51 q21 (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.spot_intro q12 q46 3 q21 39 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.spot_intro q12 q46 4 q22 39 rfl rfl)
                            (Tropic.Step.cost_lb q12 q21) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.twoMark q12 q47)
                          have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 1 q14 39 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q49 _ q52)
                          have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 _ 1 q14 39 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 3 _ 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q18 _ q53
                            (@Tropic.checked q12 q46 _ 39 rfl rfl)
                          have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl)
                          have q56 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q46 6 _ 39 rfl rfl) (@Tropic.Mag.rightMark q12 q47 _ q13 (Tropic.Mag.rootMark q12 q47))
                          have q57 := @Iff.mp _ (¬Tropic.Cmp q12 q21 q13 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
                          have q58 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q12 q46 5 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 6 _ 39 rfl rfl) (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q57)
                            (Tropic.Mag.twoMark q12 q47)
                          have q59 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q47 _ q55) _ (Tropic.Mag.plus _ _ _ _ q56 _ q58)
                          have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 5 q13 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))) q18 _ q59
                            (@Tropic.checked q12 q46 _ 39 rfl rfl)
                          have q61 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q16)
                            (Tropic.Mag.leftMark _ _ _ _ q48)
                          have q64 := fun (q10 : ¬Tropic.Cmp q12 q13 q8 q14) => have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) q10 q18 _ q61
                            (@Tropic.checked q12 q46 _ 39 rfl rfl) :); have q63 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q60) q62 :); (Tropic.Mag.finish _ _ q63 :)
                          have q65 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 q8) (Classical.byContradiction q64)
                          have q66 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q20) (@Iff.refl _) q65
                          have q68 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q46 0 q20 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 8 q19 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (Tropic.Op.subRow q12 q8 q19)
                          have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 _ _ (@Tropic.spot_intro q12 q46 7 _ 39 rfl rfl) q19 _ (@Tropic.spot_intro q12 q46 8 q19 39 rfl rfl) q23 _
                            (@Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) (@Tropic.Op.subRow q12 q23 q19))) _ q68
                          let q77 := Tropic.Step.zero q12
                          have q81 := fun (q76 : Tropic.Good q12 false false q27) => have q78 := (Iff.mpr (Tropic.Step.inv_good q12 q27 q32 rfl false false) q76 :); have q79 := (Iff.mp (Tropic.Step.inv_good q12 q27 q32 rfl true true)
                            (Tropic.Step.of_zero q12 q32 true q78) :); (@Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 q77 q27) (HB.a_pos (Slot.I s)) q79 :)
                          have q82 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 18 q32 39 rfl rfl) rfl q81
                          let q83 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q40 q25) q39) q15
                          have q90 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q3.sharp) q34 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                          have q92 := fun (q89 : Tropic.Good q12 false false q35) => have q91 := (Iff.mp (Tropic.Step.inv_good q12 q34 q35 rfl false false) q89 :); (Tropic.Step.cmp_z _ _ _ _ q90 q91 :)
                          have q98 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q83 _ q39 (@Tropic.Mag.leftMark q12 q83 _ q15 (@Tropic.Mag.rootMark q12 q83)))
                          have q100 := Tropic.spot_intro q12 q46 22 (HPrime.log p) 39 rfl rfl
                          have q120 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q83 _ q39 (@Tropic.Mag.leftMark q12 q83 _ q15 (@Tropic.Mag.rootMark q12 q83)))
                          have q121 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q46 27 _ 39 rfl rfl) q120
                          have q123 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q25 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                          have q124 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 27 _ 39 rfl rfl) (Tropic.Step.cost_lb q12 q25) (Tropic.Step.cmp_z _ _ _ _ q123)
                            (Tropic.Mag.twoMark q12 q83)
                          have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q46 36 q44 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 18 q32 39 rfl rfl) (Tropic.Op.subRow q12 q32 q25)
                          have q135 := Tropic.Lin.rzPlus _ _ _ q134 _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q41 _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) q24 _ (@Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) q38 _
                            (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) (@Tropic.Op.subRow q12 q38 q24)))
                          have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q26 _ (@Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q24 _
                            (@Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) (@Tropic.Op.subRow q12 q24 q25))) _ q135
                          have q138 := Tropic.Mag.ofUnit _ _ q83 _ (Tropic.Mag.negUnit _ _ _ q55)
                          have q139 := Tropic.Mag.plus _ _ _ _ q138 _ (Tropic.Mag.ofUnit _ _ q83 _ q82)
                          have q145 := fun (q143 : Tropic.Good q12 false false q32) => @Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 q77 q27) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                            (Tropic.Step.inv_good q12 q27 q32 rfl true true) (@Tropic.Step.of_zero q12 q32 _ q143))
                          have q148 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q28 _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) q27 _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) q24 _
                            (@Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) (@Tropic.Op.subRow q12 q24 q27))) 2
                          have q149 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q41 _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) q24 _ (@Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) q38 _
                            (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) (@Tropic.Op.subRow q12 q38 q24))) _ q148
                          have q150 := Tropic.Op.scaleMul q12 2 q27 q30 1 2 rfl (Tropic.Op.castRow q12 2)
                          have q151 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q46 16 q30 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) _ _ q150
                          have q152 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 16 q30 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) (Tropic.Op.subRow q12 q24 q30)
                          have q153 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q151) _ q152
                          have q154 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q149 _ q153)
                          have q159 := fun (q156 : Tropic.Good q12 false false q28) => have q157 := (@Iff.mpr _ (Tropic.Good q12 true true q28) (Tropic.Op.leSub q12 q24 q27) (Tropic.Step.of_zero _ _ true q156) :);
                            (Iff.mp (Tropic.Op.ltNot q12 q27 q24) (HB.lt (Slot.I s)) q157 :)
                          have q162 := Tropic.Lin.ofZero _ _ true q27 _ (@Tropic.Lin.rzPlus q12 q46 _ (@Tropic.Lin.radd q12 q46 q28 _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) q27 _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) q24 _
                            (Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) (@Tropic.Op.subRow q12 q24 q27)) _ (@Tropic.Lin.rzPlus q12 q46 _ q151 _ (@Tropic.Lin.rzNeg q12 q46 _ q152)))
                          have q165 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) (Tropic.Op.subRow q12 q38 q24)
                          have q166 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q12 q46 _ (@Tropic.Lin.radd q12 q46 q42 _ (@Tropic.spot_intro q12 q46 33 q42 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 34 _ 39 rfl rfl) q27 _
                            (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) (@Tropic.Op.subRow q12 q27 _)) 2) _ q165
                          have q167 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q43 _ (@Tropic.spot_intro q12 q46 35 q43 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 34 _ 39 rfl rfl) q38 _
                            (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) (@Tropic.Op.subRow q12 q38 _))) 2
                          have q168 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q151) _ (Tropic.Lin.rzPlus _ _ _ q152 _ q167)
                          have q169 := Tropic.Lin.ofZero _ _ true q41 _ (Tropic.Lin.rzPlus _ _ _ q166 _ q168)
                          have q170 := @Iff.mp _ (Tropic.Good q12 true true q42) (Tropic.Op.leSub q12 q27 (HB.a (Slot.I t))) (And.left i)
                          have q171 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q46 33 q42 39 rfl rfl) q170
                          have q172 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))) q171 2
                          have q175 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q46 _ (@Tropic.Lin.radd q12 q46 q26 _ (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q24 _
                            (Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) (@Tropic.Op.subRow q12 q24 q25)) _ q148) _ q153
                          have q180 := fun (q178 : ¬Tropic.Good q12 true false q28) => Iff.mp (Tropic.Op.ltNot q12 q27 q24) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q12 q24 q27) (@Tropic.Step.sign_cover q12 q28 q178))
                          have q181 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) (Classical.byContradiction q180)
                          have q182 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 14)) q181 2
                          have q183 := @Iff.mp _ (Tropic.Good q12 true true q31) (Tropic.Op.leSub q12 q24 q30) (Params.b_le s)
                          have q184 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q183
                          have q185 := Tropic.Lin.plus _ _ _ _ _ q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q184
                          have q199 := @Iff.mp _ (¬Tropic.Cmp q12 q25 q39 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap q2)))
                          have q200 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q46 29 _ 39 rfl rfl) (@Tropic.Mag.rightMark q12 q83 _ q39 (@Tropic.Mag.leftMark q12 q83 _ q15 (@Tropic.Mag.rootMark q12 q83)))
                          have q201 := @Iff.mp _ (¬Tropic.Cmp q12 q15 q39 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                          have q202 := Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q12 q46 28 q39 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 29 _ 39 rfl rfl) (Tropic.Step.cost_lb q12 q39) (Tropic.Step.cmp_z _ _ _ _ q201)
                            (Tropic.Mag.twoMark q12 q83)
                          have q203 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (Tropic.Mag.plus _ _ _ _ q200 _ q202)
                          have q204 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 28 q39 39 rfl rfl) q199 q18 _ q203 (@Tropic.checked q12 q46 _ 39 rfl rfl)
                          have q205 := @Iff.mp _ (¬Tropic.Cmp q12 q39 q40 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide q2)))
                          have q206 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (@Tropic.Mag.plus q12 q46 q83 _ (@Tropic.Mag.marked q12 q46 q83 q40 _ (@Tropic.spot_intro q12 q46 31 _ 39 rfl rfl) q98) _
                            (@Tropic.Mag.weak q12 q46 q83 q51 q40 _ (Tropic.spot_intro q12 q46 30 q40 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 31 _ 39 rfl rfl) (@Tropic.Step.cost_lb q12 q40) (@Tropic.Step.cmp_z q12 q39 q40 q14 q205)
                            (Tropic.Mag.twoMark q12 q83)))
                          have q207 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 30 q40 39 rfl rfl) q205 q18 _ q206 (@Tropic.checked q12 q46 _ 39 rfl rfl)
                          have q214 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) (Classical.byContradiction q180)
                          have q215 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 14)) q214 2
                          have q234 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q183
                          have q237 := fun (q235 : ¬Tropic.Good q12 true false q43) => Iff.mp (Tropic.Op.ltNot q12 (HB.a (Slot.I t)) q38) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q38 _) (@Tropic.Step.sign_cover q12 q43 q235))
                          have q238 := Tropic.Lin.ofGood _ _ _ q41 _ _ _ (Tropic.spot_intro q12 q46 35 q43 39 rfl rfl) (Classical.byContradiction q237)
                          have q239 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 35)) q238 2
                          have q240 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q234 _ q239
                          have q264 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q183
                          have q268 := fun (q266 : Tropic.Good q12 true true q28) => Iff.mp (Tropic.Op.ltNot q12 q27 q24) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (Tropic.Op.leSub q12 q24 q27) q266)
                          have q280 := Tropic.checked q12 q46 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 39 33)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot
                            (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1) (Tropic.Pack.swap
                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 35)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 35)) 2)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 32)) 1))) 39 rfl rfl
                          have q295 := @Iff.mp _ (Tropic.Good q12 true true q44) (Tropic.Op.leSub q12 q32 q25) (@And.left _ _ (@And.right _ _ hs))
                          have q296 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q12 q46 36 q44 39 rfl rfl) q295
                          have q301 := Tropic.Lin.rzPlus _ _ _ q165 _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q43 _ (Tropic.spot_intro q12 q46 35 q43 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 34 _ 39 rfl rfl) q38 _
                            (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) (@Tropic.Op.subRow q12 q38 _)))
                          have q302 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q46 _ (@Tropic.Lin.radd q12 q46 q26 _ (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q24 _
                            (Tropic.spot_intro q12 q46 13 q24 39 rfl rfl) (@Tropic.Op.subRow q12 q24 q25)) _ (@Tropic.Lin.radd q12 q46 q42 _ (Tropic.spot_intro q12 q46 33 q42 39 rfl rfl) _ _
                            (@Tropic.spot_intro q12 q46 34 _ 39 rfl rfl) q27 _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) (@Tropic.Op.subRow q12 q27 _))) _ q301
                          have q304 := @Iff.mp _ (Tropic.Good q12 true true q26) (Tropic.Op.leSub q12 q24 q25) (@And.left _ _ hs)
                          have q305 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) q304
                          have q308 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q46 33 q42 39 rfl rfl) q170
                          have q309 := @Iff.mp _ (Tropic.Good q12 true true q41) (Tropic.Op.leSub q12 q38 q24) (And.left (And.right i))
                          have q310 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) q309
                          have q311 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q12 q46 35 q43 39 rfl rfl) (Classical.byContradiction q237)
                          have q312 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))) q310 (Tropic.Pack.spot (Nat.pow 39 35)) q311
                          have q313 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))) q308 _ q312
                          have q315 := fun (q300 : ¬Tropic.Cmp q12 q51 q27 q25) => have q303 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q300 :); have q306 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q303 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))) q305 :); have q307 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q27 _ q302) _ q306 :);
                            (Tropic.Lin.finish q12 q46 true q27 true (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 39 33)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32))
                               (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 35)) (Tropic.Pack.spot
                               (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))))
                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 32))) (Tropic.Pack.spot (Nat.pow 39 35)))))
                               (Tropic.Lin.plus _ _ _ _ _ q307 _ q313) 0 (@Tropic.checked q12 q46 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q77 q27) (HB.a_pos (Slot.I s))) :)
                          have q316 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) (Classical.byContradiction q315) q81 (Tropic.Mag.twoMark q12 q83)
                          have q329 := fun (q327 : Tropic.Good q12 true true q32) => @Iff.mp (0 < q27) (¬Tropic.Good q12 true true q27) (Tropic.Op.ltNot q12 q77 q27) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                            (Tropic.Step.inv_good q12 q27 q32 rfl true true) q327)
                          have q349 := fun (q75 : Tropic.Cmp q12 q51 q8 q6) => have q88 := (fun (q84 : Tropic.Good q12 false false q33) => have q85 := (Tropic.Step.prod_left q12 q33 (HPrime.log p) q36 rfl q84 :);
                            have q86 := (Tropic.Step.prod_left q12 q36 q35 q37 (Tropic.Op.divRow q12 q36 q34) q85 :); (Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.prod_left q12 q37 q5 q6 rfl q86) :) :);
                            have q93 := (Tropic.Step.prod_nz q12 q33 q35 (q33 / q34) (Tropic.Op.divRow q12 q33 q34) q88 q92 :); have q94 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q46 19 q33 39 rfl rfl) _ _
                            (Tropic.spot_intro q12 q46 20 q35 39 rfl rfl) _ _ (@Tropic.spot_intro q12 q46 21 _ 39 rfl rfl) (Tropic.Op.divRow q12 q33 q34) q93 :); have q95 := (Tropic.Mag.ofUnit _ _ q83 _ (Tropic.Mag.negUnit _ _ _ q94) :);
                            have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q83 _ q82) _ q95 :); have q97 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q46 _ _ (@Tropic.Mag.negUnit q12 q46 _ q55)) _ q96 :);
                            have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q46 21 _ 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) he q93 q98 :); have q104 := (fun (q101 : Tropic.Good q12 false false q36) =>
                            have q102 := (Tropic.Step.prod_left q12 q36 q35 q37 (Tropic.Op.divRow q12 q36 q34) q101 :); (Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.prod_left q12 q37 q5 q6 rfl q102) :) :);
                            have q105 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q46 19 q33 39 rfl rfl) _ _ q100 _ _ (Tropic.spot_intro q12 q46 23 q36 39 rfl rfl) rfl q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ q99 _
                            (Tropic.Mag.ofUnit _ _ q83 _ q105) :); have q109 := (fun (q107 : Tropic.Good q12 false false q37) => Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q16)
                            (Tropic.Step.prod_left q12 q37 q5 q6 rfl q107) :); have q110 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q46 23 q36 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 20 q35 39 rfl rfl) _ _
                            (Tropic.spot_intro q12 q46 24 q37 39 rfl rfl) (Tropic.Op.divRow q12 q36 q34) q109 :); have q115 := (fun (q111 : Tropic.Good q12 false false q38) => have q112 := (Iff.mpr
                            (Tropic.Step.inv_good q12 q38 q5 rfl false false) q111 :); have q113 := (Tropic.Step.prod_right q12 q37 q5 q6 (@Eq.refl (Hy ℝ) q6) q112 :); (Tropic.Step.cmp_link q12 q51 q8 q6 q75
                            (Tropic.Step.cmp_z _ _ _ _ q16) q113 :) :); have q116 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 26 q5 39 rfl rfl) rfl q115 :);
                            have q117 := (Tropic.Mag.ofUnit _ _ q83 _ (Tropic.Mag.negUnit _ _ _ q116) :); have q118 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q83 _ q110) _ q117 :); have q119 := (Tropic.Mag.plus _ _ _ _ q97 _
                            (Tropic.Mag.plus _ _ _ _ q106 _ q118) :); have q122 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q46 q83 _ (@Tropic.Mag.ofMul q12 q46 q37 _ (Tropic.spot_intro q12 q46 24 q37 39 rfl rfl) q5 _
                            (Tropic.spot_intro q12 q46 26 q5 39 rfl rfl) q6 _ (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) (@Eq.refl (Hy ℝ) q6) (@Tropic.Step.cmp_link q12 q51 q8 q6 q75 (Tropic.Step.cmp_z _ _ _ _ q16)))) _ q121 :);
                            have q129 := (fun (q125 : Tropic.Good q12 false false (HPrime.log p)) => have q126 := (Tropic.Step.prod_right q12 q33 (HPrime.log p) q36 rfl q125 :); have q127 := (Tropic.Step.prod_left q12 q36 q35 q37
                            (Tropic.Op.divRow q12 q36 q34) q126 :); (Tropic.Step.cmp_link _ _ _ _ q75 (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Step.prod_left q12 q37 q5 q6 rfl q127) :) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _ q100 _ _
                            (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) (@Tropic.Op.impApp _ _ (@Settings.on_p q3 p) hp) q129 (@Tropic.Mag.rightMark q12 q83 _ q15 (@Tropic.Mag.rootMark q12 q83)) :);
                            have q131 := (Tropic.Mag.plus _ _ _ _ q122 _ (Tropic.Mag.plus _ _ _ _ q124 _ q130) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) _ _
                            (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) q75 (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q12 q83) :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.plus q12 q46 q83 _ q95 _ q99) :);
                            have q141 := (Tropic.Mag.plus _ _ _ _ q117 _ (@Tropic.Mag.ofUnit q12 q46 q83 _ (@Tropic.Mag.ofMul q12 q46 q37 _ (Tropic.spot_intro q12 q46 24 q37 39 rfl rfl) q5 _ (Tropic.spot_intro q12 q46 26 q5 39 rfl rfl) q6 _
                            (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) (@Eq.refl (Hy ℝ) q6) (@Tropic.Step.cmp_link q12 q51 q8 q6 q75 (Tropic.Step.cmp_z _ _ _ _ q16)))) :); have q142 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.plus q12 q46 q83 _ (Tropic.Mag.ofUnit _ _ q83 _ q105) _ (Tropic.Mag.ofUnit _ _ q83 _ q110)) _ q141 :); have q292 := (fun (q137 : Tropic.Cmp q12 q51 q32 q26) =>
                            have q146 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 18 q32 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) q137 q145 (Tropic.Mag.twoMark q12 q83) :); have q188 := (fun
                            (q186 : Tropic.Good q12 true false q26) => have q187 := (Tropic.Step.sign_zero _ _ q186 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q24 q25) (@And.left _ _ hs)) :); (Tropic.Step.cmp_link _ _ _ _ q137 q145 q187 :) :);
                            have q190 := (fun (q174 : ¬Tropic.Promo q12 true q26 q25) => have q176 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q174 :); have q177 := (Tropic.Lin.plus _ _ _ _ _
                            (Tropic.Lin.ofZero _ _ true q26 _ q175) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q176 :); (Tropic.Lin.finish q12 q46 true q26 false (Tropic.Pack.spot (Nat.pow 39 11))
                            (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot
                            (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot
                            (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1) (Tropic.Pack.swap
                            (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 14)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))))
                            (Tropic.Lin.plus _ _ _ _ _ q177 _ q185) 0 (@Tropic.checked q12 q46 _ 39 rfl rfl) q188 :) :); have q191 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q190) :);
                            have q192 := (Tropic.Mag.weak _ _ _ q51 _ _ (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q191 (Tropic.Step.cmp_link _ _ _ _ q137 q145)
                            (Tropic.Mag.twoMark q12 q83) :); have q248 := (fun (q164 : Tropic.Cmp q12 q51 q27 q31) => have q210 := (fun (q194 : Tropic.Cmp q12 q51 q31 q38) => have q195 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.plus q12 q46 q83 _ q146 _ (@Tropic.Mag.weak q12 q46 q83 q51 q27 _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) q31 _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q164 q81
                            (Tropic.Mag.twoMark q12 q83))) _ (@Tropic.Mag.plus q12 q46 q83 _ q192 _ (@Tropic.Mag.weak q12 q46 q83 q51 q31 _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q38 _
                            (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q194 (@Tropic.Step.cmp_link q12 q51 q27 q31 q164 q81) (Tropic.Mag.twoMark q12 q83))) :); have q196 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q46 q83 _
                            (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124) _ (@Tropic.Mag.plus q12 q46 q83 _ q130 _ q132)) _ q195 :); have q197 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q140 _ q142) _ q196 :);
                            have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                            (@Params.gaps_d q2))) q18 _ q197 (@Tropic.checked q12 q46 _ 39 rfl rfl) :); have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q198 q204) q207 :); have q209 := (Tropic.Mag.joinOut _ _ _ _ q208
                            (@Tropic.Mag.forceOut q12 q46 q83 q15 q14 _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q123 q18 _ (@Tropic.Mag.plus q12 q46 q83 _
                            (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124)) (@Tropic.checked q12 q46 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q209 :) :);
                            have q211 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q210 :); have q212 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q46 _ q31 _
                            (Tropic.Lin.rzPlus _ _ _ q149 _ q153)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) q211 :); have q219 := (fun (q217 : Tropic.Good q12 true false q31) => Tropic.Step.cmp_link _ _ _ _ q164 q81
                            (Tropic.Step.sign_zero _ _ q217 q183) :); have q221 := (fun (q193 : ¬Tropic.Cmp q12 q51 q31 q41) => have q213 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) q193 :);
                            have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 32)) q213 _ q215 :); (Tropic.Lin.finish q12 q46 true q31 false (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 13)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 15)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                            (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 14)) 2))) (Tropic.Lin.plus _ _ _ _ _ q212 _ q216) 0
                            (@Tropic.checked q12 q46 _ 39 rfl rfl) q219 :) :); have q222 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl)
                            (Classical.byContradiction q221) (Tropic.Step.cmp_link _ _ _ _ q164 q81) (Tropic.Mag.twoMark q12 q83) :); have q223 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221)
                            (Tropic.Step.cmp_link _ _ _ _ q164 q81) :); have q232 := (fun (q173 : Tropic.Cmp q12 q51 q41 q38) => have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) _ _
                            (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q173 q223 (Tropic.Mag.twoMark q12 q83) :); have q225 := (Tropic.Mag.plus _ _ _ _ q192 _ (Tropic.Mag.plus _ _ _ _ q222 _ q224) :);
                            have q226 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q46 q83 _ q146 _ (@Tropic.Mag.weak q12 q46 q83 q51 q27 _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) q31 _
                            (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q164 q81 (Tropic.Mag.twoMark q12 q83))) _ q225 :); have q227 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q46 q83 _
                            (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124) _ (@Tropic.Mag.plus q12 q46 q83 _ q130 _ q132)) _ q226 :); have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q140 _ q142) _ q227 :);
                            have q229 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                            (@Params.gaps_d q2))) q18 _ q228 (@Tropic.checked q12 q46 _ 39 rfl rfl) :); have q230 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q229 q204) q207 :); have q231 := (Tropic.Mag.joinOut _ _ _ _ q230
                            (@Tropic.Mag.forceOut q12 q46 q83 q15 q14 _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q123 q18 _ (@Tropic.Mag.plus q12 q46 q83 _
                            (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124)) (@Tropic.checked q12 q46 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q231 :) :);
                            have q233 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q232 :); have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 25))) q233 _ q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q172) _ q241 :); have q246 := (fun (q243 : Tropic.Good q12 true false q41) =>
                            have q244 := (Tropic.Step.sign_zero _ _ q243 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q38 q24) (@And.left _ _ (@And.right _ _ i))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q221)
                            (Tropic.Step.cmp_link _ _ _ _ q164 q81) q244 :) :); (Tropic.Lin.finish q12 q46 true q41 false (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 33)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) (Tropic.Pack.plus
                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 35)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 33))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 39 35)) 2)))) q242 0 (@Tropic.checked q12 q46 _ 39 rfl rfl) q246 :) :); have q249 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q46 17 q31 39 rfl rfl) q248 :); have q252 := (fun
                            (q161 : ¬Tropic.Cmp q12 q51 q27 q28) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) q161 :); have q250 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 14))) q163 (Tropic.Pack.spot (Nat.pow 39 17)) q249 :); (Tropic.Lin.finish q12 q46 true q27 true (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 14))) (Tropic.Pack.spot (Nat.pow 39 17)))) (Tropic.Lin.plus _ _ _ _ _ q162 _ q250) 0 (@Tropic.checked q12 q46 _ 39 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q12 q77 q27) (HB.a_pos (Slot.I s))) :) :);
                            have q253 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 15 q27 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) (Classical.byContradiction q252) q81 (Tropic.Mag.twoMark q12 q83) :);
                            have q260 := (fun (q155 : Tropic.Cmp q12 q51 q28 q38) => have q160 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q155 q159
                            (Tropic.Mag.twoMark q12 q83) :); have q254 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q146 _ q160) _ (Tropic.Mag.plus _ _ _ _ q253 _ q192) :); have q255 := (Tropic.Mag.plus _ _ _ _
                            (@Tropic.Mag.plus q12 q46 q83 _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124) _ (@Tropic.Mag.plus q12 q46 q83 _ q130 _ q132)) _ q254 :); have q256 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.plus _ _ _ _ q140 _ q142) _ q255 :); have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _
                            (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q18 _ q256 (@Tropic.checked q12 q46 _ 39 rfl rfl) :); have q258 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q257 q204) q207 :);
                            have q259 := (Tropic.Mag.joinOut _ _ _ _ q258 (@Tropic.Mag.forceOut q12 q46 q83 q15 q14 _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q123 q18 _
                            (@Tropic.Mag.plus q12 q46 q83 _ (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124)) (@Tropic.checked q12 q46 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q259 :) :);
                            have q261 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q260 :); have q262 := (Tropic.Lin.plus _ _ _ _ _ q154 (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 25))) q261 :); have q270 := (fun (q147 : ¬Tropic.Cmp q12 q51 q28 q41) => have q263 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) q147 :);
                            have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 32)) q263 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q264 :); (Tropic.Lin.finish q12 q46 true q28 true (Tropic.Pack.spot
                            (Nat.pow 39 14)) (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                            (Nat.pow 39 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 17))))) (Tropic.Lin.plus _ _ _ _ _ q262 _ q265) 1 (@Tropic.checked q12 q46 _ 39 rfl rfl) q268 :) :); have q271 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 14 q28 39 rfl rfl) _ _
                            (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) (Classical.byContradiction q270) q159 (Tropic.Mag.twoMark q12 q83) :); have q276 := (fun (q273 : Tropic.Good q12 true false q41) =>
                            have q274 := (Tropic.Step.sign_zero _ _ q273 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q38 q24) (@And.left _ _ (@And.right _ _ i))) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q270) q159 q274 :) :);
                            have q282 := (fun (q272 : ¬Tropic.Cmp q12 q51 q41 q38) => have q277 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q272 :); have q278 := (Tropic.Lin.plus _ _ _ _
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) q277 _ q240 :); have q279 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q172) _ q278 :); (Tropic.Lin.finish q12 q46 true q41 false
                            (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 39 33)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32))
                            (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1)
                            (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 35)) (Tropic.Pack.spot (Nat.pow 39 34)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25)))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 35)) 2)))) q279 0 q280 q276 :) :); have q283 := (Tropic.Step.cmp_link _ _ _ _
                            (Classical.byContradiction q270) q159 :); have q284 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl)
                            (Classical.byContradiction q282) q283 (Tropic.Mag.twoMark q12 q83) :); have q285 := (Tropic.Mag.plus _ _ _ _ q253 _ (Tropic.Mag.plus _ _ _ _ q192 _ q284) :); have q286 := (Tropic.Mag.plus _ _ _ _
                            (Tropic.Mag.plus _ _ _ _ q146 _ q271) _ q285 :); have q287 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q46 q83 _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124) _
                            (@Tropic.Mag.plus q12 q46 q83 _ q130 _ q132)) _ q286 :); have q288 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q140 _ q142) _ q287 :); have q289 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q18 _ q288 (@Tropic.checked q12 q46 _ 39 rfl rfl) :);
                            have q290 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q289 q204) q207 :); have q291 := (Tropic.Mag.joinOut _ _ _ _ q290 (@Tropic.Mag.forceOut q12 q46 q83 q15 q14 _
                            (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q123 q18 _ (@Tropic.Mag.plus q12 q46 q83 _ (Tropic.Mag.ofUnit _ _ q83 _ q55) _
                            (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124)) (@Tropic.checked q12 q46 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q291 :) :); have q293 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                            (Tropic.spot_intro q12 q46 11 q26 39 rfl rfl) q292 :); have q294 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q136) (Tropic.Pack.spot (Nat.pow 39 11)) q293 :);
                            have q298 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q46 q83 _ (@Tropic.Mag.ofMul q12 q46 q37 _ (Tropic.spot_intro q12 q46 24 q37 39 rfl rfl) q5 _ (Tropic.spot_intro q12 q46 26 q5 39 rfl rfl) q6 _
                            (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) (@Eq.refl (Hy ℝ) q6) (@Tropic.Step.cmp_link q12 q51 q8 q6 q75 (Tropic.Step.cmp_z _ _ _ _ q16)))) _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124) :); have q322 := (fun
                            (q297 : Tropic.Cmp q12 q51 q32 q38) => have q299 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 18 q32 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q297 q145
                            (Tropic.Mag.twoMark q12 q83) :); have q317 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q12 q46 q83 _ q130 _ q132) _ (Tropic.Mag.plus _ _ _ _ q299 _ q316) :); have q318 := (Tropic.Mag.plus _ _ _ _ q119 _
                            (Tropic.Mag.plus _ _ _ _ q298 _ q317) :); have q319 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                            (@And.right _ _ (@Params.gaps_d q2))) q18 _ q318 (@Tropic.checked q12 q46 _ 39 rfl rfl) :); have q320 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q319 q204) q207 :);
                            have q321 := (Tropic.Mag.joinOut _ _ _ _ q320 (@Tropic.Mag.forceOut q12 q46 q83 q15 q14 _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q123 q18 _
                            (@Tropic.Mag.plus q12 q46 q83 _ (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124)) (@Tropic.checked q12 q46 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q321 :) :);
                            have q323 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q322 :); have q331 := (fun (q133 : ¬Tropic.Cmp q12 q51 q32 q41) =>
                            have q324 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) q133 :); have q325 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) q323
                            (Tropic.Pack.spot (Nat.pow 39 32)) q324 :); have q326 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 36))) q296 _ q325 :); (Tropic.Lin.finish q12 q46 true q32 true (Tropic.Pack.spot
                            (Nat.pow 39 18)) (Tropic.spot_intro q12 q46 18 q32 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11))
                            (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 36)) (Tropic.Pack.spot
                            (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 13)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))))) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 36))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.spot (Nat.pow 39 32))))) (Tropic.Lin.plus _ _ _ _ _ q294 _ q326) 0 (@Tropic.checked q12 q46 _ 39 rfl rfl) q329 :) :); have q332 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q12 q46 18 q32 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) (Classical.byContradiction q331) q145 (Tropic.Mag.twoMark q12 q83) :); have q336 := (fun
                            (q334 : Tropic.Good q12 true false q41) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q331) q145 (Tropic.Step.sign_zero _ _ q334 q309) :); have q341 := (fun (q333 : ¬Tropic.Cmp q12 q51 q41 q38) =>
                            have q337 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) q333 :); have q338 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 25))) q337 _ q240 :); have q339 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q169 _ q172) _ q338 :); (Tropic.Lin.finish q12 q46 true q41 false (Tropic.Pack.spot (Nat.pow 39 32))
                            (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 33))
                            (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 32)) (Tropic.Pack.spot (Nat.pow 39 13)))
                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                            (Tropic.Pack.spot (Nat.pow 39 15)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 13)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 35)) (Tropic.Pack.spot (Nat.pow 39 34))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 25))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 33))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.plus (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 35)) 2)))) q339 0 q280 q336 :) :); have q342 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q331) q145 :);
                            have q343 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q46 32 q41 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 25 q38 39 rfl rfl) (Classical.byContradiction q341) q342 (Tropic.Mag.twoMark q12 q83) :);
                            have q344 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q132 _ q332) _ (Tropic.Mag.plus _ _ _ _ q343 _ q316) :); have q345 := (Tropic.Mag.plus _ _ _ _ q119 _ (Tropic.Mag.plus _ _ _ _ q131 _ q344) :);
                            have q346 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                            (@Params.gaps_d q2))) q18 _ q345 (@Tropic.checked q12 q46 _ 39 rfl rfl) :); have q347 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q346 q204) q207 :); have q348 := (Tropic.Mag.joinOut _ _ _ _ q347
                            (@Tropic.Mag.forceOut q12 q46 q83 q15 q14 _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q25 _ (Tropic.spot_intro q12 q46 12 q25 39 rfl rfl) q123 q18 _ (@Tropic.Mag.plus q12 q46 q83 _
                            (Tropic.Mag.ofUnit _ _ q83 _ q55) _ (@Tropic.Mag.plus q12 q46 q83 _ q121 _ q124)) (@Tropic.checked q12 q46 _ 39 rfl rfl)) :); (Tropic.Mag.finish _ _ q348 :)
                          have q357 := Tropic.Lin.ofZero _ _ true q23 _ (@Tropic.Lin.rzNeg q12 q46 _ (@Tropic.Lin.radd q12 q46 q45 _ (Tropic.spot_intro q12 q46 37 q45 39 rfl rfl) q23 _ (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) q6 _
                            (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) (@Tropic.Op.subRow q12 q6 q23)))
                          have q368 := Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d q2))) q18
                          have q371 := fun (q70 : Tropic.Promo q12 true q8 q23) => have q72 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q70) (Tropic.Step.cmp_z _ _ _ _ q16) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _
                            (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) (@Scale.R.mod q4 q7) q72 (Tropic.Mag.rootMark q12 q13) :); have q74 := (Tropic.Mag.weak _ _ _ q51 _ _
                            (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q12 q13) :); have q353 := (fun
                            (q71 : ¬Tropic.Cmp q12 q13 q6 q14) => have q350 := (Tropic.Mag.strong _ _ q13 _ _ _ (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) q349
                            (Tropic.Step.cmp_z _ _ _ _ q71) :); have q351 := (Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.plus _ _ _ _ q74 _ q350) :); have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) q71 q18 _ q351 (@Tropic.checked q12 q46 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q352 :) :);
                            have q354 := (Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) (Classical.byContradiction q353) :); have q355 := (@Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q45) (@Iff.refl _) q354 :); have q361 := (fun
                            (q358 : Tropic.Promo q12 true q23 q6) => have q359 := (Tropic.Step.cmp_link _ q51 _ _ (Tropic.Step.promo_cmp _ _ _ _ q358) q72 :); have q360 := (Tropic.Mag.forceOut _ _ _ _ _ _
                            (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) q349 q359 _ (@Tropic.Mag.plus q12 q46 q51 _ (@Tropic.Mag.weak q12 q46 q51 q51 q8 _
                            (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) q23 _ (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q70) (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.rootMark q12 q51)) _
                            (@Tropic.Mag.weak q12 q46 q51 q51 q23 _ (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) q6 _ (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q358) q72 (@Tropic.Mag.rootMark q12 q51)))
                            (@Tropic.checked q12 q46 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q360 :) :); have q362 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q46 10 q6 39 rfl rfl) q361 :); have q366 := (fun
                            (q356 : ¬Tropic.Promo q12 false q23 q45) => have q363 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q46 37 q45 39 rfl rfl) q356 :); have q364 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 10))) q362 (Tropic.Pack.spot (Nat.pow 39 37)) q363 :); (Tropic.Lin.finish q12 q46 true q23 true (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 37)) (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))))
                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.spot (Nat.pow 39 37)))) (Tropic.Lin.plus _ _ _ _ _ q357 _ q364) 0 (@Tropic.checked q12 q46 _ 39 rfl rfl)
                            (Tropic.Step.promo_sign _ _ _ _ q70) :) :); have q367 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q366) :); have q369 := (Tropic.Mag.plus _ _ _ _ q368 _ (@Tropic.Mag.plus q12 q46 q13 _ q74 _
                            (@Tropic.Mag.weak q12 q46 q13 q51 q23 _ (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) q45 _ (Tropic.spot_intro q12 q46 37 q45 39 rfl rfl) q367 q72 (Tropic.Mag.twoMark q12 q13))) :);
                            have q370 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q46 37 q45 39 rfl rfl) _ _ (Tropic.spot_intro q12 q46 1 q14 39 rfl rfl) q355 (Tropic.Step.cmp_link _ q51 _ _ q367 q72) _ q369
                            (@Tropic.checked q12 q46 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q370 :)
                          have q372 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q46 9 q23 39 rfl rfl) q371
                          have q373 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q372
                          have q380 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                          have q381 := @Iff.mp (0 < q8) (¬Tropic.Good q12 true true q8) (Tropic.Op.ltNot q12 q77 q8) q380
                          have q387 := fun (q1 : ¬q7 ≤ q9) => have q376 := (fun (q374 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q23 q19)) => q1 (@Iff.mpr _ _ (@RTrop.le q4 q7 q9) (@Iff.mpr _ _ (@Tropic.Op.leSub q12 q23 q19)
                            (@Tropic.Step.sign_cover q12 _ q374))) :); have q377 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (@Tropic.spot_intro q12 q46 7 _ 39 rfl rfl) (Classical.byContradiction q376) :); have q383 := (fun
                            (q67 : ¬Tropic.Promo q12 true q8 q20) => have q378 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q46 0 q20 39 rfl rfl) q67 :); have q379 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                            (Nat.pow 39 7)) q377 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) q378 :); (Tropic.Lin.finish q12 q46 true q8 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 39 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 39 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))) (Tropic.Lin.plus _ _ _ _ _ q373 _ q379) 0
                            (@Tropic.checked q12 q46 _ 39 rfl rfl) q381 :) :); have q384 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q383) :); have q385 := (Tropic.Step.cmp_link _ q51 _ _ q384
                            (Tropic.Step.cmp_z _ _ _ _ q16) :); have q386 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 39 rfl rfl) q66 q385 _
                            (@Tropic.Mag.plus q12 q46 q13 _ q368 _ (@Tropic.Mag.weak q12 q46 q13 q51 q8 _ (Tropic.spot_intro q12 q46 2 q8 39 rfl rfl) q20 _ (Tropic.spot_intro q12 q46 0 q20 39 rfl rfl) q384 (Tropic.Step.cmp_z _ _ _ _ q16)
                            (Tropic.Mag.twoMark q12 q13))) (@Tropic.checked q12 q46 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q386 :)
                          exact Classical.byContradiction q387)) (inf_le_right.trans sfx)

end Span

namespace Sync
variable {z : Plates true} [Rooted z] {U} (u : Sync z U)
variable {s p m} (hs : z.Live s) (hp : z.Has p) (hm : z.Valid m)
include u hs hp hm

/-- Power quotient length on binding (image of binding in quotient). -/
theorem pow_cost {e} (he : z.Seat e) :
    (z.knot U s p m).leak (z.powY s p m e).range = z.mass U * z.G.res (z.fare p e * s.nu) := by
  have hr := z.valid_ratio.twist (z.mod_gapBill hs hp z.valid_ratio hm)
  have j := z.sub_gapBill s p .ratio m
  refine (tilt (z.free_Y_mass hs hp hr) (z.free_Y_mass hs hp hm)
    (u.free_knot hs hp _) (u.free_knot hs hp _)
    (z.powY_fly hs hp hr hm j e) (u.fly hs hp hr hm j)
    (u.fly hs hp hm hm (z.flies_pow ..))
    (z.pow_half hs hp hr he) (z.pow_half hs hp hm he) (z.change_half hs hp hr hm j)).trans ?_
  refine u.exact_if_spread (z.powY s p _ e).range ?_
    (fun b => b.ratio_bound hs hp hr (by simp [Mode.IsRatio]) he)
  rw [Sub.top_leak, z.dim_powY hs hp hr he,(z.free_Y_mass hs hp hr).dim]
  ring

end Sync

end OAI.NumberTheory.RankCircuits.Square
