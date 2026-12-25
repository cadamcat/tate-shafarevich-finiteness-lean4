-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.EllipticRank.Geo.Codec
public import OAI.NumberTheory.RankCircuits.NSA.Extrema

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
open Housing
open scoped Classical
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx}

namespace Console

variable {p : (fixed Stage)} {V : C.Obj} (a : Console p V)

variable [track : Track p G]
open scoped Track SAM.Clock

variable {M : SAM.Menu (Axes p) (Tests p) (Rows p)}

set_option maxHeartbeats 4000000 in
/-- A successful menu trial for one step via `laser`. -/
private theorem one (h : M.Solves V (meter p G) (reso p) (gap p G 50)) (f : Steps p) :
    ∃ s, (a.head f ⊓ (a.sing f (verse (M.trial s))).ker).dim ≤ gap p G 25 := by
  let b := (G.res (Abar p))^33
  have bh : 0 ≤ b := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                   let q2 := Scale.res G (Abar p) ^ 33
                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                   let q6 := Tropic.Step.one q5
                                   let q8 := Scale.R.val (Scale.res G (Abar p))
                                   let q9 := q8 ^ 33
                                   let q15 := Tropic.Step.two q5
                                   have q16 := @Iff.mp _ (¬Tropic.Cmp q5 q15 (hnatCast (SAM.Clock.q (meter p G))) q6) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                   let q17 := Abar p - q8
                                   let q18 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                   let q19 := Nbar p ^ 500
                                   let q20 : (Tropic.Basis q5) := { base := 258007, env := Tropic.fork q5 5 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q17) (Tropic.fork q5 1 (fun h => q6) fun h => hnatCast (SAM.Clock.q (meter p G))))
                                                                      (Tropic.fork q5 3 (fun h => q18) (Tropic.fork q5 4 (fun h => Nbar p) fun h => q19))) (Tropic.fork q5 8 (Tropic.fork q5 6 (fun h => Abar p) (Tropic.fork q5 7 (fun h =>
                                     Tropic.Op.sub q5 (Nbar p) q18) fun h => Tropic.Op.sub q5 (Abar p) q19)) (Tropic.fork q5 10 (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (hnatCast (SAM.Clock.q (meter p G)))) fun h => Scale.v G)
                                     (Tropic.fork q5 11 (fun h => Tropic.Step.cost q5 (Scale.v G)) fun h => q8))) }
                                   have q21 := Tropic.spot_intro q5 q20 2 (hnatCast (SAM.Clock.q (meter p G))) 258007 rfl rfl
                                   have q22 := Tropic.Mag.ofPow _ _ _ _ q21 _ _ (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) _ (@Eq.refl (Hy ℝ) q18) (Tropic.Step.cmp_z _ _ _ _ q16)
                                   let q23 := Tropic.Mag.join q5 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))
                                   have q24 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q22) 500
                                   have q25 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q23)
                                   have q26 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q20 9 _ 258007 rfl rfl) q25
                                   have q27 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.times _ _ _ _ q26 64000)
                                   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 1 q6 258007 rfl rfl))) _ q27
                                   have q29 := Tropic.spot_intro q5 q20 4 (Nbar p) 258007 rfl rfl
                                   have q31 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 7 _ 258007 rfl rfl) q18 _
                                     (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) _ _ q29 (@Tropic.Op.subRow q5 _ q18)))
                                   have q32 := Tropic.spot_intro q5 q20 7 (Tropic.Op.sub q5 (Nbar p) q18) 258007 rfl rfl
                                   have q33 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q18) (@Track.link p G _))
                                   have q37 := fun (q35 : Tropic.Good q5 true true q18) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q18 127 (@Eq.refl (Hy ℝ) q18)) (@Tropic.Step.sign_zero q5 q18
                                     (@Tropic.Step.pow_even q5 _ q18 64 (@Eq.refl (Hy ℝ) q18)) q35))
                                   have q39 := fun (q30 : ¬Tropic.Promo q5 true q18 (Nbar p)) => have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q30)
                                     (Tropic.Pack.spot (Nat.pow 258007 7)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q32 q33) :);
                                     (Tropic.Lin.finish q5 q20 true q18 true (Tropic.Pack.spot (Nat.pow 258007 3)) (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 258007 7)) (Tropic.Pack.spot (Nat.pow 258007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 258007 4))) (Tropic.Pack.spot (Nat.pow 258007 7)))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q34) 0 (@Tropic.checked q5 q20 _ 258007 rfl rfl) q37 :)
                                   have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                                   have q43 := fun (q41 : Tropic.Good q5 false false q18) => Tropic.Step.cmp_z _ _ _ _ q16 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q18 127 (@Eq.refl (Hy ℝ) q18)) q41)
                                   have q44 := Tropic.Mag.ofPow _ _ _ _ q29 _ _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q15 _ _ q40 q43)
                                   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q20 q23 _ (@Tropic.Mag.weak q5 q20 q23 q15 _ _ q21 _ _ (@Tropic.spot_intro q5 q20 9 _ 258007 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                     (Tropic.Step.cmp_z _ _ _ _ q16) (@Tropic.Mag.twoMark q5 q23)) 64000) _ (Tropic.Mag.ofUnit _ _ q23 _ q44)
                                   have q48 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q18) (@Track.link p G _))
                                   have q51 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q39)
                                   have q53 := fun (q46 : ¬Tropic.Cmp q5 q15 (Nbar p) q18) => have q47 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 3))) q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 7))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q32 q48) :);
                                     have q50 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ _ _ (@Tropic.Lin.radd q5 q20 _ _ q32 q18 _ (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) _ _ q29
                                     (@Tropic.Op.subRow q5 _ q18))) _ q49 :); (Tropic.Lin.finish q5 q20 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 258007 4)) q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                 (Nat.pow 258007 7)) (Tropic.Pack.spot (Nat.pow 258007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 258007 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 7))))) q50 0 (@Tropic.checked q5 q20 _ 258007 rfl rfl) q51 :)
                                   have q54 := Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) (Classical.byContradiction q53) (Tropic.Step.cmp_link _ q15 _ _ q40 q43) (Tropic.Mag.twoMark q5 q23)
                                   have q55 := Tropic.spot_intro q5 q20 6 (Abar p) 258007 rfl rfl
                                   have q58 := Tropic.spot_intro q5 q20 8 (Tropic.Op.sub q5 (Abar p) q19) 258007 rfl rfl
                                   have q59 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q19) (@Track.A_rule p))
                                   have q64 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ q58 q19 _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) _ _ q55 (@Tropic.Op.subRow q5 _ q19)))
                                   have q65 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q19) (@Track.A_rule p))
                                   have q69 := fun (q67 : Tropic.Good q5 true true q19) => Tropic.Step.cmp_link _ q15 _ _ q40 q43 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q19 499 rfl) (@Tropic.Step.sign_zero q5 q19
                                     (@Tropic.Step.pow_even q5 _ q19 250 rfl) q67))
                                   have q71 := fun (q63 : ¬Tropic.Cmp q5 q15 q19 (Abar p)) => have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q55 q63)
                                     (Tropic.Pack.spot (Nat.pow 258007 8)) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q58 q65) :);
                                     (Tropic.Lin.finish q5 q20 true q19 true (Tropic.Pack.spot (Nat.pow 258007 5)) (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 258007 8)) (Tropic.Pack.spot (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 258007 6))) (Tropic.Pack.spot (Nat.pow 258007 8)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q66) 0 (@Tropic.checked q5 q20 _ 258007 rfl rfl) q69 :)
                                   have q74 := fun (q72 : Tropic.Good q5 false false q19) => Tropic.Step.cmp_link _ q15 _ _ q40 q43 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q19 499 rfl) q72)
                                   have q76 := Tropic.Lin.ofZero _ _ true (Abar p) _ (@Tropic.Lin.rzNeg q5 q20 _ (@Tropic.Lin.radd q5 q20 _ _ q58 q19 _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) _ _ q55 (@Tropic.Op.subRow q5 _ q19)))
                                   have q77 := Tropic.Lin.ofGood _ _ true (Abar p) false _ _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) (Tropic.Step.pow_even q5 (Nbar p) q19 250 rfl)
                                   have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 258007 5)) q77 (Tropic.Pack.spot (Nat.pow 258007 8)) (@Tropic.Lin.ofGood q5 q20 _ _ _ _ _ q58 q65)
                                   have q80 := fun (q75 : ¬Tropic.Good q5 true false (Abar p)) => Tropic.Lin.finish q5 q20 true (Abar p) false (Tropic.Pack.spot (Nat.pow 258007 6)) q55 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 8)) (Tropic.Pack.spot (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 258007 5)) (Tropic.Pack.spot (Nat.pow 258007 8)))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q78) 0 (@Tropic.checked q5 q20 _ 258007 rfl rfl) q75
                                   have q83 := fun (q62 : Tropic.Good q5 true true (Abar p)) => have q81 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q80) q62 :);
                                     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q74 q81 :)
                                   have q85 := fun (q56 : ¬Tropic.Cmp q5 q15 (Abar p) q19) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) q56 :); have q60 := (Tropic.Lin.plus _ _ _ _
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 8))) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q58 q59) :);
                                     have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ _ _ (@Tropic.Lin.radd q5 q20 _ _ (@Tropic.spot_intro q5 q20 8 _ 258007 rfl rfl) q19 _
                                     (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) _ _ q55 (@Tropic.Op.subRow q5 _ q19))) _ q60 :);
                                     (Tropic.Lin.finish q5 q20 true (Abar p) true (Tropic.Pack.spot (Nat.pow 258007 6)) q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 8)) (Tropic.Pack.spot
                                        (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 258007 8))))) q61 0 (@Tropic.checked q5 q20 _ 258007 rfl rfl) q83 :)
                                   have q86 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q71) q74
                                   have q87 := Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) (Classical.byContradiction q85) q86 (Tropic.Mag.twoMark q5 q23)
                                   have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q54 500) _ q87
                                   have q89 := Tropic.Mag.plus _ _ _ _ q28 _ (Tropic.Mag.plus _ _ _ _ q45 _ q88)
                                   have q91 := Tropic.spot_intro q5 q20 10 (Scale.v G) 258007 rfl rfl
                                   have q92 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q20 1 q6 258007 rfl rfl)
                                   have q93 := Tropic.spot_intro q5 q20 11 (Tropic.Step.cost q5 (Scale.v G)) 258007 rfl rfl
                                   have q94 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q23)
                                   have q95 := @Iff.mp _ (¬Tropic.Cmp q5 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q6) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                   have q96 := Tropic.Mag.weak _ _ _ q15 _ _ q91 _ _ q93 (Tropic.Step.cost_lb q5 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q95) (Tropic.Mag.twoMark q5 q23)
                                   have q97 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q93 q94) _ q96
                                   have q98 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q92) _ q97
                                   have q99 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 258007 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 11)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 258007 10))))))) 258007 rfl rfl
                                   have q108 := fun (q106 : Tropic.Promo q5 false q8 (Abar p)) => Tropic.Step.promo_sign _ _ _ _ q106 (Classical.byContradiction q80)
                                   have q121 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q92) 63999
                                   have q122 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q20 _ q22)
                                   have q125 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q5 q20 _ q44)
                                   have q126 := Tropic.Mag.weak _ _ _ q15 _ _ (Tropic.spot_intro q5 q20 3 q18 258007 rfl rfl) _ _ q29 q40 q43 (Tropic.Mag.twoMark q5 (Scale.v G))
                                   have q127 := Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.times _ _ _ _ q126 500)
                                   have q128 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q20 5 q19 258007 rfl rfl) _ _ q55 (Classical.byContradiction q71) q74 (Tropic.Mag.twoMark q5 (Scale.v G))
                                   have q139 := Tropic.checked q5 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 1)) 63999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 2)) 128)
                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 3))))) 500) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 258007 1)))) 64000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 258007 4)) 500) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 258007 5))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 3)))) 500)) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 258007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 258007 6)))))))) 258007 rfl rfl
                                   have q141 := fun (q1 : ¬0 ≤ q2) => have q13 := (fun (q7 : Tropic.Good q5 false false q9) => have q10 := (Tropic.Step.of_zero q5 q8 false (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q8 q9 32 rfl) q7) :);
                                     have q11 := (Iff.mpr (Tropic.Step.pow_odd q5 q8 q9 16 rfl false) q10 :); have q12 := (@Iff.mpr _ (Tropic.Good q5 true false q9) (@RTrop.le G 0 q2) q11 :); (q1 q12 :) :);
                                     have q14 := (Tropic.Step.cmp_link q5 (Scale.v G) q9 q6 (@Scale.R.mod G q2) q13 :); have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (Tropic.spot_intro q5 q20 1 q6 258007 rfl rfl) _ _ q91 q95 q14 _ q98 q99 :); have q102 := (fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) (Abar p) q6) => have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                     (@Tropic.spot_intro q5 _ 1 q6 258007 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 6 _ 258007 rfl rfl) q3 q14 _ q89 (@Tropic.checked q5 q20 _ 258007 rfl rfl) :); (Tropic.Mag.finish _ _
                                     (Tropic.Mag.joinOut _ _ _ _ q90 q100) :) :); have q103 := (Tropic.Op.impApp _ _ (@Scale.res_approx G (Abar p)) (Classical.byContradiction q102) :); have q104 := (@Iff.mp _ (¬Tropic.Cmp q5
                                     (Scale.v G) q6 q17) (@Iff.refl _) q103 :); have q114 := (fun (q112 : Tropic.Good q5 true false q8) => q1 (@Iff.mpr _ _ (@RTrop.le G 0 q2) (@Iff.mpr _ _
                                     (Tropic.Step.pow_odd q5 q8 q9 16 rfl false) q112)) :); have q116 := (fun (q105 : ¬Tropic.Promo q5 true q8 q17) => have q109 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                     (Tropic.spot_intro q5 q20 0 q17 258007 rfl rfl) q105 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 258007 6)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q55 q108) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 258007 0))) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ q8 _ (@Tropic.Lin.radd q5 q20 q17 _
                                     (@Tropic.spot_intro q5 q20 0 q17 258007 rfl rfl) q8 _ (Tropic.spot_intro q5 q20 12 q8 258007 rfl rfl) _ _ q55 (@Tropic.Op.subRow q5 _ q8))) _ q110 :); (Tropic.Lin.finish q5 q20 true q8 false
                                     (Tropic.Pack.spot (Nat.pow 258007 12)) (Tropic.spot_intro q5 q20 12 q8 258007 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.spot
                                     (Nat.pow 258007 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0))))) q111 0
                                     (@Tropic.checked q5 q20 _ 258007 rfl rfl) q114 :) :); have q117 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q116) :); have q120 := (fun (q118 : Tropic.Good q5 false false q8) => q1
                                     (@Iff.mpr _ _ (@RTrop.le G 0 q2) (@Iff.mpr _ _ (Tropic.Step.pow_odd q5 q8 q9 16 rfl false) (@Tropic.Step.of_zero q5 q8 _ q118))) :); have q123 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _
                                     (Tropic.spot_intro q5 q20 1 q6 258007 rfl rfl) _ _ q21 q16 q14 :); have q124 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q122 500) _ (Tropic.Mag.times _ _ _ _ q123 64000) :);
                                     have q130 := (Tropic.Lin.ofGood _ _ true (Abar p) true _ _ (Tropic.spot_intro q5 q20 12 q8 258007 rfl rfl) (Tropic.Step.sign_cover _ _ q114) :); have q135 := (fun (q129 : ¬Tropic.Cmp q5 q15
                                     (Abar p) q17) => have q131 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q20 0 q17 258007 rfl rfl) q129 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 258007 12))) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q20 _ _ _ (@Tropic.Lin.radd q5 q20 q17 _
                                     (Tropic.spot_intro q5 q20 0 q17 258007 rfl rfl) q8 _ (Tropic.spot_intro q5 q20 12 q8 258007 rfl rfl) _ _ q55 (@Tropic.Op.subRow q5 _ q8))) _ q132 :); (Tropic.Lin.finish q5 q20 true (Abar p) true
                                     (Tropic.Pack.spot (Nat.pow 258007 6)) q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 258007 0)) (Tropic.Pack.spot (Nat.pow 258007 12))) (Tropic.Pack.swap
                                     (Tropic.Pack.spot (Nat.pow 258007 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 258007 0))))) q133 0
                                     (@Tropic.checked q5 q20 _ 258007 rfl rfl) q83 :) :); have q136 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q5 q20 0 q17 258007 rfl rfl) (Classical.byContradiction q135) q86
                                     (Tropic.Mag.twoMark q5 (Scale.v G)) :); have q137 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.plus _ _ _ _ q128 _ q136) :); have q138 := (Tropic.Mag.plus _ _ _ _
                                     (Tropic.Mag.plus _ _ _ _ q121 _ q124) _ q137 :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q20 0 q17 258007 rfl rfl) _ _ (Tropic.spot_intro q5 q20 1 q6 258007 rfl rfl) q104
                                     (Tropic.Step.cmp_link _ q15 _ _ q117 q120) _ q138 q139 :); (Tropic.Mag.finish _ _ q140 :)
                                   exact Classical.byContradiction q141)
  have b2 : G.res (Rows p) ≤ b^2 := by unfold b; (set_option backward.isDefEq.respectTransparency false in
                                                  let q2 : (Hy ℝ) := hnatCast (Rows p)
                                                  let q3 := Scale.res G q2
                                                  let q4 := (Scale.res G (Abar p) ^ 33) ^ 2
                                                  have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                  let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                  let q8 := Tropic.Step.one q7
                                                  let q10 := Scale.R.val q3
                                                  let q11 := q2 - q10
                                                  let q13 := Scale.R.val (Scale.res G (Abar p) ^ 33) ^ 2
                                                  let q14 := Tropic.Op.sub q7 q10 q13
                                                  let q15 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
                                                  let q16 := Abar p ^ 64
                                                  let q17 := Nbar p ^ 500
                                                  let q18 := Scale.R.val (Scale.res G (Abar p))
                                                  let q19 := q18 ^ 33
                                                  let q20 := Abar p - q18
                                                  let q21 : (Tropic.Basis q7) := { base := 516283, env := Tropic.fork q7 9 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q2) (Tropic.fork q7 2 (fun h => q10)
                                                                                     (Tropic.fork q7 3 (fun h => q14) fun h => q11))) (Tropic.fork q7 6 (Tropic.fork q7 5 (fun h => q13) fun h => Tropic.Op.sub q7 (Nbar p) q15)
                                                                                     (Tropic.fork q7 7 (fun h => q15) (Tropic.fork q7 8 (fun h => Nbar p) fun h => Tropic.Op.sub q7 q2 q16)))) (Tropic.fork q7 14 (Tropic.fork q7 11
                                                    (Tropic.fork q7 10 (fun h => q16) fun h => Tropic.Op.sub q7 (Abar p) q17) (Tropic.fork q7 12 (fun h => q17) (Tropic.fork q7 13 (fun h => Abar p) fun h => q18))) (Tropic.fork q7 17
                                                    (Tropic.fork q7 15 (fun h => q19) (Tropic.fork q7 16 (fun h => hnatCast (SAM.Clock.q (meter p G))) fun h => q20)) (Tropic.fork q7 18 (fun h => Tropic.Step.cost q7 (hnatCast (SAM.Clock.q
                                                    (meter p G)))) (Tropic.fork q7 19 (fun h => Scale.v G) fun h => Tropic.Step.cost q7 (Scale.v G))))) }
                                                  have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl)
                                                    (Tropic.Op.subRow q7 q10 q13)
                                                  have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 4 q11 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl)
                                                    (Tropic.Op.subRow q7 q2 q10)
                                                  have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ (Tropic.Lin.rzNeg _ _ _ q23)
                                                  have q25 := Tropic.Lin.ofGood _ _ true q14 false _ _ (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) (Tropic.Step.pow_even q7 q19 q13 1 rfl)
                                                  have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q24) (Tropic.Pack.spot (Nat.pow 516283 5)) q25
                                                  let q28 := Tropic.Step.two q7
                                                  have q29 := Tropic.spot_intro q7 q21 13 (Abar p) 516283 rfl rfl
                                                  have q37 := fun (q35 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q35)
                                                  have q38 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl)
                                                  have q42 := Tropic.spot_intro q7 q21 9 (Tropic.Op.sub q7 q2 q16) 516283 rfl rfl
                                                  have q43 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q16) (@Track.rows_rule p))
                                                  let q48 := Scale.R.val q4
                                                  have q59 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ q38
                                                  have q105 := Tropic.spot_intro q7 q21 16 (hnatCast (SAM.Clock.q (meter p G))) 516283 rfl rfl
                                                  have q106 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q28 _ q38) 128000
                                                  have q108 := @Iff.mp _ (¬Tropic.Cmp q7 q28 (hnatCast (SAM.Clock.q (meter p G))) q8) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
                                                  have q109 := Tropic.Mag.ofPow _ _ _ _ q105 _ _ (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q108)
                                                  have q110 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q109)
                                                  have q112 := Tropic.spot_intro q7 q21 8 (Nbar p) 516283 rfl rfl
                                                  have q114 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 6 _ 516283 rfl rfl) q15 _
                                                    (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) _ _ q112 (@Tropic.Op.subRow q7 _ q15)))
                                                  have q115 := Tropic.spot_intro q7 q21 6 (Tropic.Op.sub q7 (Nbar p) q15) 516283 rfl rfl
                                                  have q116 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q15) (@Track.link p G _))
                                                  have q120 := fun (q118 : Tropic.Good q7 true true q15) => Tropic.Step.cmp_z _ _ _ _ q108 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q15 127 rfl) (@Tropic.Step.sign_zero q7 q15
                                                    (@Tropic.Step.pow_even q7 _ q15 64 rfl) q118))
                                                  have q122 := fun (q113 : ¬Tropic.Promo q7 true q15 (Nbar p)) => have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 8)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q112 q113) (Tropic.Pack.spot (Nat.pow 516283 6)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q115 q116) :);
                                                    (Tropic.Lin.finish q7 q21 true q15 true (Tropic.Pack.spot (Nat.pow 516283 7)) (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 6)) (Tropic.Pack.spot (Nat.pow 516283 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 8))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 8))) (Tropic.Pack.spot (Nat.pow 516283 6)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q117) 0
                                                       (@Tropic.checked q7 q21 _ 516283 rfl rfl) q120 :)
                                                  have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
                                                  have q126 := fun (q124 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_z _ _ _ _ q108 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q15 127 rfl) q124)
                                                  have q127 := Tropic.Mag.ofPow _ _ _ _ q112 _ _ (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q28 _ _ q123 q126)
                                                  have q128 := Tropic.Mag.ofUnit _ _ q28 _ (Tropic.Mag.negUnit _ _ _ q127)
                                                  have q130 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) _ _ q29 (Tropic.Op.subRow q7 (Abar p) q18)
                                                  have q131 := Tropic.Lin.rzPlus _ _ _ q130 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 11 _ 516283 rfl rfl) q17 _
                                                    (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ _ q29 (@Tropic.Op.subRow q7 _ q17)))
                                                  have q135 := fun (q133 : Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ q28 _ _ q123 q126 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q17 499 rfl) q133)
                                                  have q147 := Tropic.spot_intro q7 q21 11 (Tropic.Op.sub q7 (Abar p) q17) 516283 rfl rfl
                                                  have q148 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q17) (@Track.A_rule p))
                                                  have q152 := fun (q150 : Tropic.Good q7 true true q17) => Tropic.Step.cmp_link _ q28 _ _ q123 q126 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q17 499 rfl) (@Tropic.Step.sign_zero q7 q17
                                                    (@Tropic.Step.pow_even q7 _ q17 250 rfl) q150))
                                                  have q177 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 516283 0)) 128000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 516283 14)) 33) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 15))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 516283 15)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 5))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 516283 16)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 7))))) 1000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 516283 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 0)))) 127999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 516283 13)) 64)
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 516283 8)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 12))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 516283 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 7)))) 1000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 17)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 516283 12)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))))) (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13)))) 66) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 516283 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 17)))) 2)))))) 516283 rfl rfl
                                                  have q205 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ q147 q17 _ (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ _ q29
                                                    (@Tropic.Op.subRow q7 _ q17)))
                                                  have q208 := fun (q204 : ¬Tropic.Promo q7 true q17 (Abar p)) => have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13)))
                                                    (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q204) (Tropic.Pack.spot (Nat.pow 516283 11)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q147 q148) :);
                                                    (Tropic.Lin.finish q7 q21 true q17 true (Tropic.Pack.spot (Nat.pow 516283 12)) (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 11)) (Tropic.Pack.spot (Nat.pow 516283 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13))) (Tropic.Pack.spot (Nat.pow 516283 11)))) (Tropic.Lin.plus _ _ _ _ _ q205 _ q206) 0
                                                       (@Tropic.checked q7 q21 _ 516283 rfl rfl) q152 :)
                                                  have q209 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q208)
                                                  have q213 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 63999) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.times q7 q21 _ _ (@Tropic.Mag.ofUnit q7 q21 _ _
                                                    (Tropic.Mag.negUnit _ _ _ q109)) 500) _ (@Tropic.Mag.times q7 q21 _ _ (@Tropic.Mag.strong q7 q21 _ q28 q8 _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q105 q108 q37) 64000))
                                                  have q219 := Tropic.spot_intro q7 q21 18 (Tropic.Step.cost q7 (hnatCast (SAM.Clock.q (meter p G)))) 516283 rfl rfl
                                                  have q220 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
                                                  have q221 := Tropic.Mag.marked _ _ _ _ _ q219 (Tropic.Mag.rightMark _ _ _ _ q220)
                                                  have q222 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q21 _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q109) 500) _ (Tropic.Mag.times _ _ _ _ q221 64000)
                                                  have q223 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q38) _ q222
                                                  have q224 := Tropic.Step.cost_lb q7 (hnatCast (SAM.Clock.q (meter p G)))
                                                  have q225 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
                                                  have q226 := Tropic.Mag.weak _ _ _ q28 _ _ q105 _ _ q219 q224 (Tropic.Step.cmp_z _ _ _ _ q108) q225
                                                  have q227 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))) _ q127
                                                  have q228 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q226 64000) _ q227
                                                  have q231 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q15) (@Track.link p G _))
                                                  have q234 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q122)
                                                  have q236 := fun (q229 : ¬Tropic.Cmp q7 q28 (Nbar p) q15) => have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) q229 :);
                                                    have q232 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 7))) q230 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 6))) (Tropic.Lin.ofGood _ _ _
                                                    (Nbar p) _ _ _ q115 q231) :); have q233 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ _ _ (@Tropic.Lin.radd q7 q21 _ _ q115 q15 _
                                                    (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) _ _ q112 (@Tropic.Op.subRow q7 _ q15))) _ q232 :);
                                                    (Tropic.Lin.finish q7 q21 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 516283 8)) q112 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 6))
                                                       (Tropic.Pack.spot (Nat.pow 516283 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 7)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 6))))) q233 0 (@Tropic.checked q7 q21 _ 516283 rfl rfl) q234 :)
                                                  have q237 := Tropic.Mag.weak _ _ _ _ _ _ q112 _ _ (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) (Classical.byContradiction q236) (Tropic.Step.cmp_link _ q28 _ _ q123 q126) q225
                                                  have q240 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q17) (@Track.A_rule p))
                                                  have q244 := fun (q238 : ¬Tropic.Cmp q7 q28 (Abar p) q17) => have q239 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) q238 :);
                                                    have q241 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 12))) q239 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 11))) (Tropic.Lin.ofGood _ _ _
                                                    (Abar p) _ _ _ q147 q240) :); have q242 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ _ _ (@Tropic.Lin.radd q7 q21 _ _ q147 q17 _
                                                    (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ _ q29 (@Tropic.Op.subRow q7 _ q17))) _ q241 :);
                                                    (Tropic.Lin.finish q7 q21 true (Abar p) true (Tropic.Pack.spot (Nat.pow 516283 13)) q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 11))
                                                       (Tropic.Pack.spot (Nat.pow 516283 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 12)))
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 11))))) q242 0 (@Tropic.checked q7 q21 _ 516283 rfl rfl) q209 :)
                                                  have q249 := Tropic.spot_intro q7 q21 19 (Scale.v G) 516283 rfl rfl
                                                  have q250 := Tropic.spot_intro q7 q21 20 (Tropic.Step.cost q7 (Scale.v G)) 516283 rfl rfl
                                                  have q251 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
                                                  have q252 := Tropic.Mag.weak _ _ _ q28 _ _ q249 _ _ q250 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q251) q225
                                                  have q253 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q21 _ _ _ (@Tropic.spot_intro q7 q21 20 _ 516283 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ q220)) _ q252
                                                  have q254 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ q38) _ q253
                                                  have q255 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 516283 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 20))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 20)) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 516283 19))))))) 516283 rfl rfl
                                                  have q256 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q249 q251 q37 _ q254 q255
                                                  have q271 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 _ _ q42 q16 _ (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) q2 _
                                                    (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) (@Tropic.Op.subRow q7 q2 q16)))
                                                  have q273 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 q16) (@Track.rows_rule p))
                                                  have q276 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q208)
                                                  have q278 := fun (q275 : Tropic.Good q7 true true q16) => Tropic.Step.cmp_link _ q28 _ _ q276 q135 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q16 63 rfl) (@Tropic.Step.sign_zero q7 q16
                                                    (@Tropic.Step.pow_even q7 _ q16 32 rfl) q275))
                                                  have q280 := fun (q270 : ¬Tropic.Cmp q7 q28 q16 q2) => have q272 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q270 :);
                                                    have q274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))) q272 (Tropic.Pack.spot (Nat.pow 516283 9)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q42 q273) :);
                                                    (Tropic.Lin.finish q7 q21 true q16 true (Tropic.Pack.spot (Nat.pow 516283 10)) (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 9)) (Tropic.Pack.spot (Nat.pow 516283 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))) (Tropic.Pack.spot (Nat.pow 516283 9)))) (Tropic.Lin.plus _ _ _ _ _ q271 _ q274) 0
                                                       (@Tropic.checked q7 q21 _ 516283 rfl rfl) q278 :)
                                                  have q283 := fun (q281 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ q28 _ _ q276 q135 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q16 63 rfl) q281)
                                                  have q284 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q280) q283
                                                  have q287 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 0)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 2))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 1))))))) 516283 rfl rfl
                                                  have q289 := fun (q1 : ¬q3 ≤ q4) => have q50 := (fun (q47 : Tropic.Good q7 false false q14) => have q49 := (@Iff.mpr (q10 ≤ q48) (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 q10 q13)
                                                    (Tropic.Step.of_zero _ _ true q47) :); (q1 (Iff.mpr (@RTrop.le G q3 q4) q49) :) :); have q69 := (fun (q67 : Tropic.Good q7 true true q14) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4)
                                                    (@Iff.mpr _ _ (Tropic.Op.leSub q7 q10 q13) q67)) :); have q71 := (fun (q66 : ¬Tropic.Promo q7 true q14 q10) => Tropic.Lin.finish q7 q21 true q14 true (Tropic.Pack.spot (Nat.pow 516283 3))
                                                    (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 3)) (Tropic.Pack.spot
                                                    (Nat.pow 516283 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 2))) (Tropic.Pack.spot
                                                    (Nat.pow 516283 5)))) (@Tropic.Lin.plus q7 q21 _ q14 _ (@Tropic.Lin.ofZero q7 q21 _ q14 _ (Tropic.Lin.rzNeg _ _ _ q22)) _ (@Tropic.Lin.plus q7 q21 _ q14 _
                                                    (@Tropic.Lin.ofNotPromo q7 q21 q14 _ q10 _ (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl) q66) _ q25)) 0 (@Tropic.checked q7 q21 _ 516283 rfl rfl) q69 :);
                                                    have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q73 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl) _ _
                                                    (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) (@Scale.R.mod G q3) (Tropic.Step.cmp_link _ q28 _ _ q72 q50) (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q84 := (fun
                                                    (q82 : ¬Tropic.Good q7 true false q14) => q1 (@Iff.mpr _ _ (@RTrop.le G q3 q4) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q10 q13) (@Tropic.Step.sign_cover q7 q14 q82))) :);
                                                    have q85 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) (Classical.byContradiction q84) :); have q183 := (Tropic.Lin.plus _ _ _ _ _
                                                    (@Tropic.Lin.ofZero q7 q21 _ q13 _ q24) (Tropic.Pack.spot (Nat.pow 516283 3)) q85 :); have q191 := (fun (q188 : q10 = q48) => have q189 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _
                                                    (@Tropic.Op.eqSub q7 q10 q13) q188) :); have q190 := (@Iff.mpr (q10 ≤ q48) (Tropic.Good q7 true true q14) (Tropic.Op.leSub q7 q10 q13) q189 :); (q1 (Iff.mpr
                                                    (@RTrop.le G q3 q4) q190) :) :); have q192 := (Tropic.Op.impApp _ _ (@Scale.R.gap G q3 q4) (Iff.mpr (@Iff.refl _) q191) :); have q194 := (fun (q187 : ¬Tropic.Cmp q7 (Scale.v G) q8 q14) =>
                                                    @Iff.mp _ (¬¬Grow (Scale.v G) 1 (q10 - q48)) (@Iff.refl _) q192 (@Iff.mpr _ _ (@Iff.refl _) q187) :); have q195 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) (Classical.byContradiction q194) q37 (Tropic.Mag.rootMark q7 (Scale.v G)) :);
                                                    have q258 := (fun (q27 : Tropic.Cmp q7 q28 q14 q2) => have q52 := (fun (q46 : Tropic.Good q7 true true q2) => have q51 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (Rows p)) q46 :);
                                                    (Tropic.Step.cmp_link _ _ _ _ q27 q50 q51 :) :); have q54 := (fun (q40 : ¬Tropic.Cmp q7 q28 q2 q16) => have q41 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) q40 :); have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 10))) q41 (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 516283 9))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q42 q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q2 _ (@Tropic.Lin.radd q7 q21 _ _
                                                    (@Tropic.spot_intro q7 q21 9 _ 516283 rfl rfl) q16 _ (@Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) q2 _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl)
                                                    (@Tropic.Op.subRow q7 q2 q16))) _ q44 :); (Tropic.Lin.finish q7 q21 true q2 true (Tropic.Pack.spot (Nat.pow 516283 1)) (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 9)) (Tropic.Pack.spot (Nat.pow 516283 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 9))))) q45 0
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) q52 :) :); have q56 := (fun (q39 : Tropic.Good q7 false false (Abar p)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54)
                                                    (Tropic.Step.cmp_link _ _ _ _ q27 q50) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 _ q16 63 rfl) q39) :); have q77 := (Tropic.Mag.ofPow _ _ _ _ q29 _ _
                                                    (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) _ rfl q56 :); have q78 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q77) 33 :); have q111 := (Tropic.Mag.plus _ _ _ _
                                                    (Tropic.Mag.times _ _ _ _ q110 1000) _ (@Tropic.Mag.plus q7 q21 q28 _ (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.strong q7 q21 q28 q28 q8 _
                                                    (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q105 q108 q37) 127999) _ (@Tropic.Mag.ofUnit q7 q21 q28 _ q77)) :); have q196 := (Tropic.Mag.weak _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q27 q50 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q199 := (fun
                                                    (q33 : Tropic.Cmp q7 q28 (Abar p) q18) => have q57 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 15 q19 516283 rfl rfl) _ rfl
                                                    (Tropic.Step.cmp_link _ _ _ _ q33 q56) :); have q58 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q57) :); have q60 := (Tropic.Mag.times _ _ _ _ q58 64 :);
                                                    have q63 := (fun (q61 : Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ _ _ _ q33 q56 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 32 rfl) q61) :);
                                                    have q64 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q21 15 q19 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) _ rfl q63 :); have q65 := (Tropic.Mag.ofUnit _ _
                                                    (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q64) :); have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q65 32) _ (Tropic.Mag.times _ _ _ _ q73 32) :);
                                                    have q75 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q60) _ q74 :); have q90 := (fun (q88 : Tropic.Good q7 true true q13) => Tropic.Step.cmp_link _ _ _ _ q33 q56
                                                    (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 32 rfl) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q19 q13 1 rfl) (@Tropic.Step.sign_zero q7 q13
                                                    (Tropic.Step.pow_even q7 q19 q13 1 rfl) q88))) :); have q92 := (fun (q80 : ¬Tropic.Cmp q7 q28 q13 q10) => have q81 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl) q80 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 2))) q81 (Tropic.Pack.spot
                                                    (Nat.pow 516283 3)) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q13 _ (Tropic.Lin.rzNeg _ _ _ q22)) _ q86 :); (Tropic.Lin.finish q7 q21 true q13 true
                                                    (Tropic.Pack.spot (Nat.pow 516283 5)) (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 516283 3)) (Tropic.Pack.spot (Nat.pow 516283 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 2))) (Tropic.Pack.spot (Nat.pow 516283 3)))) q87 0 (@Tropic.checked q7 q21 _ 516283 rfl rfl) q90 :) :); have q95 := (fun (q93 : Tropic.Good q7 false false q13) =>
                                                    Tropic.Step.cmp_link _ _ _ _ q33 q56 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q18 q19 32 rfl) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q19 q13 1 rfl) q93)) :);
                                                    have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl) (Classical.byContradiction q92) q95
                                                    (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q97 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q96 32) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.times q7 q21 _ _
                                                    (@Tropic.Mag.weak q7 q21 _ q28 q2 _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q16 _ (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) (Classical.byContradiction q54)
                                                    (Tropic.Step.cmp_link _ _ _ _ q27 q50) (Tropic.Mag.twoMark q7 (Scale.v G))) 33) _ (@Tropic.Mag.times q7 q21 _ _ (@Tropic.Mag.weak q7 q21 _ q28 _ _ q29 q18 _
                                                    (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q33 q56 (Tropic.Mag.twoMark q7 (Scale.v G))) 2112)) :); have q100 := (fun (q34 : ¬Tropic.Cmp q7 (Scale.v G) q2 q8) =>
                                                    have q76 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q34 q37 :);
                                                    have q79 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q76 32) _ q78 :); have q98 := (Tropic.Mag.plus _ _ _ _ q75 _ (Tropic.Mag.plus _ _ _ _ q79 _ q97) :);
                                                    have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q34 q37 _ q98
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) :); (Tropic.Mag.finish _ _ q99 :) :); have q101 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q100) :);
                                                    have q102 := (@Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) q101 :); have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.plus q7 q21 q28 _
                                                    (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.ofUnit q7 q21 q28 _ (Tropic.Mag.negUnit _ _ _ q57)) 2) _ (@Tropic.Mag.ofUnit q7 q21 q28 _ (Tropic.Mag.negUnit _ _ _ q64))) :);
                                                    have q179 := (fun (q104 : Tropic.Cmp q7 q28 q13 q2) => have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) _ _
                                                    (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q104 q95 (Tropic.Mag.rootMark q7 q28) :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.plus q7 q21 q28 _
                                                    (@Tropic.Mag.weak q7 q21 q28 q28 q2 _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q16 _ (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) (Classical.byContradiction q54)
                                                    (Tropic.Step.cmp_link _ _ _ _ q27 q50) (Tropic.Mag.rootMark q7 q28)) _ (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.weak q7 q21 q28 q28 _ _ q29 q18 _
                                                    (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q33 q56 (Tropic.Mag.rootMark q7 q28)) 64)) :); have q143 := (fun (q132 : Tropic.Promo q7 true q17 q18) =>
                                                    have q136 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q132) q135
                                                    (Tropic.Mag.rootMark q7 q28) :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.weak q7 q21 q28 q28 q15 _
                                                    (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) _ _ q112 q123 q126 (@Tropic.Mag.rootMark q7 q28)) 1000) _ (Tropic.Mag.times _ _ _ _ q136 2) :); have q138 := (Tropic.Mag.plus _ _ _ _
                                                    (Tropic.Mag.times _ _ _ _ q128 2) _ q137 :); have q141 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q111) _ (Tropic.Mag.plus _ _ _ _ q138 _ q140) :);
                                                    have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q105 q108 q37 _ q141 (@Tropic.checked q7 q21 _ 516283 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q142 :) :); have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ _
                                                    (Tropic.Lin.ofZero _ _ true q17 _ q131) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 14))) q144 :); have q154 := (fun (q129 : ¬Tropic.Promo q7 true q17 q20) =>
                                                    have q146 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) q129 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 17))) q146 (Tropic.Pack.spot (Nat.pow 516283 11)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q147 q148) :); (Tropic.Lin.finish q7 q21 true q17 true (Tropic.Pack.spot
                                                    (Nat.pow 516283 12)) (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 516283 17)) (Tropic.Pack.spot (Nat.pow 516283 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 516283 11)) (Tropic.Pack.spot (Nat.pow 516283 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 17))) (Tropic.Pack.spot (Nat.pow 516283 11)))) (Tropic.Lin.plus _ _ _ _ _ q145 _ q149) 0
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) q152 :) :); have q155 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154) :); have q156 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                    (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) q155 q135 (Tropic.Mag.rootMark q7 q28) :); have q157 := (Tropic.Mag.plus _ _ _ _
                                                    (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.weak q7 q21 q28 q28 q15 _ (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) _ _ q112 q123 q126 (@Tropic.Mag.rootMark q7 q28)) 1000) _
                                                    (Tropic.Mag.times _ _ _ _ q156 2) :); have q158 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q128 2) _ q157 :); have q165 := (fun (q160 : Tropic.Promo q7 false q20 q18) =>
                                                    have q161 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.weak q7 q21 q28 q28 _ _ q29 q18 _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q33 q56
                                                    (Tropic.Mag.rootMark q7 q28)) 64) _ (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.weak q7 q21 q28 q28 q20 _ (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) q18 _
                                                    (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) (@Tropic.Step.promo_cmp q7 q20 q18 _ q160) (@Tropic.Step.cmp_link q7 q28 q17 q20 q155 q135) (Tropic.Mag.rootMark q7 q28)) 2) :);
                                                    have q162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q21 q28 _ q139 _ (@Tropic.Mag.weak q7 q21 q28 q28 q2 _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q16 _
                                                    (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_link _ _ _ _ q27 q50) (Tropic.Mag.rootMark q7 q28))) _ q161 :);
                                                    have q163 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q111) _ (Tropic.Mag.plus _ _ _ _ q158 _ q162) :); have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q105 q108 q37 _ q163 (@Tropic.checked q7 q21 _ 516283 rfl rfl) :); (Tropic.Mag.finish _ _ q164 :) :);
                                                    have q166 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q165 :); have q169 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q154) :);
                                                    have q171 := (fun (q159 : ¬Tropic.Promo q7 true q20 (Abar p)) => have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 516283 14)) q166 (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 13))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q29 q159) :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ q20 _
                                                    (@Tropic.Lin.rzNeg q7 q21 _ q130)) _ q167 :); (Tropic.Lin.finish q7 q21 true q20 true (Tropic.Pack.spot (Nat.pow 516283 17)) (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl)
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 17)) (Tropic.Pack.spot (Nat.pow 516283 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13))))) q168 0
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) q169 :) :); have q172 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q171) :); have q173 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                    (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) _ _ q29 q172 (Tropic.Step.cmp_link _ q28 _ _ q155 q135) (Tropic.Mag.rootMark q7 q28) :); have q174 := (Tropic.Mag.plus _ _ _ _
                                                    (@Tropic.Mag.times q7 q21 q28 _ (@Tropic.Mag.weak q7 q21 q28 q28 _ _ q29 q18 _ (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q33 q56 (Tropic.Mag.rootMark q7 q28)) 66) _
                                                    (Tropic.Mag.times _ _ _ _ q173 2) :); have q175 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q21 q28 _ q139 _ (@Tropic.Mag.weak q7 q21 q28 q28 q2 _
                                                    (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q16 _ (Tropic.spot_intro q7 q21 10 q16 516283 rfl rfl) (Classical.byContradiction q54) (Tropic.Step.cmp_link _ _ _ _ q27 q50)
                                                    (Tropic.Mag.rootMark q7 q28))) _ q174 :); have q176 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q107 _ q111) _ (Tropic.Mag.plus _ _ _ _ q158 _ q175) :);
                                                    have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q105 q108 q37 _ q176 q177 :); (Tropic.Mag.finish _ _ q178 :) :);
                                                    have q180 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q179 :); have q185 := (fun (q103 : ¬Tropic.Promo q7 false q13 q11) =>
                                                    have q181 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 4 q11 516283 rfl rfl) q103 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 516283 1))) q180 (Tropic.Pack.spot (Nat.pow 516283 4)) q181 :); (Tropic.Lin.finish q7 q21 true q13 true (Tropic.Pack.spot (Nat.pow 516283 5))
                                                    (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 516283 3)) (Tropic.Pack.spot (Nat.pow 516283 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 516283 4)) (Tropic.Pack.spot (Nat.pow 516283 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1)))))) (Tropic.Pack.spot (Nat.pow 516283 3)))
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))) (Tropic.Pack.spot (Nat.pow 516283 4)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q182) 0
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) q90 :) :); have q186 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q185) :); have q197 := (Tropic.Mag.plus _ _ _ _
                                                    (Tropic.Mag.plus _ _ _ _ q195 _ q196) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.strong q7 q21 _ q28 q2 _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q13 _
                                                    (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) q179 (Tropic.Step.cmp_link _ _ _ _ q27 q50)) _ (@Tropic.Mag.weak q7 q21 _ q28 q13 _ (Tropic.spot_intro q7 q21 5 q13 516283 rfl rfl) q11 _
                                                    (Tropic.spot_intro q7 q21 4 q11 516283 rfl rfl) q186 q95 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q21 4 q11 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) q102 (Tropic.Step.cmp_link _ q28 _ _ q186 q95) _ q197
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) :); (Tropic.Mag.finish _ _ q198 :) :); have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) q199 :); have q211 := (fun (q32 : ¬Tropic.Promo q7 true (Abar p) q20) => have q201 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) q32 :); have q202 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 14))) q200 (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 516283 17))) q201 :); have q203 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q21 _ _ _ (@Tropic.Lin.radd q7 q21 q20 _
                                                    (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) q18 _ (@Tropic.spot_intro q7 q21 14 q18 516283 rfl rfl) _ _ q29 (@Tropic.Op.subRow q7 _ q18))) _ q202 :); (Tropic.Lin.finish q7 q21 true
                                                    (Abar p) true (Tropic.Pack.spot (Nat.pow 516283 13)) q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 17)) (Tropic.Pack.spot
                                                    (Nat.pow 516283 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 14))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 516283 17))))) q203 0 (@Tropic.checked q7 q21 _ 516283 rfl rfl) q209 :) :); have q212 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q211) :);
                                                    have q214 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (Tropic.Mag.negUnit _ _ _ q127)) _ (@Tropic.Mag.times q7 q21 _ _
                                                    (@Tropic.Mag.weak q7 q21 _ q28 q15 _ (Tropic.spot_intro q7 q21 7 q15 516283 rfl rfl) _ _ q112 q123 q126 (Tropic.Mag.twoMark q7 (Scale.v G))) 500)) _ (@Tropic.Mag.plus q7 q21 _ _
                                                    (@Tropic.Mag.weak q7 q21 _ q28 _ _ q29 q20 _ (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) q212 q56 (Tropic.Mag.twoMark q7 (Scale.v G))) _ (@Tropic.Mag.weak q7 q21 _ q28 q17 _
                                                    (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl) _ _ q29 (@Tropic.Step.promo_cmp q7 q17 _ _ (Classical.byContradiction q208)) q135 (Tropic.Mag.twoMark q7 (Scale.v G)))) :);
                                                    have q216 := (fun (q31 : ¬Tropic.Cmp q7 (Scale.v G) q8 q20) => have q215 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 17 q20 516283 rfl rfl) _ _
                                                    (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) q31 (Tropic.Step.cmp_link _ q28 _ _ q212 q56) _ (Tropic.Mag.plus _ _ _ _ q213 _ q214) (@Tropic.checked q7 q21 _ 516283 rfl rfl) :);
                                                    (Tropic.Mag.finish _ _ q215 :) :); have q218 := (fun (q30 : Tropic.Cmp q7 (Scale.v G) (Abar p) q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q20) (@Iff.refl _) (@Tropic.Op.impApp _ _
                                                    (@Scale.res_approx G _) q30) (Classical.byContradiction q216) :); have q245 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q7 q21 12 q17 516283 rfl rfl)
                                                    (Classical.byContradiction q244) q56 q225 :); have q246 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q237 500) _ q245 :); have q247 := (Tropic.Mag.plus _ _ _ _ q223 _
                                                    (Tropic.Mag.plus _ _ _ _ q228 _ q246) :); have q248 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _ q29 q218 q37 _ q247
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q248 q256) :) :); have q259 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                    (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q258 :); have q263 := (fun (q12 : ¬Tropic.Promo q7 false q14 q11) => have q260 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                    (Tropic.spot_intro q7 q21 4 q11 516283 rfl rfl) q12 :); have q261 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1))) q259 (Tropic.Pack.spot
                                                    (Nat.pow 516283 4)) q260 :); (Tropic.Lin.finish q7 q21 true q14 true (Tropic.Pack.spot (Nat.pow 516283 3)) (@Tropic.spot_intro q7 _ 3 q14 516283 rfl rfl) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 3)) (Tropic.Pack.spot (Nat.pow 516283 5))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 516283 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 516283 4)) (Tropic.Pack.spot (Nat.pow 516283 2)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1)))))) (Tropic.Pack.spot (Nat.pow 516283 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 516283 1)))
                                                    (Tropic.Pack.spot (Nat.pow 516283 4)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q261) 0 (@Tropic.checked q7 q21 _ 516283 rfl rfl) q69 :) :); have q264 := (Tropic.Step.promo_cmp _ _ _ _
                                                    (Classical.byContradiction q263) :); have q266 := (fun (q9 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) => have q265 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                    (@Tropic.spot_intro q7 _ 4 q11 516283 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q8 516283 rfl rfl) q9 (Tropic.Step.cmp_link _ q28 _ _ q264 q50) _ (@Tropic.Mag.plus q7 q21 _ _ q195 _
                                                    (@Tropic.Mag.weak q7 q21 _ q28 q14 _ (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) q11 _ (Tropic.spot_intro q7 q21 4 q11 516283 rfl rfl) q264 q50 (Tropic.Mag.twoMark q7 (Scale.v G))))
                                                    (@Tropic.checked q7 q21 _ 516283 rfl rfl) :); (Tropic.Mag.finish _ _ q265 :) :); have q268 := (fun (q5 : Tropic.Cmp q7 (Scale.v G) q2 q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11)
                                                    (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q5) (Classical.byContradiction q266) :); have q269 := (Tropic.Mag.weak _ _ _ q28 _ _
                                                    (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 2 q10 516283 rfl rfl) q72 q50 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q285 := (Tropic.Mag.strong _ _
                                                    (Scale.v G) _ _ _ (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q14 516283 rfl rfl) q258 q284 :); have q286 := (Tropic.Mag.plus _ _ _ _ q73 _
                                                    (Tropic.Mag.plus _ _ _ _ q269 _ q285) :); have q288 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q8 516283 rfl rfl) _ _
                                                    (Tropic.spot_intro q7 q21 1 q2 516283 rfl rfl) q268 q37 _ q286 q287 :); (Tropic.Mag.finish _ _ q288 :)
                                                  exact Classical.byContradiction q289)
  obtain ⟨s,e⟩ := h (a.rig f) (a.laser f) (cols_rate f) (a.harness f) (a.harness_inj f).ker
    b bh b2
  refine ⟨s,(a.verse_bound ..).trans (e.trans ?_)⟩
  unfold b
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast (Rows p)
   let q3 := Scale.res G (Abar p)
   let q4 := Scale.res G q2 * gap p G 99 + q3 ^ 33 * dim (Sub.obj (X a f))
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Tropic.Step.one q7
   let q10 := Scale.R.val q3
   let q11 := Abar p - q10
   let q13 := Nbar p ^ 500
   let q14 : (NSA.Obj.El (fixed ℝ)) := hnatCast (SAM.Clock.q (meter p G)) ^ 128
   let q15 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (q3 ^ 99))
   let q16 := q10 ^ 99
   let q17 := Tropic.Op.inv q7 q16
   let q18 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (q3 ^ 50))
   let q19 := q10 ^ 50
   let q20 := Tropic.Op.inv q7 q19
   let q21 := q10 ^ 25
   let q22 := Tropic.Op.inv q7 q21
   let q23 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (q3 ^ 62))
   let q24 := q10 ^ 62
   let q25 := Tropic.Op.inv q7 q24
   let q26 := Scale.R.val (dim (Sub.obj (X a f)))
   let q27 := Scale.R.val (q3 ^ 33) * q26
   let q28 := Scale.R.val (Scale.res G q2)
   let q29 := q28 * Scale.R.val (gap p G 99)
   let q30 := q2 - q28
   let q31 := @Tropic.Basis.mk q7 (nat_lit 6450161) (@Tropic.fork q7 (nat_lit 18) (Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => Abar p) (Tropic.fork q7 2 (fun h => hnatCast (SAM.Clock.q
     (meter p G))) fun h => q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (hnatCast (SAM.Clock.q (meter p G)))) fun h => Nbar p) (Tropic.fork q7 6 (fun h => q13) (Tropic.fork q7 7 (fun h => Scale.v G) fun h =>
     Tropic.Step.cost q7 (Scale.v G))))) (Tropic.fork q7 13 (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q11) fun h => q10) (Tropic.fork q7 11 (fun h => Tropic.Op.sub q7 (Abar p) q13) (Tropic.fork q7 12 (fun h => Tropic.Op.sub q7
     (Nbar p) q14) fun h => q15))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => q17) fun h => q18) (Tropic.fork q7 16 (fun h => q20) (Tropic.fork q7 17 (fun h => q19) fun h => q21))))) (@Tropic.fork q7 (nat_lit 27) (Tropic.fork q7 22
     (Tropic.fork q7 20 (Tropic.fork q7 19 (fun h => q22) fun h => q23) (Tropic.fork q7 21 (fun h => q25) fun h => Tropic.Op.sub q7 q26 q23)) (Tropic.fork q7 24 (Tropic.fork q7 23 (fun h => q26) fun h => q10 ^ 33) (Tropic.fork q7 25
     (fun h => q27) (Tropic.fork q7 26 (fun h => q24) fun h => q29)))) (@Tropic.fork q7 (nat_lit 32) (@Tropic.fork q7 (nat_lit 29) (Tropic.fork q7 28 (fun h => Scale.R.val (Scale.res G q2 * gap p G 99) + Scale.R.val (q3 ^ 33 * dim (Sub.obj
     (X a f)))) fun h => Scale.R.val q4 + Scale.R.val (gap p G 50)) (@Tropic.fork q7 (nat_lit 30) (fun (x42 : ℕ) => @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val
     (q3 ^ 25))) (@Tropic.fork q7 (nat_lit 31) (fun (x42 : ℕ) => @Tropic.Op.sub q7 (Scale.R.val q4 + Scale.R.val (gap p G 50)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1)
     (Scale.R.val (q3 ^ 25)))) (fun h => Tropic.Op.sub q7 q2 (Abar p ^ 64))))) (Tropic.fork q7 34 (Tropic.fork q7 33 (fun h => Abar p ^ 64) fun h => q2) (Tropic.fork q7 35 (fun h => q16) (Tropic.fork q7 36 (fun h => q28) fun h => q30))))))
   have q32 := Tropic.spot_intro q7 q31 1 (Abar p) 6450161 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q31 9 q11 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) _ _ q32 (Tropic.Op.subRow q7 (Abar p) q10)
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 11 _ 6450161 rfl rfl) q13 _ (@Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) _ _ q32 (@Tropic.Op.subRow q7 _ q13))
   have q35 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   let q40 := Tropic.Step.two q7
   have q41 := Tropic.Lin.ofZero _ _ false q28 _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 q30 _ (Tropic.spot_intro q7 q31 37 q30 6450161 rfl rfl) q28 _ (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) q2 _
     (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) (@Tropic.Op.subRow q7 q2 q28)))
   have q43 := Tropic.spot_intro q7 q31 5 (Nbar p) 6450161 rfl rfl
   have q49 := Tropic.spot_intro q7 q31 2 (hnatCast (SAM.Clock.q (meter p G))) 6450161 rfl rfl
   have q52 := fun (q50 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q50)
   have q53 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl)
   have q54 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q53) 1600000
   have q57 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 12 _ 6450161 rfl rfl) q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43
     (@Tropic.Op.subRow q7 _ q14)))
   have q58 := Tropic.spot_intro q7 q31 12 (Tropic.Op.sub q7 (Nbar p) q14) 6450161 rfl rfl
   have q59 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@Track.link p G _))
   have q63 := fun (q61 : Tropic.Good q7 true true q14) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 127 rfl)
     (@Tropic.Step.sign_zero q7 q14 (@Tropic.Step.pow_even q7 _ q14 64 rfl) q61))
   have q65 := fun (q56 : ¬Tropic.Promo q7 true q14 (Nbar p)) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q56) (Tropic.Pack.spot
     (Nat.pow 6450161 12)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q58 q59) :); (Tropic.Lin.finish q7 q31 true q14 true (Tropic.Pack.spot (Nat.pow 6450161 3)) (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 12)) (Tropic.Pack.spot (Nat.pow 6450161 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                              (Nat.pow 6450161 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 5))) (Tropic.Pack.spot (Nat.pow 6450161 12))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q63 :)
   have q66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65)
   have q69 := fun (q67 : Tropic.Good q7 false false q14) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q14 127 rfl) q67)
   have q71 := fun (q55 : Tropic.Good q7 false false q13) => Tropic.Step.cmp_link _ q40 _ _ q66 q69 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q13 499 rfl) q55)
   have q85 := @Iff.mp _ (¬Tropic.Cmp q7 q40 (hnatCast (SAM.Clock.q (meter p G))) q8) (@Iff.refl _) (@And.right _ _ (@SAM.Clock.q_trigger G _))
   have q86 := Tropic.Mag.ofPow _ _ _ _ q49 _ _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q85)
   have q87 := Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q86)
   have q90 := Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q7 q31 _ (@Tropic.Mag.ofPow q7 q31 _ _ q43 q13 _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) 500 rfl (@Tropic.Step.cmp_link q7 q40 q14 _ q66 q69)))
   have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q90 25) _ (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.weak q7 q31 q40 q40 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 q66 q69
     (@Tropic.Mag.rootMark q7 q40)) 12500)
   have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.strong q7 q31 q40 q40 q8 _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52) 1599999) _ q91
   have q94 := Tropic.Op.scaleMul _ _ _ q18 _ _ (Tropic.Op.divRow q7 q8 q19) (Tropic.Op.oneRow q7)
   have q95 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) _ _ q94
   have q96 := Tropic.Lin.ofZero _ _ true q18 _ (Tropic.Lin.rzNeg _ _ _ q95)
   have q101 := Iff.mpr (Tropic.Step.inv_good q7 q19 q20 rfl true false) (Tropic.Step.pow_even q7 q10 q19 25 rfl)
   have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q7 q31 _ _ (@Tropic.spot_intro q7 q31 30 _ 6450161 rfl rfl) q22 _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) 1 1 (@Tropic.Op.scaleMul q7 q8 q22 _ 1 1
     (@Tropic.Op.divRow q7 q8 q21) (Tropic.Op.oneRow q7))) _ (@Tropic.Lin.rzNeg q7 q31 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 31 _ 6450161 rfl rfl) _ _ (@Tropic.spot_intro q7 q31 30 _ 6450161 rfl rfl) _ _
     (@Tropic.spot_intro q7 q31 29 _ 6450161 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q31 _ (@Tropic.Lin.radd q7 q31 q29 _ (@Tropic.spot_intro q7 q31 27 q29 6450161 rfl rfl) q27 _ (@Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) _ _
     (@Tropic.spot_intro q7 q31 28 _ 6450161 rfl rfl) rfl) _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 28 _ 6450161 rfl rfl) q18 _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) _ _
     (@Tropic.spot_intro q7 q31 29 _ 6450161 rfl rfl) rfl)) _ q117
   have q120 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q53) 640000
   have q129 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q53) 256000
   have q130 := Tropic.spot_intro q7 q31 24 (q10 ^ 33 :) 6450161 rfl rfl
   have q154 := Tropic.Op.scaleMul _ _ _ q23 _ _ (Tropic.Op.divRow q7 q8 q24) (Tropic.Op.oneRow q7)
   have q155 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) _ _ q154
   have q156 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzNeg _ _ _ q155)
   have q161 := Iff.mpr (Tropic.Step.inv_good q7 q24 q25 rfl true false) (Tropic.Step.pow_even q7 q10 q24 31 rfl)
   have q180 := Tropic.spot_intro q7 q31 22 (Tropic.Op.sub q7 q26 q23) 6450161 rfl rfl
   have q181 := @Iff.mp (q26 ≤ Scale.R.val (gap p G 62)) (Tropic.Good q7 true true (Tropic.Op.sub q7 q26 q23)) (Tropic.Op.leSub q7 q26 q23) (@Iff.mp _ _ (@RTrop.le G _ _) (@input_dim G kx C p V a f _))
   have q185 := @Iff.mp _ (Tropic.Good q7 true false q26) (@RTrop.le G 0 (dim (Sub.obj (X a f)))) (@dim_nonneg G kx C (Sub.obj (X a f)))
   have q217 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 16)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 16)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15))) 1))) 6450161 rfl rfl
   have q258 := Tropic.spot_intro q7 q31 33 (Abar p ^ 64 :) 6450161 rfl rfl
   have q261 := Tropic.spot_intro q7 q31 32 (Tropic.Op.sub q7 q2 (Abar p ^ 64) :) 6450161 rfl rfl
   have q262 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q2 _) (@Track.rows_rule p))
   have q279 := Tropic.Op.scaleMul _ _ _ q15 _ _ (Tropic.Op.divRow q7 q8 q16) (Tropic.Op.oneRow q7)
   have q280 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q31 13 q15 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 14 q17 6450161 rfl rfl) _ _ q279
   have q281 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzNeg _ _ _ q280)
   have q290 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 14)) 1)))) (Tropic.Pack.spot (Nat.pow 6450161 13))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 14)) 1))) 6450161 rfl rfl
   have q305 := Tropic.spot_intro q7 q31 11 (Tropic.Op.sub q7 (Abar p) q13) 6450161 rfl rfl
   have q306 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Abar p) q13)) (Tropic.Op.eqSub q7 (Abar p) q13) (Track.A_rule p)
   have q341 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 21)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 21)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20))) 1))) 6450161 rfl rfl
   have q389 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 0)) 1600000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 10)) 50) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 17))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 17)) (Tropic.Pack.spot (Nat.pow 6450161 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 10)) 25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 18)) (Tropic.Pack.spot (Nat.pow 6450161 19))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 3))))) 12500)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 0)))) 1599999) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 5)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 6))))) 25) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 3)))) 12500)))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 6)))) 25) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 16))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 19))))))))) 6450161 rfl rfl
   have q395 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q305 (Tropic.Step.of_zero _ _ false q306)
   have q399 := fun (q397 : Tropic.Good q7 true true q13) => Tropic.Step.cmp_link _ q40 _ _ q66 q69 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 _ q13 499 rfl) (@Tropic.Step.sign_zero q7 q13 (@Tropic.Step.pow_even q7 _ q13 250 rfl) q397))
   have q403 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q53) 63999
   have q404 := Tropic.Mag.plus _ _ _ _ q403 _ (@Tropic.Mag.plus q7 q31 _ _ (@Tropic.Mag.times q7 q31 _ _ (@Tropic.Mag.ofUnit q7 q31 _ _ (Tropic.Mag.negUnit _ _ _ q86)) 500) _ (@Tropic.Mag.times q7 q31 _ _
     (@Tropic.Mag.strong q7 q31 _ q40 q8 _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52) 64000))
   have q405 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q7 q31 _ (@Tropic.Mag.ofPow q7 q31 _ _ q43 q13 _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) 500 rfl (@Tropic.Step.cmp_link q7 q40 q14 _ q66 q69)))
   have q413 := Tropic.spot_intro q7 q31 4 (Tropic.Step.cost q7 (hnatCast (SAM.Clock.q (meter p G)))) 6450161 rfl rfl
   have q414 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
   have q415 := Tropic.Mag.marked _ _ _ _ _ q413 (Tropic.Mag.rightMark _ _ _ _ q414)
   have q416 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 _ _ (@Tropic.Mag.ofUnit q7 q31 _ _ q86) 500) _ (Tropic.Mag.times _ _ _ _ q415 64000)
   have q417 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 _ _ q53) _ q416
   have q418 := Tropic.Step.cost_lb q7 (hnatCast (SAM.Clock.q (meter p G)))
   have q419 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G))))
   have q420 := Tropic.Mag.weak _ _ _ q40 _ _ q49 _ _ q413 q418 (Tropic.Step.cmp_z _ _ _ _ q85) q419
   have q421 := Tropic.Mag.ofPow _ _ _ _ q43 _ _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) _ rfl (Tropic.Step.cmp_link _ q40 _ _ q66 q69)
   have q422 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Scale.v G) (hnatCast (SAM.Clock.q (meter p G)))) _ q421
   have q423 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q420 64000) _ q422
   have q426 := Tropic.spot_intro q7 q31 7 (Scale.v G) 6450161 rfl rfl
   have q427 := Tropic.spot_intro q7 q31 8 (Tropic.Step.cost q7 (Scale.v G)) 6450161 rfl rfl
   have q428 := @Iff.mp _ (¬Tropic.Cmp q7 (hnatCast (SAM.Clock.q (meter p G))) (Scale.v G) q8) (@Iff.refl _) (@And.left _ _ (@SAM.Clock.q_trigger G _))
   have q429 := Tropic.Mag.weak _ _ _ q40 _ _ q426 _ _ q427 (Tropic.Step.cost_lb q7 (Scale.v G)) (Tropic.Step.cmp_z _ _ _ _ q428) q419
   have q430 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q31 _ _ _ (@Tropic.spot_intro q7 q31 8 _ 6450161 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ q414)) _ q429
   have q431 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 _ _ q53) _ q430
   have q432 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 7))))))) 6450161 rfl rfl
   have q433 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q426 q428 q52 _ q431 q432
   have q437 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ q14) (@Track.link p G _))
   have q440 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q65)
   have q449 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q53)
   have q487 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 11)) (Tropic.Pack.spot (Nat.pow 6450161 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 6)) (Tropic.Pack.spot (Nat.pow 6450161 11)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 1)) 1))) 6450161 rfl rfl
   have q496 := fun (q491 : ¬Tropic.Cmp q7 q40 (Nbar p) q14) => have q492 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) q491 :); have q493 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 3))) q492 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 12))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q58 q437) :); have q494 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ _ _
     (@Tropic.Lin.radd q7 q31 _ _ q58 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 (@Tropic.Op.subRow q7 _ q14))) _ q493 :);
     (Tropic.Lin.finish q7 q31 true (Nbar p) true (Tropic.Pack.spot (Nat.pow 6450161 5)) q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 12)) (Tropic.Pack.spot (Nat.pow 6450161 3)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 12))))) q494 0
        (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q440 :)
   have q497 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) (Classical.byContradiction q496) (Tropic.Step.cmp_link _ q40 _ _ q66 q69) q419
   have q500 := Tropic.checked q7 q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6450161 0)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 2)) 128) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 3)))) 500) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 4))) 64000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 2)))) 64000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 5)) 500) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6450161 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 1)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 5)))) 500))))) 6450161 rfl rfl
   have q503 := fun (q1 : ¬q4 + gap p G 50 ≤ gap p G 25) => have q233 := (fun (q231 : (@Not (@Tropic.Good q7 true false (@Tropic.Op.sub q7 (Scale.R.val q4 + Scale.R.val (gap p G 50)) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ))
     (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val (q3 ^ 25))))) :)) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 _ _) (@Tropic.Step.sign_cover q7 _ q231))) :);
     have q234 := (Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q7 q31 31 _ 6450161 rfl rfl) (Classical.byContradiction q233) :); have q470 := (fun (q36 : Tropic.Promo q7 true q13 q10) =>
     have q131 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 :); have q132 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) _ _ q130 _ rfl q131 :); have q135 := (fun
     (q133 : Tropic.Good q7 false false q22) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q21 24 rfl) (@Iff.mp _ _
     (@Tropic.Step.inv_good q7 q21 q22 rfl _ _) q133)) :); have q140 := (fun (q138 : Tropic.Good q7 false false q21) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q7 q10 q21 24 rfl) q138) :); have q141 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) rfl q140 :);
     have q142 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q21 _ (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) 25 rfl q131)) _
     (Tropic.Mag.ofUnit _ _ q40 _ q141) :); have q143 := (Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q7 q31 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q24 _
     (@Tropic.spot_intro q7 q31 26 q24 6450161 rfl rfl) 62 rfl q131)) :); have q144 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _ q87 2000) _ q143 :); have q148 := (fun (q146 : Tropic.Good q7 false false q24) =>
     Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q24 61 rfl) q146) :); have q149 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 26 q24 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) rfl q148 :); have q150 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q149) :); have q151 := (Tropic.Mag.plus _ _ _ _ q150 _ (@Tropic.Mag.times q7 q31 q40 _
     (@Tropic.Mag.strong q7 q31 q40 q40 q8 _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52) 255999) :); have q152 := (Tropic.Mag.plus _ _ _ _ q151 _ (@Tropic.Mag.plus q7 q31 q40 _ (@Tropic.Mag.times q7 q31 q40 _ q90 4) _
     (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.weak q7 q31 q40 q40 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 q66 q69 (Tropic.Mag.rootMark q7 q40)) 2000)) :); have q165 := (fun (q160 : Tropic.Good q7 true true q25) =>
     have q162 := (Iff.mp (Tropic.Step.inv_good q7 q24 q25 rfl false false) (Tropic.Step.sign_zero _ _ q161 q160) :); have q163 := (@Iff.mp (Tropic.Good q7 false false q24) (Tropic.Good q7 false false q10)
     (Tropic.Step.pow_zero_link q7 q10 q24 61 rfl) q162 :); (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 q163 :) :); have q167 := (fun (q159 : ¬Tropic.Promo q7 true q25 q23) =>
     Tropic.Lin.finish q7 q31 true q25 true (Tropic.Pack.spot (Nat.pow 6450161 21)) (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 20)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 21)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20)))) (@Tropic.Lin.plus q7 q31 _ q25 _ (@Tropic.Lin.ofZero q7 q31 _ q25 _ q155) _
     (@Tropic.Lin.ofNotPromo q7 q31 q25 _ q23 _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) q159)) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q165 :); have q168 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q167) :);
     have q170 := (fun (q153 : ¬Tropic.Cmp q7 q40 q23 q25) => have q157 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) q153 :); have q158 := (Tropic.Lin.plus _ _ _ _ _ q156 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 21))) q157 :); (Tropic.Lin.finish q7 q31 true q23 true (Tropic.Pack.spot (Nat.pow 6450161 20)) (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 21)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 21)))) q158 0
     (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q168 :) :); have q171 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q167) :); have q174 := (fun (q172 : Tropic.Good q7 false false q25) => Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q10 q24 61 rfl) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q24 q25 rfl false false) q172)) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_link _ q40 _ _ q171 q174) (Tropic.Mag.rootMark q7 q40) :);
     have q176 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.weak q7 q31 q40 q40 q13 _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (Tropic.Mag.rootMark q7 q40)) 4) _ q175 :); have q197 := (fun (q128 : Tropic.Cmp q7 q40 q22 q27) => have q136 := (Tropic.Mag.ofMul _ _ _ _ q130 _ _
     (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q128 q135) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q132) _
     (Tropic.Mag.ofUnit _ _ q40 _ q136) :); have q145 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q137) _ (Tropic.Mag.plus _ _ _ _ q142 _ q144) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) q128 q135 (Tropic.Mag.rootMark q7 q40) :); have q187 := (fun (q184 : Tropic.Good q7 true true q26) =>
     have q186 := (Tropic.Step.prod_right q7 (q10 ^ 33 :) q26 q27 rfl (Tropic.Step.sign_zero _ _ q185 q184) :); (Tropic.Step.cmp_link _ _ _ _ q128 q135 q186 :) :); have q189 := (fun (q178 : ¬Tropic.Cmp q7 q40 q26 q23) =>
     have q179 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) q178 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20))) q179 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 22))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q180 q181) :); have q183 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q26 _ (@Tropic.Lin.radd q7 q31 _ _
     (@Tropic.spot_intro q7 q31 22 _ 6450161 rfl rfl) q23 _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) q26 _ (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) (@Tropic.Op.subRow q7 q26 q23))) _ q182 :);
     (Tropic.Lin.finish q7 q31 true q26 true (Tropic.Pack.spot (Nat.pow 6450161 23)) (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 22))
     (Tropic.Pack.spot (Nat.pow 6450161 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 22))))) q183 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q187 :) :); have q192 := (fun (q190 : Tropic.Good q7 false false q26) => have q191 := (Tropic.Step.prod_right q7 (q10 ^ 33 :) q26 q27 rfl q190 :);
     (Tropic.Step.cmp_link _ _ _ _ q128 q135 q191 :) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) (Classical.byContradiction q189) q192
     (Tropic.Mag.rootMark q7 q40) :); have q194 := (Tropic.Mag.plus _ _ _ _ q176 _ (Tropic.Mag.plus _ _ _ _ q177 _ q193) :); have q195 := (Tropic.Mag.plus _ _ _ _ q145 _ (Tropic.Mag.plus _ _ _ _ q152 _ q194) :);
     have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52 _ q195 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ q196 :) :);
     have q198 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) q197 :); have q202 := (fun (q200 : Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q10 q19 49 rfl) q200) :); have q203 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 17 q19 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) rfl q202 :); have q204 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q203) :); have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 q40 _
     (@Tropic.Mag.negUnit q7 q31 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q19 _ (Tropic.spot_intro q7 q31 17 q19 6450161 rfl rfl) 50 rfl q131))) _ q204 :); have q206 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q54 _ q205) _ (@Tropic.Mag.plus q7 q31 q40 _ (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q21 _
     (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) 25 rfl q131)) _ (@Tropic.Mag.plus q7 q31 q40 _ (Tropic.Mag.ofUnit _ _ q40 _ q141) _ (Tropic.Mag.times _ _ _ _ q87 12500))) :); have q211 := (fun (q209 : Tropic.Good q7 true true q20) =>
     Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q10 q19 49 rfl) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q19 q20 rfl false false)
     (@Tropic.Step.sign_zero q7 q20 q101 q209))) :); have q213 := (fun (q208 : ¬Tropic.Promo q7 true q20 q18) => Tropic.Lin.finish q7 q31 true q20 true (Tropic.Pack.spot (Nat.pow 6450161 16))
     (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 16)) 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15)))) (@Tropic.Lin.plus q7 q31 _ q20 _ (@Tropic.Lin.ofZero q7 q31 _ q20 _ q95) _ (@Tropic.Lin.ofNotPromo q7 q31 q20 _ q18 _
     (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) q208)) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q211 :); have q214 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q213) :); have q219 := (fun
     (q207 : ¬Tropic.Cmp q7 q40 q18 q20) => have q215 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) q207 :); have q216 := (Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 16))) q215 :); (Tropic.Lin.finish q7 q31 true q18 true (Tropic.Pack.spot (Nat.pow 6450161 15)) (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6450161 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 16)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 16)))) q216 0 q217 q214 :) :);
     have q220 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q213) :); have q223 := (fun (q221 : Tropic.Good q7 false false q20) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _
     (Tropic.Step.pow_zero_link q7 q10 q19 49 rfl) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q19 q20 rfl false false) q221)) :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) (Classical.byContradiction q219) (Tropic.Step.cmp_link _ q40 _ _ q220 q223) (Tropic.Mag.rootMark q7 q40) :); have q229 := (fun (q199 : Tropic.Cmp q7 q40 q22 q18) =>
     have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) q199 q135 (Tropic.Mag.rootMark q7 q40) :); have q226 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.weak q7 q31 q40 q40 q13 _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q36) q71
     (Tropic.Mag.rootMark q7 q40)) 25) _ (Tropic.Mag.plus _ _ _ _ q224 _ q225) :); have q227 := (Tropic.Mag.plus _ _ _ _ q206 _ (Tropic.Mag.plus _ _ _ _ q92 _ q226) :); have q228 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52 _ q227 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ q228 :) :); have q230 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) q229 :); have q235 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15))) q230 (Tropic.Pack.spot (Nat.pow 6450161 31)) q234 :);
     have q236 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 25))) q198 _ q235 :); have q242 := (fun (q240 : ¬Tropic.Good q7 true false q17) => Tropic.Step.promo_sign _ _ _ _ q36 (@Iff.mp _ _
     (@Tropic.Step.pow_odd q7 q10 q16 49 rfl _) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q16 q17 rfl _ _) (@Tropic.Step.sign_cover q7 q17 q240))) :); have q243 := (Iff.mp (Tropic.Step.inv_good q7 q16 q17 rfl true false)
     (Classical.byContradiction q242) :); have q244 := (Iff.mp (Tropic.Step.pow_odd q7 q10 q16 49 rfl false) q243 :); have q245 := (Iff.mpr (Tropic.Step.pow_odd q7 q10 q21 12 rfl false) q244 :); have q246 := (Iff.mpr
     (Tropic.Step.inv_good q7 q21 q22 rfl true false) q245 :); have q250 := (fun (q239 : Tropic.Good q7 true true q22) => have q247 := (Iff.mp (Tropic.Step.inv_good q7 q21 q22 rfl false false) (Tropic.Step.sign_zero _ _ q246 q239) :);
     have q248 := (@Iff.mp (Tropic.Good q7 false false q21) (Tropic.Good q7 false false q10) (Tropic.Step.pow_zero_link q7 q10 q21 24 rfl) q247 :); (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 q248 :) :);
     have q252 := (fun (q127 : ¬Tropic.Cmp q7 q40 q22 q29) => have q237 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 27 q29 6450161 rfl rfl) q127 :); have q238 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q22 _ q118) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 27))) q237 :); (Tropic.Lin.finish q7 q31 true q22 true (Tropic.Pack.spot (Nat.pow 6450161 19))
     (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 27)) (Tropic.Pack.spot
     (Nat.pow 6450161 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 28)) (Tropic.Pack.spot (Nat.pow 6450161 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 19)) 1))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 31)) (Tropic.Pack.spot (Nat.pow 6450161 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 29))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15))) (Tropic.Pack.spot (Nat.pow 6450161 31)))))
     (Tropic.Lin.plus _ _ _ _ _ q238 _ q236) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q250 :) :); have q253 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q135 :); have q254 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 13 q15 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 27 q29 6450161 rfl rfl) rfl q253 :); have q268 := (fun (q266 : Tropic.Good q7 false false q28) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q252) q135 (Tropic.Step.prod_left q7 q28 q15 q29 rfl q266) :); have q287 := (fun (q285 : Tropic.Good q7 false false q17) => Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q16 98 rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q7 q16 q17 rfl _ _) q285)) :); have q292 := (fun (q284 : ¬Tropic.Cmp q7 q40 q17 q15) =>
     have q288 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 13 q15 6450161 rfl rfl) q284 :); have q289 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q17 _ (Tropic.Lin.rzNeg _ _ _ q280))
     (Tropic.Pack.spot (Nat.pow 6450161 13)) q288 :); (Tropic.Lin.finish q7 q31 false q17 false (Tropic.Pack.spot (Nat.pow 6450161 14)) (Tropic.spot_intro q7 q31 14 q17 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 14)) 1)))) (Tropic.Pack.spot (Nat.pow 6450161 13))) q289 0 q290 q287 :) :);
     have q293 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q292) q287 :); have q295 := (fun (q278 : ¬Tropic.Cmp q7 q40 q15 q17) => have q282 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q31 14 q17 6450161 rfl rfl) q278 :); have q283 := (Tropic.Lin.plus _ _ _ _ _ q281 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 14))) q282 :); (Tropic.Lin.finish q7 q31 false q15 true (Tropic.Pack.spot
     (Nat.pow 6450161 13)) (Tropic.spot_intro q7 q31 13 q15 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6450161 14)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 14)))) q283 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q293 :) :); have q296 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 13 q15 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 14 q17 6450161 rfl rfl) (Classical.byContradiction q295) q293 (Tropic.Mag.rootMark q7 q40) :); have q442 := (fun (q42 : Tropic.Cmp q7 q40 q28 q2) =>
     have q270 := (fun (q265 : Tropic.Good q7 true true q2) => have q269 := (Tropic.Step.sign_zero q7 q2 (trop_hnatCast (Rows p)) q265 :); (Tropic.Step.cmp_link _ _ _ _ q42 q268 q269 :) :); have q272 := (fun (q260 : (¬Tropic.Cmp q7 q40 q2
     (Abar p ^ 64) :)) => have q263 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 33))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q258 q260) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 32)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q261 q262) :); have q264 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q2 _ (@Tropic.Lin.radd q7 q31 _ _ (@Tropic.spot_intro q7 q31 32 _ 6450161 rfl rfl) _ _ q258 q2 _
     (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) (@Tropic.Op.subRow q7 q2 _))) _ q263 :); (Tropic.Lin.finish q7 q31 true q2 true (Tropic.Pack.spot (Nat.pow 6450161 34)) (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 32)) (Tropic.Pack.spot (Nat.pow 6450161 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 34)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 32))))) q264 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q270 :) :); have q274 := (fun (q259 : Tropic.Good q7 false false (Abar p)) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q272) (Tropic.Step.cmp_link _ _ _ _ q42 q268) (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q7 _ _ 63 rfl) q259) :); have q275 := (Tropic.Mag.ofUnit _ _ q40 _
     (Tropic.Mag.ofPow _ _ _ _ q32 _ _ q258 _ rfl q274) :); have q276 := (Tropic.Mag.plus _ _ _ _ q275 _ (@Tropic.Mag.times q7 q31 q40 _ q90 10) :); have q277 := (Tropic.Mag.plus _ _ _ _ q276 _ (@Tropic.Mag.plus q7 q31 q40 _
     (@Tropic.Mag.weak q7 q31 q40 q40 q28 _ (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) q2 _ (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) q42 q268 (Tropic.Mag.rootMark q7 q40)) _ (@Tropic.Mag.times q7 q31 q40 _
     (@Tropic.Mag.weak q7 q31 q40 q40 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 q66 q69 (Tropic.Mag.rootMark q7 q40)) 5000)) :); have q302 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) _ _ q258 (Classical.byContradiction q272) (Tropic.Step.cmp_link _ _ _ _ q42 q268) (Tropic.Mag.rootMark q7 q40) :); have q310 := (fun (q303 : ¬Tropic.Cmp q7 q40 (Abar p) q13) =>
     have q304 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q303 :); have q307 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6450161 6)) q304 (Tropic.Pack.spot (Nat.pow 6450161 11))
     (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q305 q306) :); have q308 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ _ _ q34) _ q307 :); (Tropic.Lin.finish q7 q31 false (Abar p) false (Tropic.Pack.spot (Nat.pow 6450161 1)) q32
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 11)) (Tropic.Pack.spot (Nat.pow 6450161 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 1))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 6450161 6)) (Tropic.Pack.spot (Nat.pow 6450161 11)))) q308 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q274 :) :); have q311 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _
     (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) (Classical.byContradiction q310) q274 (Tropic.Mag.rootMark q7 q40) :); have q312 := (Tropic.Mag.plus _ _ _ _ q302 _ (Tropic.Mag.times _ _ _ _ q311 64) :); have q391 := (fun
     (q48 : Tropic.Promo q7 true q13 q10) => have q72 := (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 :); have q73 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 17 q19 6450161 rfl rfl) _ rfl q72 :); have q74 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q73) :); have q77 := (fun (q75 : Tropic.Good q7 false false q19) => Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q19 49 rfl) q75) :); have q78 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 17 q19 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) rfl q77 :); have q79 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q78) :); have q80 := (Tropic.Mag.plus _ _ _ _ q54 _ (Tropic.Mag.plus _ _ _ _ q74 _ q79) :);
     have q83 := (fun (q81 : Tropic.Good q7 false false q21) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q21 24 rfl) q81) :);
     have q84 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) rfl q83 :); have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q40 _ q84) _
     (Tropic.Mag.times _ _ _ _ q87 12500) :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q21 _
     (@Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) 25 rfl q72)) _ q88 :); have q105 := (fun (q100 : Tropic.Good q7 true true q20) => have q102 := (Iff.mp (Tropic.Step.inv_good q7 q19 q20 rfl false false)
     (Tropic.Step.sign_zero _ _ q101 q100) :); have q103 := (@Iff.mp (Tropic.Good q7 false false q19) (Tropic.Good q7 false false q10) (Tropic.Step.pow_zero_link q7 q10 q19 49 rfl) q102 :); (Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q48) q71 q103 :) :); have q107 := (fun (q99 : ¬Tropic.Promo q7 true q20 q18) => Tropic.Lin.finish q7 q31 true q20 true (Tropic.Pack.spot (Nat.pow 6450161 16))
     (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 16)) 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15)))) (@Tropic.Lin.plus q7 q31 _ q20 _ (@Tropic.Lin.ofZero q7 q31 _ q20 _ q95) _ (@Tropic.Lin.ofNotPromo q7 q31 q20 _ q18 _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) q99)) 0
     (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q105 :); have q108 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q107) :); have q110 := (fun (q93 : ¬Tropic.Cmp q7 q40 q18 q20) =>
     have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) q93 :); have q98 := (Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 16))) q97 :);
     (Tropic.Lin.finish q7 q31 true q18 true (Tropic.Pack.spot (Nat.pow 6450161 15)) (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 6450161 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 16)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 16)))) q98 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q108 :) :);
     have q111 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q107) :); have q114 := (fun (q112 : Tropic.Good q7 false false q20) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _
     (Tropic.Step.pow_zero_link q7 q10 q19 49 rfl) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q19 q20 rfl false false) q112)) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 16 q20 6450161 rfl rfl) (Classical.byContradiction q110) (Tropic.Step.cmp_link _ q40 _ _ q111 q114) (Tropic.Mag.rootMark q7 q40) :); have q121 := (Tropic.Mag.ofUnit _ _ q40 _ (@Tropic.Mag.negUnit q7 q31 _
     (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q16 _ (@Tropic.spot_intro q7 q31 35 q16 6450161 rfl rfl) 99 rfl q72)) :); have q124 := (fun (q122 : Tropic.Good q7 false false q16) =>
     Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q7 q10 q16 98 rfl) q122) :); have q125 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 35 q16 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 14 q17 6450161 rfl rfl) rfl q124 :); have q126 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q125) :); have q255 := (Tropic.Mag.plus _ _ _ _ q126 _ (Tropic.Mag.ofUnit _ _ q40 _ q254) :);
     have q256 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q120 _ q121) _ q255 :); have q257 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q31 q40 _ (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofPow q7 q31 q10 _
     (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q21 _ (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) 25 rfl q72)) _ (Tropic.Mag.ofUnit _ _ q40 _ q84)) _ (@Tropic.Mag.plus q7 q31 q40 _ (@Tropic.Mag.times q7 q31 q40 _ q87 5000) _
     (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.strong q7 q31 q40 q40 q8 _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52) 639999)) :); have q297 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _
     (@Tropic.Mag.weak q7 q31 q40 q40 q13 _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (Tropic.Mag.rootMark q7 q40)) 74) _ q296 :);
     have q300 := (fun (q298 : Tropic.Good q7 false false q22) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q10 q21 24 rfl) (@Iff.mp _ _
     (Tropic.Step.inv_good q7 q21 q22 rfl false false) q298)) :); have q316 := (fun (q119 : Tropic.Cmp q7 q40 q22 q29) => have q301 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 27 q29 6450161 rfl rfl) q119 q300 (Tropic.Mag.rootMark q7 q40) :); have q313 := (Tropic.Mag.plus _ _ _ _ q297 _ (Tropic.Mag.plus _ _ _ _ q301 _ q312) :); have q314 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q256 _ q257) _ (Tropic.Mag.plus _ _ _ _ q277 _ q313) :); have q315 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52 _ q314
     (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ q315 :) :); have q317 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 27 q29 6450161 rfl rfl) q316 :); have q318 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q22 _ q118) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 27))) q317 :); have q321 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _ q87 2000) _ (@Tropic.Mag.ofUnit q7 q31 q40 _
     (@Tropic.Mag.negUnit q7 q31 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q24 _ (Tropic.spot_intro q7 q31 26 q24 6450161 rfl rfl) 62 rfl q72))) :); have q322 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q7 q31 q40 _ (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q21 _ (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) 25 rfl q72)) _
     (Tropic.Mag.ofUnit _ _ q40 _ q84)) _ q321 :); have q326 := (fun (q324 : Tropic.Good q7 false false q24) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _
     (Tropic.Step.pow_zero_link q7 q10 q24 61 rfl) q324) :); have q327 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q7 q31 26 q24 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) rfl q326 :);
     have q328 := (Tropic.Mag.ofUnit _ _ q40 _ (Tropic.Mag.negUnit _ _ _ q327) :); have q329 := (Tropic.Mag.plus _ _ _ _ q328 _ (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.strong q7 q31 q40 q40 q8 _
     (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52) 255999) :); have q330 := (Tropic.Mag.plus _ _ _ _ q329 _ (@Tropic.Mag.plus q7 q31 q40 _ (@Tropic.Mag.times q7 q31 q40 _ q90 4) _ (@Tropic.Mag.times q7 q31 q40 _
     (@Tropic.Mag.weak q7 q31 q40 q40 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 q66 q69 (Tropic.Mag.rootMark q7 q40)) 2000)) :); have q335 := (fun (q333 : Tropic.Good q7 true true q25) => Tropic.Step.cmp_link _ q40 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q10 q24 61 rfl) (@Iff.mp _ _ (Tropic.Step.inv_good q7 q24 q25 rfl false false) (@Tropic.Step.sign_zero q7 q25 q161 q333))) :); have q337 := (fun
     (q332 : ¬Tropic.Promo q7 true q25 q23) => Tropic.Lin.finish q7 q31 true q25 true (Tropic.Pack.spot (Nat.pow 6450161 21)) (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6450161 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 21)) 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20)))) (@Tropic.Lin.plus q7 q31 _ q25 _
     (@Tropic.Lin.ofZero q7 q31 _ q25 _ q155) _ (@Tropic.Lin.ofNotPromo q7 q31 q25 _ q23 _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) q332)) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q335 :);
     have q338 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q337) :); have q343 := (fun (q331 : ¬Tropic.Cmp q7 q40 q23 q25) => have q339 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl) q331 :); have q340 := (Tropic.Lin.plus _ _ _ _ _ q156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 21))) q339 :); (Tropic.Lin.finish q7 q31 true q23 true (Tropic.Pack.spot
     (Nat.pow 6450161 20)) (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 6450161 21)) 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 21)))) q340 0 q341 q338 :) :); have q344 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q337) :); have q347 := (fun
     (q345 : Tropic.Good q7 false false q25) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Iff.mp _ _ (Tropic.Step.pow_zero_link q7 q10 q24 61 rfl) (@Iff.mp _ _
     (Tropic.Step.inv_good q7 q24 q25 rfl false false) q345)) :); have q348 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 21 q25 6450161 rfl rfl)
     (Classical.byContradiction q343) (Tropic.Step.cmp_link _ q40 _ _ q344 q347) (Tropic.Mag.rootMark q7 q40) :); have q349 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.weak q7 q31 q40 q40 q13 _
     (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (Tropic.Mag.rootMark q7 q40)) 4) _ q348 :); have q367 := (fun
     (q319 : Tropic.Cmp q7 q40 q22 q27) => have q320 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) _ _ q130 33 rfl q72)) _
     (@Tropic.Mag.ofUnit q7 q31 q40 _ (@Tropic.Mag.ofMul q7 q31 _ _ q130 q26 _ (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) q27 _ (Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) rfl
     (@Tropic.Step.cmp_link q7 q40 q22 q27 q319 q300))) :); have q323 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q129 _ q320) _ q322 :); have q350 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) q319 q300 (Tropic.Mag.rootMark q7 q40) :); have q357 := (fun (q355 : Tropic.Good q7 true true q26) =>
     have q356 := (Tropic.Step.prod_right q7 (q10 ^ 33 :) q26 q27 rfl (Tropic.Step.sign_zero _ _ q185 q355) :); (Tropic.Step.cmp_link _ _ _ _ q319 q300 q356 :) :); have q359 := (fun (q351 : ¬Tropic.Cmp q7 q40 q26 q23) =>
     have q352 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) q351 :); have q353 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20))) q352 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 22))) (Tropic.Lin.ofGood _ _ _ q26 _ _ _ q180 q181) :); have q354 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ q26 _ (@Tropic.Lin.radd q7 q31 _ _ q180 q23 _
     (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) q26 _ (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) (@Tropic.Op.subRow q7 q26 q23))) _ q353 :); (Tropic.Lin.finish q7 q31 true q26 true (Tropic.Pack.spot (Nat.pow 6450161 23))
     (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 22)) (Tropic.Pack.spot (Nat.pow 6450161 20))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 23)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 22))))) q354 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q357 :) :);
     have q362 := (fun (q360 : Tropic.Good q7 false false q26) => have q361 := (Tropic.Step.prod_right q7 (q10 ^ 33 :) q26 q27 rfl q360 :); (Tropic.Step.cmp_link _ _ _ _ q319 q300 q361 :) :); have q363 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 23 q26 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 20 q23 6450161 rfl rfl) (Classical.byContradiction q359) q362 (Tropic.Mag.rootMark q7 q40) :); have q364 := (Tropic.Mag.plus _ _ _ _ q349 _
     (Tropic.Mag.plus _ _ _ _ q350 _ q363) :); have q365 := (Tropic.Mag.plus _ _ _ _ q323 _ (Tropic.Mag.plus _ _ _ _ q330 _ q364) :); have q366 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52 _ q365 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ q366 :) :); have q368 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q7 q31 25 q27 6450161 rfl rfl) q367 :); have q375 := (fun (q373 : ¬Tropic.Good q7 true false q17) => Tropic.Step.promo_sign _ _ _ _ q48 (@Iff.mp _ _ (@Tropic.Step.pow_odd q7 q10 q16 49 rfl _) (@Iff.mp _ _
     (@Tropic.Step.inv_good q7 q16 q17 rfl _ _) (@Tropic.Step.sign_cover q7 q17 q373))) :); have q376 := (Iff.mp (Tropic.Step.inv_good q7 q16 q17 rfl true false) (Classical.byContradiction q375) :); have q377 := (Iff.mp
     (Tropic.Step.pow_odd q7 q10 q16 49 rfl false) q376 :); have q378 := (Iff.mpr (Tropic.Step.pow_odd q7 q10 q21 12 rfl false) q377 :); have q379 := (Iff.mpr (Tropic.Step.inv_good q7 q21 q22 rfl true false) q378 :); have q383 := (fun
     (q372 : Tropic.Good q7 true true q22) => have q380 := (Iff.mp (Tropic.Step.inv_good q7 q21 q22 rfl false false) (Tropic.Step.sign_zero _ _ q379 q372) :); have q381 := (@Iff.mp (Tropic.Good q7 false false q21)
     (Tropic.Good q7 false false q10) (Tropic.Step.pow_zero_link q7 q10 q21 24 rfl) q380 :); (Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q48) q71 q381 :) :); have q385 := (fun (q116 : ¬Tropic.Cmp q7 q40 q22 q18) =>
     have q369 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) q116 :); have q370 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15))) q369 (Tropic.Pack.spot
     (Nat.pow 6450161 31)) q234 :); have q371 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 25))) q368 _ q370 :); (Tropic.Lin.finish q7 q31 true q22 true (Tropic.Pack.spot (Nat.pow 6450161 19))
     (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 27)) (Tropic.Pack.spot
     (Nat.pow 6450161 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 28)) (Tropic.Pack.spot (Nat.pow 6450161 15))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 6450161 19)) 1))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 31)) (Tropic.Pack.spot (Nat.pow 6450161 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 29))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 15))) (Tropic.Pack.spot (Nat.pow 6450161 31)))))
     (Tropic.Lin.plus _ _ _ _ _ q318 _ q371) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q383 :) :); have q386 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 15 q18 6450161 rfl rfl) (Classical.byContradiction q385) q300 (Tropic.Mag.rootMark q7 q40) :); have q387 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 q40 _ (@Tropic.Mag.weak q7 q31 q40 q40 q13 _
     (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q48) q71 (@Tropic.Mag.rootMark q7 q40)) 25) _ (Tropic.Mag.plus _ _ _ _ q115 _ q386) :);
     have q388 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q89) _ (Tropic.Mag.plus _ _ _ _ q92 _ q387) :); have q390 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q49 q85 q52 _ q388 q389 :); (Tropic.Mag.finish _ _ q390 :) :); have q392 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q391 :);
     have q393 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 10))) q392 :); have q401 := (fun (q47 : ¬Tropic.Promo q7 true q13 q11) => have q394 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 9 q11 6450161 rfl rfl) q47 :); have q396 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 9))) q394 (Tropic.Pack.spot (Nat.pow 6450161 11)) q395 :);
     (Tropic.Lin.finish q7 q31 true q13 true (Tropic.Pack.spot (Nat.pow 6450161 6)) (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 6450161 9)) (Tropic.Pack.spot (Nat.pow 6450161 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 11)) (Tropic.Pack.spot
     (Nat.pow 6450161 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 9)))
     (Tropic.Pack.spot (Nat.pow 6450161 11)))) (Tropic.Lin.plus _ _ _ _ _ q393 _ q396) 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q399 :) :); have q402 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q401) :);
     have q406 := (Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 9 q11 6450161 rfl rfl) q402 q71 (Tropic.Mag.twoMark q7 (Scale.v G)) :); have q407 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q7 q31 _ _ (@Tropic.Mag.weak q7 q31 _ q40 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 q66 q69 (@Tropic.Mag.twoMark q7 _)) 500) _ q406 :); have q408 := (Tropic.Mag.plus _ _ _ _ q404 _
     (Tropic.Mag.plus _ _ _ _ q405 _ q407) :); have q410 := (fun (q46 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) => have q409 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 9 q11 6450161 rfl rfl) _ _
     (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) q46 (Tropic.Step.cmp_link _ q40 _ _ q402 q71) _ q408 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ q409 :) :); have q412 := (fun (q45 : Tropic.Cmp q7 (Scale.v G)
     (Abar p) q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G _) q45) (Classical.byContradiction q410) :); have q435 := (fun (q44 : Tropic.Cmp q7 q40 (Nbar p) q14) =>
     have q424 := (Tropic.Mag.plus _ _ _ _ q423 _ (@Tropic.Mag.plus q7 q31 _ _ (@Tropic.Mag.weak q7 q31 _ q40 _ _ q32 q13 _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) (Classical.byContradiction q310) q274 q419) _
     (@Tropic.Mag.times q7 q31 _ _ (@Tropic.Mag.weak q7 q31 _ q40 _ _ q43 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) q44 (Tropic.Step.cmp_link _ q40 _ _ q66 q69) q419) 500)) :); have q425 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q32 q412 q52 _ (Tropic.Mag.plus _ _ _ _ q417 _ q424) (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q425 q433) :) :);
     have q436 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) q435 :); have q438 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 3))) q436 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 12))) (Tropic.Lin.ofGood _ _ _ (Nbar p) _ _ _ q58 q437) :); have q439 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ _ _ (@Tropic.Lin.radd q7 q31 _ _
     (@Tropic.spot_intro q7 q31 12 _ 6450161 rfl rfl) q14 _ (@Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 (@Tropic.Op.subRow q7 _ q14))) _ q438 :); (Tropic.Lin.finish q7 q31 true (Nbar p) true (Tropic.Pack.spot
     (Nat.pow 6450161 5)) q43 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 12)) (Tropic.Pack.spot (Nat.pow 6450161 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 5)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 12))))) q439 0 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q440 :) :); have q443 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) q442 :); have q447 := (fun (q39 : ¬Tropic.Cmp q7 q40 q28 q30) => have q444 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q31 37 q30 6450161 rfl rfl) q39 :);
     have q445 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 34))) q443 (Tropic.Pack.spot (Nat.pow 6450161 37)) q444 :); (Tropic.Lin.finish q7 q31 false q28 true (Tropic.Pack.spot (Nat.pow 6450161 36))
     (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 37)) (Tropic.Pack.spot (Nat.pow 6450161 36))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 34))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 34))) (Tropic.Pack.spot (Nat.pow 6450161 37)))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q445) 0
     (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q268 :) :); have q448 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q447) q268 :); have q450 := (Tropic.Mag.ofUnit _ _ (Scale.v G) _ (@Tropic.Mag.negUnit q7 q31 _
     (@Tropic.Mag.ofPow q7 q31 q10 _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q16 _ (Tropic.spot_intro q7 q31 35 q16 6450161 rfl rfl) 99 rfl q131)) :); have q451 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q449 223) _
     (Tropic.Mag.times _ _ _ _ q450 25) :); have q452 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 18 q21 6450161 rfl rfl) _ rfl q131 :); have q453 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q452) 99 :); have q454 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ (Scale.v G) _ q141) 99 :); have q455 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q31 _ _
     (@Tropic.Mag.ofUnit q7 q31 _ _ q254) 99) _ (Tropic.Mag.plus _ _ _ _ q453 _ q454) :); have q457 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 13 q15 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl)
     (@Scale.R.mod G (1 / q3 ^ 99 :)) q293 (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q461 := (fun (q459 : Tropic.Good q7 false false q16) => Tropic.Step.cmp_link _ q40 _ _ (Tropic.Step.promo_cmp _ _ _ _ q36) q71 (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q7 q10 q16 98 rfl) q459) :); have q462 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q31 35 q16 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) (@Scale.R.mod G (q3 ^ 99 :)) q461
     (Tropic.Mag.rootMark q7 (Scale.v G)) :); have q463 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q462 25) _ (@Tropic.Mag.plus q7 q31 _ _ (@Tropic.Mag.times q7 q31 _ _ (@Tropic.Mag.weak q7 q31 _ q40 q28 _
     (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) q30 _ (Tropic.spot_intro q7 q31 37 q30 6450161 rfl rfl) (Classical.byContradiction q447) q268 (Tropic.Mag.twoMark q7 (Scale.v G))) 99) _ (@Tropic.Mag.times q7 q31 _ _
     (@Tropic.Mag.weak q7 q31 _ q40 q22 _ (Tropic.spot_intro q7 q31 19 q22 6450161 rfl rfl) q29 _ (Tropic.spot_intro q7 q31 27 q29 6450161 rfl rfl) (Classical.byContradiction q252) q135 (Tropic.Mag.twoMark q7 (Scale.v G))) 99)) :);
     have q466 := (fun (q38 : ¬Tropic.Cmp q7 (Scale.v G) q8 q30) => have q456 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q7 q31 37 q30 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) q38 q448 :);
     have q458 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q456 98) _ (Tropic.Mag.times _ _ _ _ q457 99) :); have q464 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q451 _ q455) _ (Tropic.Mag.plus _ _ _ _ q458 _ q463) :);
     have q465 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 37 q30 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) q38 q448 _ q464 (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :);
     (Tropic.Mag.finish _ _ q465 :) :); have q468 := (fun (q37 : Tropic.Cmp q7 (Scale.v G) q2 q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q30) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx G q2) q37)
     (Classical.byContradiction q466) :); have q469 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) q468 q52 _ (@Tropic.Mag.plus q7 q31 _ _
     (@Tropic.Mag.weak q7 q31 _ _ q28 _ (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) q8 _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) (@Scale.R.mod G _) q268 (Tropic.Mag.rootMark q7 (Scale.v G))) _
     (@Tropic.Mag.strong q7 q31 _ q40 q2 _ (Tropic.spot_intro q7 q31 34 q2 6450161 rfl rfl) q28 _ (Tropic.spot_intro q7 q31 36 q28 6450161 rfl rfl) q442 (@Tropic.Step.cmp_z q7 _ q2 q8 q468))) (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :);
     (Tropic.Mag.finish _ _ q469 :) :); have q471 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 10 q10 6450161 rfl rfl) q470 :); have q472 := (Tropic.Lin.plus _ _ _ _ _ q35 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 6450161 10))) q471 :); have q476 := (fun (q12 : ¬Tropic.Promo q7 true q13 q11) => have q473 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q31 9 q11 6450161 rfl rfl) q12 :); have q474 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 9))) q473 (Tropic.Pack.spot (Nat.pow 6450161 11)) q395 :); (Tropic.Lin.finish q7 q31 true q13 true (Tropic.Pack.spot (Nat.pow 6450161 6))
     (@Tropic.spot_intro q7 _ 6 q13 6450161 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 9)) (Tropic.Pack.spot (Nat.pow 6450161 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 6450161 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 11)) (Tropic.Pack.spot (Nat.pow 6450161 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 1))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 9))) (Tropic.Pack.spot (Nat.pow 6450161 11)))) (Tropic.Lin.plus _ _ _ _ _ q472 _ q474) 0
     (@Tropic.checked q7 q31 _ 6450161 rfl rfl) q399 :) :); have q477 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q476) :); have q478 := (Tropic.Mag.plus _ _ _ _ q405 _ (@Tropic.Mag.plus q7 q31 _ _
     (@Tropic.Mag.times q7 q31 _ _ (@Tropic.Mag.weak q7 q31 _ q40 q14 _ (Tropic.spot_intro q7 q31 3 q14 6450161 rfl rfl) _ _ q43 q66 q69 (Tropic.Mag.twoMark q7 (Scale.v G))) 500) _ (@Tropic.Mag.weak q7 q31 _ q40 q13 _
     (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q11 _ (Tropic.spot_intro q7 q31 9 q11 6450161 rfl rfl) q477 q71 (Tropic.Mag.twoMark q7 (Scale.v G)))) :); have q480 := (fun (q9 : ¬Tropic.Cmp q7 (Scale.v G) q8 q11) =>
     have q479 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 9 q11 6450161 rfl rfl) _ _ (@Tropic.spot_intro q7 _ 0 q8 6450161 rfl rfl) q9 (Tropic.Step.cmp_link _ q40 _ _ q477 q71) _ (Tropic.Mag.plus _ _ _ _ q404 _ q478)
     (@Tropic.checked q7 q31 _ 6450161 rfl rfl) :); (Tropic.Mag.finish _ _ q479 :) :); have q482 := (fun (q5 : Tropic.Cmp q7 (Scale.v G) (Abar p) q8) => @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v G) q8 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx G _) q5) (Classical.byContradiction q480) :); have q489 := (fun (q483 : ¬Tropic.Cmp q7 q40 (Abar p) q13) => have q484 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) q483 :); have q485 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 6450161 6)) q484 (Tropic.Pack.spot (Nat.pow 6450161 11)) (Tropic.Lin.ofGood _ _ _ (Abar p) _ _ _ q305 q306) :);
     have q486 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q31 _ _ _ q34) _ q485 :); (Tropic.Lin.finish q7 q31 false (Abar p) false (Tropic.Pack.spot (Nat.pow 6450161 1)) q32 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 11)) (Tropic.Pack.spot (Nat.pow 6450161 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 6450161 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 6450161 6)) (Tropic.Pack.spot
     (Nat.pow 6450161 11)))) q486 0 q487 (Tropic.Step.cmp_z _ _ _ _ q482) :) :); have q490 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q7 q31 6 q13 6450161 rfl rfl) (Classical.byContradiction q489)
     (Tropic.Step.cmp_z _ _ _ _ q482) q419 :); have q498 := (Tropic.Mag.plus _ _ _ _ q490 _ (Tropic.Mag.times _ _ _ _ q497 500) :); have q499 := (Tropic.Mag.plus _ _ _ _ q417 _ (Tropic.Mag.plus _ _ _ _ q423 _ q498) :);
     have q501 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q31 0 q8 6450161 rfl rfl) _ _ q32 q482 q52 _ q499 q500 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q501 q433) :)
   exact Classical.byContradiction q503)

/-- Simultaneous internal choice of successful stanzas via legality
and common menu. -/
theorem select (h : M.Solves V (meter p G) (reso p) (gap p G 50)) :
    ∃ t : Steps p ⟶ᵢ Verses p,
      ∀ f, (a.head f ⊓ (a.sing f (t f)).ker).dim ≤ gap p G 25 := by
  have : Testable (Steps p) := Scale.Small.testable G _
  have legal_score : Legal (fun f s => (a.head f ⊓ (a.sing f (verse (M.trial s))).ker).dim) := by
    unfold head; exact fun I => plot_fun fun J r x a_1 => plot_fun fun J_1 r x_1 a_2 => Plot.app (Plot.app (Sub.legal_dim J_1) (legal_auto V J_1)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_1) (legal_auto V J_1)) (Plot.app
      (legal_view a J_1) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × Step ρ.2) (fun ρ => Slot ρ.1.2 → Prop) (fun ρ => Seat (Step.head ρ.2)) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Step ρ.2) (legal_auto
      (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (Plot.app (Plot.app (Plot.app (Hom.legal_ker J_1)
      (legal_auto V J_1)) (legal_auto V J_1)) (Plot.app (Plot.app (legal_sing a J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × (Fin
      (Stage.rows ρ.2) → ℕ → Fin (Stage.tests ρ.2) × ((Fin (Stage.e ρ.2).d → ℝ) → ℤ))) (fun ρ => ℕ → ℕ → Flash ρ.1.2 → ℤ) (fun ρ i j y => if h : i < Stage.rows ρ.1.2 then (ρ.2 ⟨i, h⟩ j).2 (posY y) else 0) (Transfer.Prog.plot_push
      ((_ : PUnit.{1}) × Stage) (fun ρ => Fin (Stage.rows ρ.2) → ℕ → Fin (Stage.tests ρ.2) × ((Fin (Stage.e ρ.2).d → ℝ) → ℤ)) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J_1) (Plot.app
      (legal_ieval_const M.trial J_1) ‹Plot x_1›))))))
  obtain ⟨pick,lp,best⟩ := legal_score.choose_min (by exact fun I => plot_fun fun J r x a => legal_auto M.seeds J)
  let t0 := fun f => verse (M.trial (pick f))
  have lt : Legal t0 := by unfold t0; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Stage) × (Fin (Stage.rows ρ.2) → ℕ → Fin (Stage.tests ρ.2) × ((Fin (Stage.e ρ.2).d → ℝ) → ℤ))) (fun ρ =>
                             ℕ → ℕ → Flash ρ.1.2 → ℤ) (fun ρ i j y => if h : i < Stage.rows ρ.1.2 then (ρ.2 ⟨i, h⟩ j).2 (posY y) else 0) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Stage) (fun ρ => Fin (Stage.rows ρ.2) → ℕ → Fin
    (Stage.tests ρ.2) × ((Fin (Stage.e ρ.2).d → ℝ) → ℤ)) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Stage) (fixed Stage) Transfer.Prog.empty p) J) (Plot.app (legal_ieval_const M.trial J) (Plot.app (lp J) ‹Plot x›)))
  obtain ⟨t,e⟩ := lt.internal
  refine ⟨t, fun f => ?_⟩
  obtain ⟨s,k⟩ := a.one h f
  have g : t f = t0 f := by rw [e]
  rw [g]
  exact (best f s).trans k

end Console
end OAI.NumberTheory.EllipticRank.Geo
